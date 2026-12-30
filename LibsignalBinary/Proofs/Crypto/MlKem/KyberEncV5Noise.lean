/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5KyberEncDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Phases 3+4 for `neon::kyber_encapsulate` (`b161..b210` -> `b211`)

Steps `mlkemV5KyberEnc_l1` under `keptAllocaPlan 32992` from block `161`
(`args = [ab 0 + 26816#64, ab 0 + 33056#64]`) through:
- Part A (`b161..b191` -> `b192`, `args = [envCtx.symAddr 36, ab 0 + 33056#64]`):
  `memcpy` (`sym 4`, `10272` B: copies `A^T || t_hat[0..3] || tailZero32` from `[12880..23152)` to
  `[2608..12880)`), `memset` (`sym 2`, `1568` B zeroing `ct` at `[23152..24720)` and `2048` B
  zeroing `r_hat[0..3]` at `[24768..26816)`), `2× keccak2<136, 0x1f>` (`sym 11, ccId 2`) on
  `coins‖0..3`, spilling the 24 `.rodata` CBD2/NTT shuffle constants (`sym 12..35`) to
  `[1696..1728)` and `[2128..2480)`, and the 4-poly `CBD2(r) + FwdNTT(r)` loop writing
  `r_hat[0..3]` to `[24768..26816)`;
- Part B1 (`b192..b202` -> `b203`, `args = [envCtx.symAddr 36, ab 0 + 33056#64]`):
  `memset` (`sym 2`, `2048` B zeroing `e1[0..3]` at `[26816..28864)`), `2× keccak2<136, 0x1f>`
  (`sym 11, ccId 2`) on `coins‖4..7`, and the 4-poly `CBD2(e1)` loop writing `e1[0..3]` to
  `[26816..28864)`;
- Part B2 (`b203..b210` -> `b211`, `args = [envCtx.symAddr 36, ab 0 + 33056#64]`):
  aliased `keccak2<136, 0x1f>` (`sym 11, ccId 2`) on `coins‖8` and `CBD2(e2)` writing `e2` to
  `[12880..13392)`.

All bytes outside `kyberEncNoiseWritten` (including `[0..1696)` `sretPtr`/`mWords`/`ptr29160`,
`[2480..2608)` `m`/`H(pk)`/`K_bar`/`coins`, and `[32912..32984)` `H(pk)`) are preserved
byte-for-byte.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Noise

open scoped LibsignalBinary.Proofs.Common.FastSep
open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open AsmCore (word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac Qp SepProp Entails emp ptsTo ptsTo_append ptsTo_halve)
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Core.V5
open ProofLib.Arm64.V5
open CryptoGames.SHA3 (shake256List)
open CryptoGames.MLKEM (Poly Poly16 zeroPoly polyNtt samplePolyCbd2 sampleVecCbd2)
open LibsignalBinary.Generated.Crypto (
  cst16_off25a0Atom cst16_off25b0Atom cst16_off25c0Atom cst16_off25d0Atom
  cst16_off25e0Atom cst16_off25f0Atom cst16_off2600Atom cst16_off2610Atom
  cst16_off2620Atom cst16_off2630Atom cst16_off2640Atom cst16_off2650Atom
  cst16_off2660Atom cst16_off2670Atom cst16_off2680Atom cst16_off2690Atom
  cst16_off26a0Atom cst16_off26b0Atom cst16_off26c0Atom cst16_off26d0Atom
  cst16_off26e0Atom cst16_off26f0Atom cst16_off2700Atom cst16_off2710Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open GeneratedLean.VDec.MlKemV5KyberEncDecomp (mlkemV5KyberEnc_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (poly16ToBytes poly16ToBytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  SymVal SymBuf SymBuf.Matches SymBufsMatch
  symBufsMatch_nil symBufsMatch_cons symBufsMatch_nil_elim symBufsMatch_cons_elim symBases symBases_agree
  lookupNat disjointRange isDfracFull symEnvGet stepMlKemPure stepMlKemOps stepMlKemOpsFast
  runBrChain keptAllocaPlan
  bufFuncMReaches_of_stepMlKemOps arm64WpFuncM_of_stepMlKemOpsFast
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  bufReaches_runBrChain bufReaches_keptAllocaPlan
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  neonCbd2Poly16 neonCbd2Poly16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  neonPolyNttBinomial16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure (
  sampleVecCbd2_4_0_map_ntt sampleVecCbd2_4_4_eq
  array4_getD_0 array4_getD_1 array4_getD_2 array4_getD_3
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure (
  neonCbd2Poly16_size neonPolyNttBinomial16_size binomNtt_cbd2_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  shake256List_length
)

/-! ## 1. Public Callee Contracts, `.rodata` Context, & Pure Noise Specification -/

/-- External `memcpy` contract at `(sym := 4, ccId := 1)` for `10272`-byte full-ownership copy
    (`A^T || t_hat[0..3] || tailZero32` from `ab 0 + 12880` to `ab 0 + 2608` in `b161`). -/
@[expose] def KyberEncMemcpy10272Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dstBs srcBs : List (BitVec 8)),
    dstBs.length = 10272 → srcBs.length = 10272 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 4 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + 10272 ≤ 2 ^ 64 → src.toNat + 10272 ≤ 2 ^ 64 →
        (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 10272#64]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 10272#64] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜∃ rv, rets = [rv]⌝)

/-- External `memset` contract at `(sym := 2, ccId := 1)` for `1568`-byte full-ownership zeroing
    (ciphertext buffer `ab 0 + 23152` in `b161`). -/
@[expose] def KyberEncMemset1568Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (oldBs : List (BitVec 8)),
    oldBs.length = 1568 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 2 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 1568 ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 1568#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 1568#64] rets ⊢
          ptsTo dst .full (List.replicate 1568 0#8) ∗ ⌜∃ rv, rets = [rv]⌝)

/-- External `memset` contract at `(sym := 2, ccId := 1)` for `2048`-byte full-ownership zeroing
    (`r_hat[0..3]` at `ab 0 + 24768` in `b161` and `e1[0..3]` at `ab 0 + 26816` in `b192`). -/
@[expose] def KyberEncMemset2048Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (oldBs : List (BitVec 8)),
    oldBs.length = 2048 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 2 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 2048 ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 2048#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 2048#64] rets ⊢
          ptsTo dst .full (List.replicate 2048 0#8) ∗ ⌜∃ rv, rets = [rv]⌝)

/-- External `keccak2<136, 0x1f>` (`SHAKE-256`, 128-byte output) two-lane contract at
    `(sym := 11, ccId := 2)` for 33-byte PRF inputs overwriting initialized 128-byte output
    slices. Parameterized by `dq0 dq1` so it covers both distinct (`.full`) and aliased
    (`p0 = p1`, `dq0 = dq1 = .own Qp.full.div2`) calls. -/
@[expose] def KyberEncKeccak136_1fOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dq0 dq1 : Dfrac) (p0 p1 : BitVec 64) (msg0 msg1 oldOut0 oldOut1 : List (BitVec 8)),
    msg0.length = 33 → msg1.length = 33 →
    oldOut0.length = 128 → oldOut1.length = 128 →
    p0.toNat + 33 ≤ 2 ^ 64 → p1.toNat + 33 ≤ 2 ^ 64 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 11 2 spec ∧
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

/-- Persistent `.rodata` atoms (`sym 12..36`: 24 CBD2/NTT 16-byte shuffle constants and
    `zetaAtom`) read during Phases 3+4 (`b162..b191`). -/
@[expose] def kyberEncNoiseRoSep (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 12) .discarded cst16_off25e0Atom.bytes ∗
  ptsTo (envCtx.symAddr 13) .discarded cst16_off2630Atom.bytes ∗
  ptsTo (envCtx.symAddr 14) .discarded cst16_off2650Atom.bytes ∗
  ptsTo (envCtx.symAddr 15) .discarded cst16_off2660Atom.bytes ∗
  ptsTo (envCtx.symAddr 16) .discarded cst16_off2670Atom.bytes ∗
  ptsTo (envCtx.symAddr 17) .discarded cst16_off2680Atom.bytes ∗
  ptsTo (envCtx.symAddr 18) .discarded cst16_off2690Atom.bytes ∗
  ptsTo (envCtx.symAddr 19) .discarded cst16_off26a0Atom.bytes ∗
  ptsTo (envCtx.symAddr 20) .discarded cst16_off26b0Atom.bytes ∗
  ptsTo (envCtx.symAddr 21) .discarded cst16_off26c0Atom.bytes ∗
  ptsTo (envCtx.symAddr 22) .discarded cst16_off26d0Atom.bytes ∗
  ptsTo (envCtx.symAddr 23) .discarded cst16_off26e0Atom.bytes ∗
  ptsTo (envCtx.symAddr 24) .discarded cst16_off25a0Atom.bytes ∗
  ptsTo (envCtx.symAddr 25) .discarded cst16_off26f0Atom.bytes ∗
  ptsTo (envCtx.symAddr 26) .discarded cst16_off2700Atom.bytes ∗
  ptsTo (envCtx.symAddr 27) .discarded cst16_off25b0Atom.bytes ∗
  ptsTo (envCtx.symAddr 28) .discarded cst16_off25c0Atom.bytes ∗
  ptsTo (envCtx.symAddr 29) .discarded cst16_off25d0Atom.bytes ∗
  ptsTo (envCtx.symAddr 30) .discarded cst16_off25f0Atom.bytes ∗
  ptsTo (envCtx.symAddr 31) .discarded cst16_off2600Atom.bytes ∗
  ptsTo (envCtx.symAddr 32) .discarded cst16_off2610Atom.bytes ∗
  ptsTo (envCtx.symAddr 33) .discarded cst16_off2620Atom.bytes ∗
  ptsTo (envCtx.symAddr 34) .discarded cst16_off2640Atom.bytes ∗
  ptsTo (envCtx.symAddr 35) .discarded cst16_off2710Atom.bytes ∗
  ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes

/-- Byte offsets within `alloca 0` (`32992` B) potentially modified by `b161..b210`.
    Every byte outside `kyberEncNoiseWritten` (including `[0..1696)` `sretPtr`/`mWords`/`ptr29160`,
    `[2480..2608)` `m`/`H(pk)`/`K_bar`/`coins`, `[13392..23152)`, and `[32912..32984)` `H(pk)`)
    is preserved byte-for-byte. -/
@[expose] def kyberEncNoiseWritten (idx : Nat) : Prop :=
  (1696 ≤ idx ∧ idx < 2480) ∨
  (2608 ≤ idx ∧ idx < 13392) ∨
  (23152 ≤ idx ∧ idx < 24753) ∨
  (24768 ≤ idx ∧ idx < 28864) ∨
  (28896 ≤ idx ∧ idx < 29408) ∨
  (31456 ≤ idx ∧ idx < 31588) ∨
  (31984 ≤ idx ∧ idx < 32112) ∨
  (32336 ≤ idx ∧ idx < 32464) ∨
  (32784 ≤ idx ∧ idx < 32912) ∨
  (32984 ≤ idx ∧ idx < 32992)

/-- Concrete `Poly16` computed for `r_hat[i]` (`i : Fin 4`) from `coins`. -/
@[expose] def kyberEncRHat (coins : List (BitVec 8)) (i : Fin 4) : Poly16 :=
  neonPolyNttBinomial16 (neonCbd2Poly16 (shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])))

/-- Concrete `Poly16` computed for `e1[i]` (`i : Fin 4`) from `coins`. -/
@[expose] def kyberEncE1 (coins : List (BitVec 8)) (i : Fin 4) : Poly16 :=
  neonCbd2Poly16 (shake256List 128 (coins ++ [BitVec.ofNat 8 (4 + i.val)]))

/-- Concrete `Poly16` computed for `e2` from `coins`. -/
@[expose] def kyberEncE2 (coins : List (BitVec 8)) : Poly16 :=
  neonCbd2Poly16 (shake256List 128 (coins ++ [8#8]))

/-- Pure correctness and coefficient bounds for `kyberEncRHat`, `kyberEncE1`, and `kyberEncE2`. -/
theorem kyberEncNoise_pure_spec {coins : List (BitVec 8)} (hCoins : coins.length = 32) :
    (∀ i : Fin 4,
      (kyberEncRHat coins i).size = 256 ∧
      PolyBounded16 1664 (kyberEncRHat coins i) ∧
      PolyRepresents (kyberEncRHat coins i)
        (((sampleVecCbd2 4 coins 0).map polyNtt).getD i.val zeroPoly)) ∧
    (∀ i : Fin 4,
      (kyberEncE1 coins i).size = 256 ∧
      PolyBounded16 2 (kyberEncE1 coins i) ∧
      PolyRepresents (kyberEncE1 coins i)
        ((sampleVecCbd2 4 coins 4).getD i.val zeroPoly)) ∧
    ((kyberEncE2 coins).size = 256 ∧
      PolyBounded16 2 (kyberEncE2 coins) ∧
      PolyRepresents (kyberEncE2 coins)
        (samplePolyCbd2 (shake256List 128 (coins ++ [8#8])))) := by
  have hR := sampleVecCbd2_4_0_map_ntt hCoins
  have hE1 := sampleVecCbd2_4_4_eq hCoins
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have hLen : (shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])).length = 128 :=
      shake256List_length 128 _
    have hSpec := binomNtt_cbd2_spec hLen
    have hSz : (kyberEncRHat coins i).size = 256 := by
      simp [kyberEncRHat, neonCbd2Poly16_size, neonPolyNttBinomial16_size]
    fin_cases i
    · dsimp only [kyberEncRHat] at hSpec ⊢
      rw [hR, array4_getD_0]; exact ⟨hSz, hSpec.1, hSpec.2⟩
    · dsimp only [kyberEncRHat] at hSpec ⊢
      rw [hR, array4_getD_1]; exact ⟨hSz, hSpec.1, hSpec.2⟩
    · dsimp only [kyberEncRHat] at hSpec ⊢
      rw [hR, array4_getD_2]; exact ⟨hSz, hSpec.1, hSpec.2⟩
    · dsimp only [kyberEncRHat] at hSpec ⊢
      rw [hR, array4_getD_3]; exact ⟨hSz, hSpec.1, hSpec.2⟩
  · have hLen : (shake256List 128 (coins ++ [BitVec.ofNat 8 (4 + i.val)])).length = 128 :=
      shake256List_length 128 _
    have hSpec := neonCbd2Poly16_spec hLen
    have hSz : (kyberEncE1 coins i).size = 256 := by simp [kyberEncE1, neonCbd2Poly16_size]
    fin_cases i
    · dsimp only [kyberEncE1] at hSpec ⊢
      rw [hE1, array4_getD_0]; exact ⟨hSz, hSpec.1, hSpec.2⟩
    · dsimp only [kyberEncE1] at hSpec ⊢
      rw [hE1, array4_getD_1]; exact ⟨hSz, hSpec.1, hSpec.2⟩
    · dsimp only [kyberEncE1] at hSpec ⊢
      rw [hE1, array4_getD_2]; exact ⟨hSz, hSpec.1, hSpec.2⟩
    · dsimp only [kyberEncE1] at hSpec ⊢
      rw [hE1, array4_getD_3]; exact ⟨hSz, hSpec.1, hSpec.2⟩
  · have hLen : (shake256List 128 (coins ++ [8#8])).length = 128 := shake256List_length 128 _
    have hSpec := neonCbd2Poly16_spec hLen
    exact ⟨by simp [kyberEncE2, neonCbd2Poly16_size], hSpec.1, hSpec.2⟩

/-! ## 2. Private Pure Byte-Slice, `ByteSymBuf`, & External Call Helpers -/

private theorem checkMem2Reg_kyberEnc :
    checkMem2Reg mlkemV5KyberEnc_l1 (keptAllocaPlan 32992) = true := by
  have hA : mlkemV5KyberEnc_l1.allocas = [{ size := 32992, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan, hA]
  decide

private theorem updateBytes_length (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateBytes_getElem?_eq (bs patch : List (BitVec 8)) (off idx : Nat)
    (h : off + patch.length ≤ bs.length) (hOut : idx < off ∨ off + patch.length ≤ idx) :
    (updateBytes bs off patch)[idx]? = bs[idx]? := by
  simp only [updateBytes, List.append_assoc]
  rcases hOut with hLt | hGe
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt hLt]
  · rw [List.getElem?_append_right (by simp; omega)]
    have hT : (bs.take off).length = off := by simp; omega
    rw [hT, List.getElem?_append_right (by omega), List.getElem?_drop]
    congr 1; omega

private theorem updateBytes_slice_eq (bs patch : List (BitVec 8)) (off : Nat)
    (h : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  simp only [updateBytes, List.append_assoc]
  have hT : (bs.take off).length = off := by simp; omega
  rw [List.drop_append, hT, Nat.sub_self, List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_zero, List.take_left' rfl]

private theorem updateBytes_slice_disjoint (bs patch : List (BitVec 8)) (off a n : Nat)
    (h : off + patch.length ≤ bs.length)
    (hDisj : a + n ≤ off ∨ off + patch.length ≤ a) :
    ((updateBytes bs off patch).drop a).take n = (bs.drop a).take n := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_drop]
    exact updateBytes_getElem?_eq bs patch off (a + k) h (by omega)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem ltUb {j b m : Nat} (hb : j < b) (h : decide (b ≤ m) = true) : j < m :=
  Nat.lt_of_lt_of_le hb (of_decide_eq_true h)

private theorem noMem {j a b lo hi : Nat} (ha : a ≤ j) (hb : j < b)
    (h : decide (b ≤ lo || hi ≤ a) = true) : ¬(lo ≤ j ∧ j < hi) := by
  have h' : b ≤ lo ∨ hi ≤ a := by simpa using h
  intro ⟨h1, h2⟩; omega

private theorem subNoMem {j lo hi lo' hi' : Nat}
    (h : ¬(lo' ≤ j ∧ j < hi')) (hSub : decide (lo' ≤ lo && hi ≤ hi') = true) :
    ¬(lo ≤ j ∧ j < hi) := by
  have ⟨h1, h2⟩ : lo' ≤ lo ∧ hi ≤ hi' := by simpa using hSub
  exact fun ⟨a, b⟩ => h ⟨Nat.le_trans h1 a, Nat.lt_of_lt_of_le b h2⟩

private theorem outLt {j b lo : Nat} (hb : j < b) (h : decide (b ≤ lo) = true) : j < lo :=
  Nat.lt_of_lt_of_le hb (of_decide_eq_true h)

private theorem outGe {j a hi : Nat} (ha : a ≤ j) (h : decide (hi ≤ a) = true) : hi ≤ j :=
  Nat.le_trans (of_decide_eq_true h) ha

private theorem list_drop_take_succ {α : Type} (l : List α) (s n : Nat) (h : s + (n + 1) ≤ l.length) :
    (l.drop s).take (n + 1) = l[s]'(by omega) :: (l.drop (s + 1)).take n := by
  rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons]

private theorem list_slice_eq_of_getElem? {xs ys : List (BitVec 8)} {a n : Nat}
    (h : ∀ idx, a ≤ idx → idx < a + n → xs[idx]? = ys[idx]?) :
    (xs.drop a).take n = (ys.drop a).take n := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < n
  · rw [List.getElem?_take_of_lt hk, List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_drop]
    exact h (a + k) (by omega) (by omega)
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem slice_append_eq {bs v1 v2 : List (BitVec 8)} {off n1 n2 : Nat}
    (h1 : (bs.drop off).take n1 = v1) (h2 : (bs.drop (off + n1)).take n2 = v2)
    (hLen : off + n1 ≤ bs.length) :
    (bs.drop off).take (n1 + n2) = v1 ++ v2 := by
  rw [← h1, ← h2]
  have hD : bs.drop off = (bs.drop off).take n1 ++ bs.drop (off + n1) := by
    rw [← List.drop_drop, List.take_append_drop]
  conv_lhs => rw [hD]
  have hL : ((bs.drop off).take n1).length = n1 := by simp; omega
  rw [List.take_append, hL, Nat.add_sub_cancel_left, List.take_of_length_le (by omega)]

private theorem leBytes128_word128_append {coins : List (BitVec 8)} (hLen : coins.length = 32) :
    leBytes128 (word128OfBytesLE coins 0) ++ leBytes128 (word128OfBytesLE coins 16) = coins := by
  have h0 : leBytes128 (word128OfBytesLE coins 0) = coins.take 16 := by
    simpa [AtomSep.Pure.readSlice] using
      AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (bs := coins) (off := 0) (by omega)
  have h1 : leBytes128 (word128OfBytesLE coins 16) = coins.drop 16 := by
    have h := AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (bs := coins) (off := 16) (by omega)
    simpa [AtomSep.Pure.readSlice, List.take_of_length_le, hLen] using h
  rw [h0, h1, List.take_append_drop]

private theorem ptsTo_split_slice {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hBase : base.toNat + bs.length ≤ 2 ^ 64) (hRange : off + len ≤ bs.length) :
    ptsTo base .full bs =
      ptsTo base .full (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len)) := by
  have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have h2 : bs.drop off = (bs.drop off).take len ++ bs.drop (off + len) := by
    rw [← List.drop_drop, List.take_append_drop]
  have hLen1 : (bs.take off).length = off := by simp; omega
  have hLen2 : ((bs.drop off).take len).length = len := by simp; omega
  have hAdd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
      base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  conv_lhs => rw [h1]
  rw [ptsTo_append (by simp; omega), hLen1]
  conv_lhs => rw [h2]
  rw [ptsTo_append (by simp; omega), hLen2, hAdd]

private theorem ptsTo_updateBytes_eq {base : BitVec 64} {bs patch : List (BitVec 8)} {off : Nat}
    (hBase : base.toNat + bs.length ≤ 2 ^ 64) (hRange : off + patch.length ≤ bs.length) :
    ptsTo base .full (updateBytes bs off patch) =
      ptsTo base .full (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
      ptsTo (base + BitVec.ofNat 64 (off + patch.length)) .full (bs.drop (off + patch.length)) := by
  have hLen : (updateBytes bs off patch).length = bs.length := updateBytes_length bs patch off hRange
  rw [ptsTo_split_slice (off := off) (len := patch.length) (by omega) (by omega)]
  have hTake : (updateBytes bs off patch).take off = bs.take off := by
    simp only [updateBytes, List.append_assoc]
    exact List.take_left' (by simp; omega)
  have hMid : ((updateBytes bs off patch).drop off).take patch.length = patch :=
    updateBytes_slice_eq bs patch off hRange
  have hDrop : (updateBytes bs off patch).drop (off + patch.length) = bs.drop (off + patch.length) := by
    simp only [updateBytes]
    have hL : (bs.take off ++ patch).length = off + patch.length := by simp; omega
    rw [← hL, List.drop_left]
  rw [hTake, hMid, hDrop]

/-! ### Exact Byte-Write Symbolic Stepper for Call Blocks (`b161`, `b162`, `b192`, `b193`, `b203`) -/

private def applyWritesRev (bs : List (BitVec 8)) : List (Nat × List (BitVec 8)) → List (BitVec 8)
  | [] => bs
  | (off, patch) :: rest => updateBytes (applyWritesRev bs rest) off patch

private def writesInBounds (len : Nat) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (off, patch) :: rest => off + patch.length ≤ len ∧ writesInBounds len rest

private theorem applyWritesRev_length {bs : List (BitVec 8)} {ws : List (Nat × List (BitVec 8))}
    (hB : writesInBounds bs.length ws) :
    (applyWritesRev bs ws).length = bs.length := by
  induction ws with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨off, patch⟩
      have hLen := ih hB.2
      exact (updateBytes_length _ _ _ (by rw [hLen]; exact hB.1)).trans hLen

private theorem applyWritesRev_getElem?_eq {bs : List (BitVec 8)} {ws : List (Nat × List (BitVec 8))}
    {idx : Nat} (hB : writesInBounds bs.length ws)
    (hOut : ∀ p ∈ ws, idx < p.1 ∨ p.1 + p.2.length ≤ idx) :
    (applyWritesRev bs ws)[idx]? = bs[idx]? := by
  induction ws with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨off, patch⟩
      have hLen := applyWritesRev_length hB.2
      rw [applyWritesRev, updateBytes_getElem?_eq _ _ _ _ (by rw [hLen]; exact hB.1)
        (hOut (off, patch) (List.Mem.head _))]
      exact ih hB.2 (fun p hp => hOut p (List.Mem.tail _ hp))

private def lookupBytes (initR : Nat → Nat → Option (List (BitVec 8))) :
    List (Nat × List (BitVec 8)) → Nat → Nat → Option (List (BitVec 8))
  | [], off, n => initR off n
  | (wo, wp) :: rest, off, n =>
      if Nat.beq wo off && Nat.beq wp.length n then some wp
      else if disjointRange wo wp.length off n then lookupBytes initR rest off n
      else none

private theorem lookupBytes_sound {bs : List (BitVec 8)}
    {initR : Nat → Nat → Option (List (BitVec 8))}
    (hInit : ∀ off n val, initR off n = some val → (bs.drop off).take n = val)
    {ws : List (Nat × List (BitVec 8))} (hB : writesInBounds bs.length ws)
    {off n : Nat} {val : List (BitVec 8)}
    (hLk : lookupBytes initR ws off n = some val) :
    ((applyWritesRev bs ws).drop off).take n = val := by
  induction ws with
  | nil => exact hInit off n val hLk
  | cons hd tl ih =>
      rcases hd with ⟨wo, wp⟩
      have hLen := applyWritesRev_length hB.2
      dsimp only [lookupBytes] at hLk
      split at hLk
      · rename_i hEq
        simp only [Bool.and_eq_true, Nat.beq_eq] at hEq
        cases hLk
        rcases hEq with ⟨rfl, rfl⟩
        exact updateBytes_slice_eq _ _ _ (by rw [hLen]; exact hB.1)
      · split at hLk
        · rename_i _ hDisj
          simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq] at hDisj
          rw [applyWritesRev, updateBytes_slice_disjoint _ _ _ _ _ (by rw [hLen]; exact hB.1)
            (by omega)]
          exact ih hB.2 hLk
        · cases hLk

private def byteAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def stepByteOp (base : BitVec 64) (symMap : SymId → Option SymVal)
    (initR : Nat → Nat → Option (List (BitVec 8))) (len : Nat)
    (op : Op) (senv : List SymVal) (ws : List (Nat × List (BitVec 8))) :
    Option (List SymVal × List (Nat × List (BitVec 8))) :=
  match op with
  | .pure p argVars =>
      (stepMlKemPure symMap byteAllocaMap p (argVars.map (symEnvGet senv))).map fun sv => (sv :: senv, ws)
  | .load w addrVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          if Nat.ble (off + w.bytes) len then
            (lookupBytes initR ws off w.bytes).map fun bs => (.val (Val.decodeLE w bs) :: senv, ws)
          else none
      | _ => none
  | .store w addrVar valVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          if Nat.ble (off + w.bytes) len then
            let v := (symEnvGet senv valVar).eval (fun _ => base)
            some (senv, (off, Val.encodeLE w v) :: ws)
          else none
      | _ => none
  | _ => none

private def stepByteOps (base : BitVec 64) (symMap : SymId → Option SymVal)
    (initR : Nat → Nat → Option (List (BitVec 8))) (len : Nat) :
    List Op → List SymVal → List (Nat × List (BitVec 8)) →
    Option (List SymVal × List (Nat × List (BitVec 8)))
  | [], senv, ws => some (senv, ws)
  | op :: rest, senv, ws =>
      match stepByteOp base symMap initR len op senv ws with
      | none => none
      | some (senv', ws') => stepByteOps base symMap initR len rest senv' ws'

private theorem stepMlKemPure_eval_single {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls base : BitVec 64} {symMap : SymId → Option SymVal}
    {p : CorePureOp} {sargs : List SymVal} {sv : SymVal}
    (hSym : ∀ s sv', symMap s = some sv' → sv'.eval (fun _ => base) = .int .w64 (symAddr s))
    (hAb0 : ab 0 = base)
    (hStep : stepMlKemPure symMap byteAllocaMap p sargs = some sv) :
    evalCorePureOp symAddr ab tls p (sargs.map (SymVal.eval (fun _ => base))) =
      sv.eval (fun _ => base) := by
  have hAlloca : ∀ slot sv', byteAllocaMap slot = some sv' →
      sv'.eval (fun _ => base) = .int .w64 (ab slot) := by
    intro slot sv' h; cases slot with
    | zero => cases h; simp [SymVal.eval, hAb0]
    | succ _ => cases h
  have hMap : (List.range sargs.length).map (symEnvGet sargs) = sargs := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < sargs.length
    · simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, symEnvGet,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    · rw [List.getElem?_map, List.getElem?_eq_none (by simp; omega), Option.map_none,
          List.getElem?_eq_none (by omega)]
  have hOps : stepMlKemOps symMap byteAllocaMap [.pure p (List.range sargs.length)] sargs [] =
      some (sv :: sargs, []) := by
    simp only [stepMlKemOps, MlKemV5BufSim.stepMlKemOp, hMap, hStep, Option.map_some, Option.bind_some]
  have hReach : BufFuncMReaches []
      (evalPromotedOps symAddr ab tls ([Op.pure p (List.range sargs.length)].map .orig ++ [])
        (sargs.map (SymVal.eval (fun _ => base))) [] (fun e _ => .ret e))
      (fun e _ => e = (sv :: sargs).map (SymVal.eval (fun _ => base))) arm64BufRawSem :=
    bufFuncMReaches_of_stepMlKemOps (bases := fun _ => base)
      (fun _ _ h => by simp at h) hSym hAlloca hOps symBufsMatch_nil
      (fun _ _ => BufFuncMReachesAux.ret rfl)
  simp only [List.map_cons, List.map_nil, List.append_nil, evalPromotedOps,
    MlKemV5BufSim.envGetList_map_symVal, hMap] at hReach
  cases hReach with
  | ret hEq => exact List.cons.inj hEq |>.1

private theorem stepByteOps_sound {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp}
    {symMap : SymId → Option SymVal} {initR : Nat → Nat → Option (List (BitVec 8))}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {ws ws' : List (Nat × List (BitVec 8))}
    {bs0 : List (BitVec 8)} {F : SepProp} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hSym : ∀ s sv, symMap s = some sv → sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s))
    (hBound : bs0.length ≤ 2 ^ 64)
    (hInit : ∀ off n val, initR off n = some val → (bs0.drop off).take n = val)
    (hWB : writesInBounds bs0.length ws)
    (hStep : stepByteOps (ab 0) symMap initR bs0.length ops senv ws = some (senv', ws'))
    (hCont : writesInBounds bs0.length ws' →
      (ptsTo (ab 0) .full (applyWritesRev bs0 ws') ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest
            (senv'.map (SymVal.eval (fun _ => ab 0))) regs k)) :
    (ptsTo (ab 0) .full (applyWritesRev bs0 ws) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval (fun _ => ab 0))) regs k) := by
  have hBuf : ∀ (ops : List Op) (senv : List SymVal) (ws : List (Nat × List (BitVec 8))),
      writesInBounds bs0.length ws →
      stepByteOps (ab 0) symMap initR bs0.length ops senv ws = some (senv', ws') →
      BufFuncMReaches [BufCell.init (ab 0) .full (applyWritesRev bs0 ws)]
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig)
          (senv.map (SymVal.eval (fun _ => ab 0))) regs (fun e r => .ret (e, r)))
        (fun p m' => p = (senv'.map (SymVal.eval (fun _ => ab 0)), regs) ∧
          m' = [BufCell.init (ab 0) .full (applyWritesRev bs0 ws')] ∧
          writesInBounds bs0.length ws')
        arm64BufRawSem := by
    intro ops
    induction ops with
    | nil =>
        intro senv ws hW hS
        cases hS
        exact BufFuncMReachesAux.ret ⟨rfl, rfl, hW⟩
    | cons op tl ih =>
        intro senv ws hW hS
        dsimp only [stepByteOps] at hS
        cases hO : stepByteOp (ab 0) symMap initR bs0.length op senv ws with
        | none => rw [hO] at hS; cases hS
        | some res =>
            rw [hO] at hS
            rcases res with ⟨senv1, ws1⟩
            simp only [List.map_cons, evalPromotedOps]
            cases op with
            | pure p argVars =>
                dsimp only [stepByteOp] at hO
                cases hP : stepMlKemPure symMap byteAllocaMap p (argVars.map (symEnvGet senv)) with
                | none => rw [hP] at hO; cases hO
                | some sv =>
                    rw [hP] at hO; cases hO
                    have hEv : evalCorePureOp envCtx.symAddr ab cfg.tlsBase p
                        (envGetList (senv.map (SymVal.eval (fun _ => ab 0))) argVars) =
                        sv.eval (fun _ => ab 0) := by
                      rw [MlKemV5BufSim.envGetList_map_symVal]
                      exact stepMlKemPure_eval_single hSym rfl hP
                    dsimp only
                    rw [hEv]
                    exact ih (sv :: senv) ws hW hS
            | load w addrVar =>
                dsimp only [stepByteOp] at hO
                cases hA : symEnvGet senv addrVar with
                | ptr i off =>
                    cases i with
                    | succ _ => simp only [hA] at hO; cases hO
                    | zero =>
                        simp only [hA] at hO
                        split at hO
                        · rename_i hLe
                          cases hL : lookupBytes initR ws off w.bytes with
                          | none => rw [hL] at hO; cases hO
                          | some bsVal =>
                              rw [hL] at hO; cases hO
                              have hLe' : off + w.bytes ≤ bs0.length := Nat.ble_eq.mp hLe
                              have hLenW := applyWritesRev_length hW
                              have hAddrEq : (envGet (senv.map (SymVal.eval (fun _ => ab 0))) addrVar).as64 =
                                  ab 0 + BitVec.ofNat 64 off := by
                                rw [MlKemV5BufSim.envGet_map_symVal, hA]
                                cases off with | zero => simp [SymVal.eval] | succ _ => rfl
                              have hRd : (BufCell.init (ab 0) .full (applyWritesRev bs0 ws)).read
                                  (envGet (senv.map (SymVal.eval (fun _ => ab 0))) addrVar).as64 w =
                                  some (Val.decodeLE w bsVal) := by
                                rw [hAddrEq, BufCell.read_init_at _ _ _ _ _ (by omega) (by omega),
                                    lookupBytes_sound hInit hW hL]
                              dsimp only
                              exact BufFuncMReachesAux.load_at (idx := 0) rfl hRd
                                (ih (.val (Val.decodeLE w bsVal) :: senv) ws hW hS)
                        · cases hO
                | _ => simp only [hA] at hO; cases hO
            | store w addrVar valVar =>
                dsimp only [stepByteOp] at hO
                cases hA : symEnvGet senv addrVar with
                | ptr i off =>
                    cases i with
                    | succ _ => simp only [hA] at hO; cases hO
                    | zero =>
                        simp only [hA] at hO
                        split at hO
                        · rename_i hLe
                          cases hO
                          have hLe' : off + w.bytes ≤ bs0.length := Nat.ble_eq.mp hLe
                          have hLenW := applyWritesRev_length hW
                          have hAddrEq : (envGet (senv.map (SymVal.eval (fun _ => ab 0))) addrVar).as64 =
                              ab 0 + BitVec.ofNat 64 off := by
                            rw [MlKemV5BufSim.envGet_map_symVal, hA]
                            cases off with | zero => simp [SymVal.eval] | succ _ => rfl
                          have hValEq : envGet (senv.map (SymVal.eval (fun _ => ab 0))) valVar =
                              (symEnvGet senv valVar).eval (fun _ => ab 0) :=
                            MlKemV5BufSim.envGet_map_symVal _ _ _
                          have hWr : (BufCell.init (ab 0) .full (applyWritesRev bs0 ws)).write
                              (envGet (senv.map (SymVal.eval (fun _ => ab 0))) addrVar).as64 w
                              (envGet (senv.map (SymVal.eval (fun _ => ab 0))) valVar) =
                              some [BufCell.init (ab 0) .full
                                (updateBytes (applyWritesRev bs0 ws) off
                                  (Val.encodeLE w ((symEnvGet senv valVar).eval (fun _ => ab 0))))] := by
                            rw [hAddrEq, hValEq, BufCell.write_init_at _ _ _ _ _ (by omega) (by omega)]
                          have hW1 : writesInBounds bs0.length
                              ((off, Val.encodeLE w ((symEnvGet senv valVar).eval (fun _ => ab 0))) :: ws) :=
                            ⟨by rw [Val.encodeLE_length]; exact hLe', hW⟩
                          dsimp only
                          exact BufFuncMReachesAux.store_at (idx := 0) rfl hWr
                            (ih senv _ hW1 hS)
                        · cases hO
                | _ => simp only [hA] at hO; cases hO
            | _ => cases hO
  rw [MlKemV5BufSim.evalPromotedOps_append_bind]
  dsimp only [arm64WpFuncM]
  rw [wpFuncM_bind arm64V4Arch envCtx cfg (fun o _ => onExit o)]
  have hR := hBuf ops senv ws hWB hStep
  have hInterp : interpBufMem arm64V4Arch.logic [BufCell.init (ab 0) .full (applyWritesRev bs0 ws)] ∗ F ⊢
      wpFuncM arm64V4Arch envCtx cfg (fun o _ => onExit o)
        (fun a => wpFuncM arm64V4Arch envCtx cfg (fun o _ => onExit o) Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest a.1 a.2 k))
        Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig)
          (senv.map (SymVal.eval (fun _ => ab 0))) regs (fun e r => .ret (e, r))) :=
    wpFuncM_of_bufFuncMReaches arm64V4Arch envCtx cfg (fun o _ => onExit o) hR fun _ m' ⟨hp, hm', hW'⟩ => by
      subst hp; subst hm'
      refine Entails.trans ?_ (hCont hW')
      simp only [interpBufMem, interpBufCell]
      exact AtomSep.Entails.of_eq (by change (ptsTo (ab 0) .full _ ∗ emp) ∗ F = _; sep_perm)
  refine Entails.trans ?_ hInterp
  simp only [interpBufMem, interpBufCell]
  exact AtomSep.Entails.of_eq (by change _ = (ptsTo (ab 0) .full _ ∗ emp) ∗ F; sep_perm)

/-! ### Generic Contiguous Multi-Slice Split/Patch & External Call Helpers -/

private theorem bv64_add_toNat_of_le {a : BitVec 64} {n m : Nat}
    (hm : 0 < m) (h : a.toNat + (n + m) ≤ 2 ^ 64) :
    (a + BitVec.ofNat 64 n).toNat + m ≤ 2 ^ 64 := by
  have ha := a.isLt
  have hL : n < 2 ^ 64 := by omega
  have hA : (a + BitVec.ofNat 64 n).toNat = a.toNat + n := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hL, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Split a `ptsTo` buffer into `5` sorted non-overlapping slices plus the `6` gap slices. -/
private theorem ptsTo_split5 {base : BitVec 64} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 o5 l5 : Nat}
    (hBase : base.toNat + bs.length ≤ 2 ^ 64)
    (h12 : o1 + l1 ≤ o2) (h23 : o2 + l2 ≤ o3) (h34 : o3 + l3 ≤ o4)
    (h45 : o4 + l4 ≤ o5) (h5 : o5 + l5 ≤ bs.length) :
    ptsTo base .full bs =
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗
      ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗
      ptsTo (base + BitVec.ofNat 64 o5) .full ((bs.drop o5).take l5) ∗
      (ptsTo base .full (bs.take o1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
       ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((bs.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
       ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full ((bs.drop (o4 + l4)).take (o5 - (o4 + l4))) ∗
       ptsTo (base + BitVec.ofNat 64 (o5 + l5)) .full (bs.drop (o5 + l5))) := by
  have hS : ∀ (a b : Nat), a ≤ b → b ≤ bs.length →
      ptsTo (base + BitVec.ofNat 64 a) .full (bs.drop a) =
        ptsTo (base + BitVec.ofNat 64 a) .full ((bs.drop a).take (b - a)) ∗
        ptsTo (base + BitVec.ofNat 64 b) .full (bs.drop b) := by
    intro a b hab hb
    have hEq : bs.drop a = (bs.drop a).take (b - a) ++ bs.drop b := by
      have h := (List.take_append_drop (b - a) (bs.drop a)).symm
      rw [List.drop_drop, show a + (b - a) = b by omega] at h
      exact h
    have hLen : ((bs.drop a).take (b - a)).length = b - a := by simp; omega
    have hAddr : base + BitVec.ofNat 64 a + BitVec.ofNat 64 (b - a) = base + BitVec.ofNat 64 b := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show a + (b - a) = b by omega]
    have hBnd : ((bs.drop a).take (b - a)).length + (bs.drop b).length ≤ 2 ^ 64 := by
      simp only [List.length_take, List.length_drop]; omega
    conv_lhs => rw [hEq]
    rw [ptsTo_append hBnd, hLen, hAddr]
  have hStep : ∀ (a l : Nat), a + l ≤ bs.length →
      ptsTo (base + BitVec.ofNat 64 a) .full (bs.drop a) =
        ptsTo (base + BitVec.ofNat 64 a) .full ((bs.drop a).take l) ∗
        ptsTo (base + BitVec.ofNat 64 (a + l)) .full (bs.drop (a + l)) := by
    intro a l hl
    simpa [Nat.add_sub_cancel_left] using hS a (a + l) (by omega) hl
  have h0 : ptsTo base .full bs =
      ptsTo base .full (bs.take o1) ∗ ptsTo (base + BitVec.ofNat 64 o1) .full (bs.drop o1) := by
    conv_lhs => rw [← List.take_append_drop o1 bs]
    rw [ptsTo_append (by simp; omega), show (bs.take o1).length = o1 by simp; omega]
  rw [h0, hStep o1 l1 (by omega), hS (o1 + l1) o2 h12 (by omega),
      hStep o2 l2 (by omega), hS (o2 + l2) o3 h23 (by omega),
      hStep o3 l3 (by omega), hS (o3 + l3) o4 h34 (by omega),
      hStep o4 l4 (by omega), hS (o4 + l4) o5 h45 (by omega),
      hStep o5 l5 h5]
  sep_perm

/-- Split a `ptsTo` buffer into `4` sorted non-overlapping slices plus the `5` gap slices. -/
private theorem ptsTo_split4 {base : BitVec 64} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 : Nat}
    (hBase : base.toNat + bs.length ≤ 2 ^ 64)
    (h12 : o1 + l1 ≤ o2) (h23 : o2 + l2 ≤ o3) (h34 : o3 + l3 ≤ o4) (h4 : o4 + l4 ≤ bs.length) :
    ptsTo base .full bs =
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      ptsTo (base + BitVec.ofNat 64 o3) .full ((bs.drop o3).take l3) ∗
      ptsTo (base + BitVec.ofNat 64 o4) .full ((bs.drop o4).take l4) ∗
      (ptsTo base .full (bs.take o1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
       ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((bs.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
       ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full (bs.drop (o4 + l4))) := by
  have h := ptsTo_split5 (o1 := o1) (l1 := l1) (o2 := o2) (l2 := l2) (o3 := o3) (l3 := l3)
    (o4 := o4) (l4 := l4) (o5 := o4 + l4) (l5 := 0) hBase h12 h23 h34 (by omega) (by omega)
  simp only [List.take_zero, Nat.sub_self, Nat.add_zero, AtomSep.ptsTo_nil] at h
  rw [h]; sep_perm

private theorem writesInBounds_nil (len : Nat) : writesInBounds len [] := trivial

private def ptsToGap5 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 o3 l3 o4 l4 o5 l5 : Nat) : SepProp :=
  ptsTo base .full (bs.take o1) ∗
  ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
  ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
  ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((bs.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
  ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full ((bs.drop (o4 + l4)).take (o5 - (o4 + l4))) ∗
  ptsTo (base + BitVec.ofNat 64 (o5 + l5)) .full (bs.drop (o5 + l5))

private def ptsToGap4 (base : BitVec 64) (bs : List (BitVec 8))
    (o1 l1 o2 l2 o3 l3 o4 l4 : Nat) : SepProp :=
  ptsTo base .full (bs.take o1) ∗
  ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
  ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((bs.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
  ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((bs.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
  ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full (bs.drop (o4 + l4))

/-- Split a `ptsTo` buffer into `2` sorted non-overlapping slices plus the `3` gap slices. -/
private theorem ptsTo_split2 {base : BitVec 64} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 : Nat}
    (hBase : base.toNat + bs.length ≤ 2 ^ 64)
    (h12 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ bs.length) :
    ptsTo base .full bs =
      ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
      (ptsTo base .full (bs.take o1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2))) := by
  have h := ptsTo_split4 (o1 := o1) (l1 := l1) (o2 := o2) (l2 := l2)
    (o3 := o2 + l2) (l3 := 0) (o4 := o2 + l2) (l4 := 0) hBase h12 (by omega) (by omega) (by omega)
  simp only [List.take_zero, Nat.sub_self, Nat.add_zero, AtomSep.ptsTo_nil] at h
  rw [h]; sep_perm

/-- External `memset` (`1568` B) in-place inside `ptsTo (ab 0) .full bs`. -/
private theorem call_memset1568_in_buf {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {F : SepProp}
    {bs : List (BitVec 8)} {off : Nat} {k : List Val → FuncM α}
    (hMemset : KyberEncMemset1568Ok envCtx)
    (hAb : (ab 0).toNat + bs.length ≤ 2 ^ 64) (hRange : off + 1568 ≤ bs.length)
    (hCont : ∀ rv : Val,
      (ptsTo (ab 0) .full (updateBytes bs off (List.replicate 1568 0#8)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo (ab 0) .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 2 1 [.int .w64 (ab 0 + BitVec.ofNat 64 off), .int .w64 0#64, .int .w64 1568#64] k) := by
  rcases hMemset ((bs.drop off).take 1568) (by simp; omega) with ⟨spec, hCall, hPre, hPost⟩
  let G := ptsTo (ab 0) .full (bs.take off) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (off + 1568)) .full (bs.drop (off + 1568))
  refine arm64WpFuncM_call spec hCall (F := G ∗ F) ?_ ?_
  · rw [ptsTo_split_slice hAb hRange]
    refine Entails.trans (AtomSep.Entails.of_eq
      (show _ = ptsTo (ab 0 + BitVec.ofNat 64 off) .full ((bs.drop off).take 1568) ∗ (G ∗ F) by
        dsimp only [G]; sep_perm)) ?_
    exact AtomSep.sepConj_mono
      (hPre (ab 0 + BitVec.ofNat 64 off)
        (bv64_add_toNat_of_le (n := off) (m := 1568) (by decide)
          (Nat.le_trans (Nat.add_le_add_left hRange _) hAb))) Entails.rfl
  · intro rets
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (hPost _ rets)) ?_
    refine Entails.trans (AtomSep.Entails.of_eq
      (show _ = ⌜∃ rv, rets = [rv]⌝ ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 off) .full (List.replicate 1568 0#8) ∗ G ∗ F) by
        dsimp only [G]; sep_perm)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    refine Entails.trans ?_ (hCont rv)
    rw [ptsTo_updateBytes_eq hAb (by rw [List.length_replicate]; exact hRange), List.length_replicate]
    exact AtomSep.Entails.of_eq (by dsimp only [G]; sep_perm)

/-- External `memset` (`2048` B) in-place inside `ptsTo (ab 0) .full bs`. -/
private theorem call_memset2048_in_buf {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {F : SepProp}
    {bs : List (BitVec 8)} {off : Nat} {k : List Val → FuncM α}
    (hMemset : KyberEncMemset2048Ok envCtx)
    (hAb : (ab 0).toNat + bs.length ≤ 2 ^ 64) (hRange : off + 2048 ≤ bs.length)
    (hCont : ∀ rv : Val,
      (ptsTo (ab 0) .full (updateBytes bs off (List.replicate 2048 0#8)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo (ab 0) .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 2 1 [.int .w64 (ab 0 + BitVec.ofNat 64 off), .int .w64 0#64, .int .w64 2048#64] k) := by
  rcases hMemset ((bs.drop off).take 2048) (by simp; omega) with ⟨spec, hCall, hPre, hPost⟩
  let G := ptsTo (ab 0) .full (bs.take off) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (off + 2048)) .full (bs.drop (off + 2048))
  refine arm64WpFuncM_call spec hCall (F := G ∗ F) ?_ ?_
  · rw [ptsTo_split_slice hAb hRange]
    refine Entails.trans (AtomSep.Entails.of_eq
      (show _ = ptsTo (ab 0 + BitVec.ofNat 64 off) .full ((bs.drop off).take 2048) ∗ (G ∗ F) by
        dsimp only [G]; sep_perm)) ?_
    exact AtomSep.sepConj_mono
      (hPre (ab 0 + BitVec.ofNat 64 off)
        (bv64_add_toNat_of_le (n := off) (m := 2048) (by decide)
          (Nat.le_trans (Nat.add_le_add_left hRange _) hAb))) Entails.rfl
  · intro rets
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (hPost _ rets)) ?_
    refine Entails.trans (AtomSep.Entails.of_eq
      (show _ = ⌜∃ rv, rets = [rv]⌝ ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 off) .full (List.replicate 2048 0#8) ∗ G ∗ F) by
        dsimp only [G]; sep_perm)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    refine Entails.trans ?_ (hCont rv)
    rw [ptsTo_updateBytes_eq hAb (by rw [List.length_replicate]; exact hRange), List.length_replicate]
    exact AtomSep.Entails.of_eq (by dsimp only [G]; sep_perm)

/-- External `memcpy` (`10272` B, `dstOff + 10272 ≤ srcOff`) inside `ptsTo (ab 0) .full bs`. -/
private theorem call_memcpy10272_in_buf {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {F : SepProp}
    {bs : List (BitVec 8)} {dstOff srcOff : Nat} {k : List Val → FuncM α}
    (hMemcpy : KyberEncMemcpy10272Ok envCtx)
    (hAb : (ab 0).toNat + bs.length ≤ 2 ^ 64)
    (hDisj : dstOff + 10272 ≤ srcOff) (hSrc : srcOff + 10272 ≤ bs.length)
    (hCont : ∀ rv : Val,
      (ptsTo (ab 0) .full (updateBytes bs dstOff ((bs.drop srcOff).take 10272)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo (ab 0) .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 4 1 [.int .w64 (ab 0 + BitVec.ofNat 64 dstOff),
          .int .w64 (ab 0 + BitVec.ofNat 64 srcOff), .int .w64 10272#64] k) := by
  let srcBs := (bs.drop srcOff).take 10272
  have hSrcLen : srcBs.length = 10272 := by simp [srcBs]; omega
  rcases hMemcpy ((bs.drop dstOff).take 10272) srcBs (by simp; omega) hSrcLen with
    ⟨spec, hCall, hPre, hPost⟩
  let G := ptsTo (ab 0) .full (bs.take dstOff) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (dstOff + 10272)) .full
      ((bs.drop (dstOff + 10272)).take (srcOff - (dstOff + 10272))) ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (srcOff + 10272)) .full (bs.drop (srcOff + 10272))
  refine arm64WpFuncM_call spec hCall (F := G ∗ F) ?_ ?_
  · rw [ptsTo_split2 hAb hDisj hSrc]
    refine Entails.trans (AtomSep.Entails.of_eq
      (show _ = (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full ((bs.drop dstOff).take 10272) ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs) ∗ (G ∗ F) by
        dsimp only [G, srcBs]; sep_perm)) ?_
    exact AtomSep.sepConj_mono
      (hPre (ab 0 + BitVec.ofNat 64 dstOff) (ab 0 + BitVec.ofNat 64 srcOff)
        (bv64_add_toNat_of_le (n := dstOff) (m := 10272) (by decide)
          (Nat.le_trans (Nat.add_le_add_left (by omega) _) hAb))
        (bv64_add_toNat_of_le (n := srcOff) (m := 10272) (by decide)
          (Nat.le_trans (Nat.add_le_add_left hSrc _) hAb))) Entails.rfl
  · intro rets
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (hPost _ _ rets)) ?_
    refine Entails.trans (AtomSep.Entails.of_eq
      (show _ = ⌜∃ rv, rets = [rv]⌝ ∗
          (ptsTo (ab 0 + BitVec.ofNat 64 dstOff) .full srcBs ∗
           ptsTo (ab 0 + BitVec.ofNat 64 srcOff) .full srcBs ∗ G ∗ F) by
        dsimp only [G]; sep_perm)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    refine Entails.trans ?_ (hCont rv)
    let bs' := updateBytes bs dstOff srcBs
    have hLen' : bs'.length = bs.length := updateBytes_length bs srcBs dstOff (by omega)
    have hSplit' := ptsTo_split2 (base := ab 0) (bs := bs') (o1 := dstOff) (l1 := 10272)
      (o2 := srcOff) (l2 := 10272) (by rw [hLen']; exact hAb) hDisj (by omega)
    have h1 : (bs'.drop dstOff).take 10272 = srcBs := by
      simpa [hSrcLen] using updateBytes_slice_eq bs srcBs dstOff (by omega)
    have h2 : (bs'.drop srcOff).take 10272 = srcBs :=
      updateBytes_slice_disjoint bs srcBs dstOff srcOff 10272 (by omega) (by omega)
    have hT : bs'.take dstOff = bs.take dstOff := by
      simpa [List.drop_zero] using
        updateBytes_slice_disjoint bs srcBs dstOff 0 dstOff (by omega) (by omega)
    have hM : (bs'.drop (dstOff + 10272)).take (srcOff - (dstOff + 10272)) =
        (bs.drop (dstOff + 10272)).take (srcOff - (dstOff + 10272)) :=
      updateBytes_slice_disjoint bs srcBs dstOff (dstOff + 10272) _ (by omega) (by omega)
    have hD : bs'.drop (srcOff + 10272) = bs.drop (srcOff + 10272) := by
      have hEq := updateBytes_slice_disjoint bs srcBs dstOff (srcOff + 10272)
        (bs.length - (srcOff + 10272)) (by omega) (by omega)
      rw [List.take_of_length_le (by rw [List.length_drop, show (updateBytes bs dstOff srcBs).length = bs.length from hLen']),
          List.take_of_length_le (by rw [List.length_drop])] at hEq
      exact hEq
    rw [hSplit', h1, h2, hT, hM, hD]
    exact AtomSep.Entails.of_eq (by dsimp only [G]; sep_perm)

/-- Generic external `keccak2<136, 0x1f>` call on 2 distinct 33-byte inputs and 2 128-byte
    outputs, given a spatial split `hSplit` and post-update re-gluing `hGlue`. -/
private theorem call_keccak2_distinct_of_split {α : Type} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {F G : SepProp}
    {bs bs' msg0 msg1 old0 old1 : List (BitVec 8)}
    {descOff p0Off p1Off out0Off out1Off : Nat} {k : List Val → FuncM α}
    (hKeccak : KyberEncKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + bs.length ≤ 2 ^ 64)
    (hDescRange : descOff + 32 ≤ bs.length)
    (hP0Range : p0Off + 33 ≤ bs.length) (hP1Range : p1Off + 33 ≤ bs.length)
    (hO0Range : out0Off + 128 ≤ bs.length) (hO1Range : out1Off + 128 ≤ bs.length)
    (hM0 : msg0.length = 33) (hM1 : msg1.length = 33)
    (hOld0 : old0.length = 128) (hOld1 : old1.length = 128)
    (hSplit : ptsTo (ab 0) .full bs =
      ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full
        (leBytes64 (ab 0 + BitVec.ofNat 64 p0Off) ++ leBytes64 33#64 ++
         leBytes64 (ab 0 + BitVec.ofNat 64 p1Off) ++ leBytes64 33#64) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 p0Off) .full msg0 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 p1Off) .full msg1 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full old0 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full old1 ∗ G)
    (hGlue :
      ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full
        (leBytes64 (ab 0 + BitVec.ofNat 64 p0Off) ++ leBytes64 33#64 ++
         leBytes64 (ab 0 + BitVec.ofNat 64 p1Off) ++ leBytes64 33#64) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 p0Off) .full msg0 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 p1Off) .full msg1 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full (shake256List 128 msg0) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full (shake256List 128 msg1) ∗ G =
      ptsTo (ab 0) .full bs')
    (hCont : ∀ rv : Val,
      (ptsTo (ab 0) .full bs' ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo (ab 0) .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 11 2 [.int .w64 (ab 0 + BitVec.ofNat 64 descOff),
          .int .w64 (ab 0 + BitVec.ofNat 64 out0Off), .int .w64 128#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 out1Off), .int .w64 128#64] k) := by
  let descBs := leBytes64 (ab 0 + BitVec.ofNat 64 p0Off) ++ leBytes64 33#64 ++
    leBytes64 (ab 0 + BitVec.ofNat 64 p1Off) ++ leBytes64 33#64
  rcases hKeccak .full .full (ab 0 + BitVec.ofNat 64 p0Off) (ab 0 + BitVec.ofNat 64 p1Off)
      msg0 msg1 old0 old1 hM0 hM1 hOld0 hOld1
      (bv64_add_toNat_of_le (n := p0Off) (m := 33) (by decide) (Nat.le_trans (Nat.add_le_add_left hP0Range _) hAb))
      (bv64_add_toNat_of_le (n := p1Off) (m := 33) (by decide) (Nat.le_trans (Nat.add_le_add_left hP1Range _) hAb)) with
    ⟨spec, hCall, hPre, hPost⟩
  refine arm64WpFuncM_call spec hCall (F := G ∗ F) ?_ ?_
  · rw [hSplit]
    refine Entails.trans (AtomSep.Entails.of_eq
      (show _ = (ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full descBs ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 p0Off) .full msg0 ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 p1Off) .full msg1 ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full old0 ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full old1) ∗ (G ∗ F) by
        dsimp only [descBs]; sep_perm)) ?_
    exact AtomSep.sepConj_mono
      (hPre (ab 0 + BitVec.ofNat 64 descOff) (ab 0 + BitVec.ofNat 64 out0Off)
        (ab 0 + BitVec.ofNat 64 out1Off)
        (bv64_add_toNat_of_le (n := descOff) (m := 32) (by decide) (Nat.le_trans (Nat.add_le_add_left hDescRange _) hAb))
        (bv64_add_toNat_of_le (n := out0Off) (m := 128) (by decide) (Nat.le_trans (Nat.add_le_add_left hO0Range _) hAb))
        (bv64_add_toNat_of_le (n := out1Off) (m := 128) (by decide) (Nat.le_trans (Nat.add_le_add_left hO1Range _) hAb)))
      Entails.rfl
  · intro rets
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (hPost _ _ _ rets)) ?_
    refine Entails.trans (AtomSep.Entails.of_eq
      (show _ = ⌜∃ rv, rets = [rv]⌝ ∗
          ((ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full descBs ∗
            ptsTo (ab 0 + BitVec.ofNat 64 p0Off) .full msg0 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 p1Off) .full msg1 ∗
            ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full (shake256List 128 msg0) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full (shake256List 128 msg1) ∗ G) ∗ F) by
        dsimp only [descBs]; sep_perm)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    rw [hGlue]
    exact hCont rv

/-- Generic aliased external `keccak2<136, 0x1f>` call (`p0 = p1`, halving `.full` via
    `ptsTo_halve`) for `coins‖8` in `b203`. -/
private theorem call_keccak2_aliased_of_split {α : Type} {envCtx : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {F G : SepProp}
    {bs bs' msg old0 old1 : List (BitVec 8)}
    {descOff pOff out0Off out1Off : Nat} {k : List Val → FuncM α}
    (hKeccak : KyberEncKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + bs.length ≤ 2 ^ 64)
    (hDescRange : descOff + 32 ≤ bs.length)
    (hPRange : pOff + 33 ≤ bs.length)
    (hO0Range : out0Off + 128 ≤ bs.length) (hO1Range : out1Off + 128 ≤ bs.length)
    (hM : msg.length = 33) (hOld0 : old0.length = 128) (hOld1 : old1.length = 128)
    (hSplit : ptsTo (ab 0) .full bs =
      ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full
        (leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64 ++
         leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 pOff) .full msg ∗
      ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full old0 ∗
      ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full old1 ∗ G)
    (hGlue :
      ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full
        (leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64 ++
         leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 pOff) .full msg ∗
      ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full (shake256List 128 msg) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full (shake256List 128 msg) ∗ G =
      ptsTo (ab 0) .full bs')
    (hCont : ∀ rv : Val,
      (ptsTo (ab 0) .full bs' ∗ F) ⊢ arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo (ab 0) .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 11 2 [.int .w64 (ab 0 + BitVec.ofNat 64 descOff),
          .int .w64 (ab 0 + BitVec.ofNat 64 out0Off), .int .w64 128#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 out1Off), .int .w64 128#64] k) := by
  let descBs := leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64 ++
    leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64
  have hHalf : ptsTo (ab 0 + BitVec.ofNat 64 pOff) .full msg =
      ptsTo (ab 0 + BitVec.ofNat 64 pOff) (.own Qp.full.div2) msg ∗
      ptsTo (ab 0 + BitVec.ofNat 64 pOff) (.own Qp.full.div2) msg :=
    ptsTo_halve (ab 0 + BitVec.ofNat 64 pOff) Qp.full msg
  rcases hKeccak (.own Qp.full.div2) (.own Qp.full.div2)
      (ab 0 + BitVec.ofNat 64 pOff) (ab 0 + BitVec.ofNat 64 pOff)
      msg msg old0 old1 hM hM hOld0 hOld1
      (bv64_add_toNat_of_le (n := pOff) (m := 33) (by decide) (Nat.le_trans (Nat.add_le_add_left hPRange _) hAb))
      (bv64_add_toNat_of_le (n := pOff) (m := 33) (by decide) (Nat.le_trans (Nat.add_le_add_left hPRange _) hAb)) with
    ⟨spec, hCall, hPre, hPost⟩
  refine arm64WpFuncM_call spec hCall (F := G ∗ F) ?_ ?_
  · rw [hSplit, hHalf]
    refine Entails.trans (AtomSep.Entails.of_eq
      (show _ = (ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full descBs ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 pOff) (.own Qp.full.div2) msg ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 pOff) (.own Qp.full.div2) msg ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full old0 ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full old1) ∗ (G ∗ F) by
        dsimp only [descBs]; sep_perm)) ?_
    exact AtomSep.sepConj_mono
      (hPre (ab 0 + BitVec.ofNat 64 descOff) (ab 0 + BitVec.ofNat 64 out0Off)
        (ab 0 + BitVec.ofNat 64 out1Off)
        (bv64_add_toNat_of_le (n := descOff) (m := 32) (by decide) (Nat.le_trans (Nat.add_le_add_left hDescRange _) hAb))
        (bv64_add_toNat_of_le (n := out0Off) (m := 128) (by decide) (Nat.le_trans (Nat.add_le_add_left hO0Range _) hAb))
        (bv64_add_toNat_of_le (n := out1Off) (m := 128) (by decide) (Nat.le_trans (Nat.add_le_add_left hO1Range _) hAb)))
      Entails.rfl
  · intro rets
    refine Entails.trans (AtomSep.sepConj_mono Entails.rfl (hPost _ _ _ rets)) ?_
    refine Entails.trans (AtomSep.Entails.of_eq
      (show _ = ⌜∃ rv, rets = [rv]⌝ ∗
          ((ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full descBs ∗
            (ptsTo (ab 0 + BitVec.ofNat 64 pOff) (.own Qp.full.div2) msg ∗
             ptsTo (ab 0 + BitVec.ofNat 64 pOff) (.own Qp.full.div2) msg) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full (shake256List 128 msg) ∗
            ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full (shake256List 128 msg) ∗ G) ∗ F) by
        dsimp only [descBs]; sep_perm)) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    rw [← hHalf, hGlue]
    exact hCont rv

/-! ## 3. Rodata Constant Alignment, `chunk16` Extraction, & CBD2 Loops (`e2`, `e1`, `r`) -/

private theorem dup8x16_ff03 :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xff03#16 =
      0xff03ff03ff03ff03ff03ff03ff03ff03#128 := by decide
private theorem dup8x16_ffc3 :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xffc3#16 =
      0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 := by decide
private theorem dup8x16_fff3 :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xfff3#16 =
      0xfff3fff3fff3fff3fff3fff3fff3fff3#128 := by decide

private theorem ext_lane8_128 {u v : BitVec 128}
    (h : ∀ i : Fin 16, LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 u i =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 v i) : u = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hL := h ⟨k / 8, by omega⟩
  have hb := congrArg (fun x : BitVec 8 => x.getLsbD (k % 8)) hL
  simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
    BitVec.getLsbD_extractLsb'] at hb
  have hk8 : k % 8 < 8 := Nat.mod_lt _ (by decide)
  have hEq : 8 * (k / 8) + k % 8 = k := Nat.div_add_mod k 8
  simpa [hk8, hEq] using hb

private theorem simdDeinterleave4_16b_bytes_eq (sIdx : Fin 4) (bs : List (BitVec 8)) :
    MlKemV5SimdBridgesWave4.simdDeinterleave4_16b sIdx
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) =
    AsmCore.simdDeinterleaveReg true 0#2 4 sIdx.val
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) := by
  apply ext_lane8_128
  intro e
  have he := e.isLt
  rw [MlKemV5SimdBridgesWave4.lane8_simdDeinterleave4_16b,
    Decaps768ReencNoiseBase.lane8_simdDeinterleaveReg_ld4 bs sIdx.val sIdx.isLt e]
  split_ifs with h1 h2 h3
  · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; congr 1; simp; omega
  · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; congr 1; simp; omega
  · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; congr 1; simp; omega
  · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; congr 1; simp; omega

private theorem simdDeinterleave4_16b_bytes_eq_0 (h : 0 < 4) (bs : List (BitVec 8)) :
    MlKemV5SimdBridgesWave4.simdDeinterleave4_16b ⟨0, h⟩
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) =
    AsmCore.simdDeinterleaveReg true 0#2 4 0
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) :=
  simdDeinterleave4_16b_bytes_eq ⟨0, h⟩ bs

private theorem simdDeinterleave4_16b_bytes_eq_1 (h : 1 < 4) (bs : List (BitVec 8)) :
    MlKemV5SimdBridgesWave4.simdDeinterleave4_16b ⟨1, h⟩
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) =
    AsmCore.simdDeinterleaveReg true 0#2 4 1
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) :=
  simdDeinterleave4_16b_bytes_eq ⟨1, h⟩ bs

private theorem simdDeinterleave4_16b_bytes_eq_2 (h : 2 < 4) (bs : List (BitVec 8)) :
    MlKemV5SimdBridgesWave4.simdDeinterleave4_16b ⟨2, h⟩
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) =
    AsmCore.simdDeinterleaveReg true 0#2 4 2
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) :=
  simdDeinterleave4_16b_bytes_eq ⟨2, h⟩ bs

private theorem simdDeinterleave4_16b_bytes_eq_3 (h : 3 < 4) (bs : List (BitVec 8)) :
    MlKemV5SimdBridgesWave4.simdDeinterleave4_16b ⟨3, h⟩
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) =
    AsmCore.simdDeinterleaveReg true 0#2 4 3
      (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) :=
  simdDeinterleave4_16b_bytes_eq ⟨3, h⟩ bs

private theorem leBytes128_word128_slice {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    leBytes128 (word128OfBytesLE bs off) = (bs.drop off).take 16 := by
  simpa [AtomSep.Pure.readSlice] using
    AtomSep.Pure.leBytes128_word128OfBytesLE_eq_readSlice (bs := bs) (off := off) h

private theorem symBuf_matches_len {sb : SymBuf} {base : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} (hM : sb.Matches (.init base dq bs)) : bs.length = sb.len := by
  rcases hM with ⟨bs1, hEq, hLen, _⟩
  cases hEq
  exact hLen

private theorem symBuf_matches_chunk16_byte
    {sb : SymBuf} {base : BitVec 64} {dq : AtomSep.Dfrac}
    {bs bs0 : List (BitVec 8)} {f : Nat → BitVec 128}
    (hM : sb.Matches (.init base dq bs)) (hCh : sb.chunk16 = some f)
    (hLen0 : bs0.length ≥ sb.len) (hMul16 : sb.len % 16 = 0)
    (hF : ∀ k, 16 * k + 16 ≤ sb.len → f k = word128OfBytesLE bs0 (16 * k))
    {idx : Nat} (hIdx : idx < sb.len)
    (hMiss : lookupNat sb.cache16 (16 * (idx / 16)) = none) :
    bs[idx]? = bs0[idx]? := by
  have hkLt : 16 * (idx / 16) + 16 ≤ sb.len := by omega
  have hSlice := hM.get_chunk16 hCh hMiss hkLt
  rw [hF (idx / 16) hkLt] at hSlice
  have hEnc : Val.encodeLE .w128 (.v128 (word128OfBytesLE bs0 (16 * (idx / 16)))) =
      (bs0.drop (16 * (idx / 16))).take 16 := by
    simpa [Val.encodeLE] using leBytes128_word128_slice (bs := bs0) (off := 16 * (idx / 16)) (by omega)
  rw [hEnc] at hSlice
  have hMod : idx % 16 < 16 := Nat.mod_lt _ (by decide)
  have hElem := congrArg (fun l : List (BitVec 8) => l[idx % 16]?) hSlice
  simp only [List.getElem?_take, hMod, ↓reduceIte, List.getElem?_drop] at hElem
  have hEq : 16 * (idx / 16) + idx % 16 = idx := Nat.div_add_mod idx 16
  simpa [hEq] using hElem

private theorem poly16ToBytes_eq_of_slices {bs : List (BitVec 8)} {baseOff : Nat} {p : Poly16}
    (_hLen : baseOff + 512 ≤ bs.length)
    (hVec : ∀ k : Fin 32,
      (bs.drop (baseOff + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p k))) :
    (bs.drop baseOff).take 512 = Encaps2Defs.poly16ToBytes p := by
  have hPBytesLen : (Encaps2Defs.poly16ToBytes p).length = 512 := Encaps2Defs.poly16ToBytes_length p
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 512
  · have hK : j / 16 < 32 := by omega
    have hMod : j % 16 < 16 := Nat.mod_lt _ (by decide)
    have hL : (bs.drop (baseOff + 16 * (j / 16))).take 16 =
        leBytes128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨j / 16, hK⟩) := by
      simpa [Val.encodeLE] using hVec ⟨j / 16, hK⟩
    have hR : ((Encaps2Defs.poly16ToBytes p).drop (16 * (j / 16))).take 16 =
        leBytes128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p ⟨j / 16, hK⟩) := by
      have h1 := leBytes128_word128_slice (bs := Encaps2Defs.poly16ToBytes p) (off := 16 * (j / 16))
        (by rw [hPBytesLen]; omega)
      rw [← h1, Encaps2Defs.word128_eq_polyVec128 (Encaps2Defs.poly16ToBytes p) ⟨j / 16, hK⟩,
        Encaps2Defs.polyVec128_bytesToPoly16_poly16ToBytes]
    have hEq16 := hL.trans hR.symm
    have hEl := congrArg (fun l : List (BitVec 8) => l[j % 16]?) hEq16
    simp only [List.getElem?_take, hMod, ↓reduceIte, List.getElem?_drop] at hEl
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
    have hIdx1 : baseOff + j = baseOff + 16 * (j / 16) + j % 16 := by omega
    have hIdx2 : j = 16 * (j / 16) + j % 16 := by omega
    rw [hIdx1, hEl, ← hIdx2]
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]

private theorem symBuf_matches_poly16
    {sb : SymBuf} {base : BitVec 64} {dq : AtomSep.Dfrac}
    {bs : List (BitVec 8)} {baseOff : Nat} {p : Poly16}
    (hM : sb.Matches (.init base dq bs))
    (hLen : baseOff + 512 ≤ sb.len)
    (hAll : ∀ k : Fin 32,
      lookupNat sb.cache16 (baseOff + 16 * k.val) =
        some (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p k)) :
    (bs.drop baseOff).take 512 = Encaps2Defs.poly16ToBytes p := by
  have hBsLen : bs.length = sb.len := symBuf_matches_len hM
  apply poly16ToBytes_eq_of_slices (by omega)
  intro k
  exact (hM.get_cache16 (hAll k)).2.2

private theorem ptsTo_split_32976_8_8 {base : BitVec 64} {bs : List (BitVec 8)}
    (hBase : base.toNat + 32992 ≤ 2 ^ 64) (hLen : bs.length = 32992) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take 32976) ∗
       ptsTo (base + 32976#64) .full ((bs.drop 32976).take 8) ∗
       ptsTo (base + 32984#64) .full (bs.drop 32984)) := by
  simpa [show (32976 + 8 : Nat) = 32984 by decide] using
    ptsTo_split_slice (base := base) (bs := bs) (off := 32976) (len := 8) (by omega) (by omega)

private theorem ro_eq_3d0 :
    word128OfBytesLE cst16_off2700Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0 := by decide
private theorem ro_eq_3e0 :
    word128OfBytesLE cst16_off2710Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0 := by decide
private theorem ro_eq_460 :
    word128OfBytesLE cst16_off25a0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0 := by decide
private theorem ro_eq_470 :
    word128OfBytesLE cst16_off25b0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0 := by decide
private theorem ro_eq_480 :
    word128OfBytesLE cst16_off25c0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0 := by decide
private theorem ro_eq_490 :
    word128OfBytesLE cst16_off25d0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0 := by decide
private theorem ro_eq_4a0 :
    word128OfBytesLE cst16_off25e0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4a0Atom.bytes 0 := by decide
private theorem ro_eq_4b0 :
    word128OfBytesLE cst16_off25f0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4b0Atom.bytes 0 := by decide
private theorem ro_eq_4c0 :
    word128OfBytesLE cst16_off2600Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4c0Atom.bytes 0 := by decide
private theorem ro_eq_4d0 :
    word128OfBytesLE cst16_off2610Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4d0Atom.bytes 0 := by decide
private theorem ro_eq_4e0 :
    word128OfBytesLE cst16_off2620Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4e0Atom.bytes 0 := by decide
private theorem ro_eq_4f0 :
    word128OfBytesLE cst16_off2630Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4f0Atom.bytes 0 := by decide
private theorem ro_eq_500 :
    word128OfBytesLE cst16_off2640Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off500Atom.bytes 0 := by decide
private theorem ro_eq_510 :
    word128OfBytesLE cst16_off2650Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off510Atom.bytes 0 := by decide
private theorem ro_eq_520 :
    word128OfBytesLE cst16_off2660Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off520Atom.bytes 0 := by decide
private theorem ro_eq_530 :
    word128OfBytesLE cst16_off2670Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off530Atom.bytes 0 := by decide
private theorem ro_eq_540 :
    word128OfBytesLE cst16_off2680Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off540Atom.bytes 0 := by decide
private theorem ro_eq_550 :
    word128OfBytesLE cst16_off2690Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off550Atom.bytes 0 := by decide
private theorem ro_eq_560 :
    word128OfBytesLE cst16_off26a0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off560Atom.bytes 0 := by decide
private theorem ro_eq_570 :
    word128OfBytesLE cst16_off26b0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off570Atom.bytes 0 := by decide
private theorem ro_eq_580 :
    word128OfBytesLE cst16_off26c0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off580Atom.bytes 0 := by decide
private theorem ro_eq_590 :
    word128OfBytesLE cst16_off26d0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off590Atom.bytes 0 := by decide
private theorem ro_eq_5a0 :
    word128OfBytesLE cst16_off26e0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5a0Atom.bytes 0 := by decide
private theorem ro_eq_5b0 :
    word128OfBytesLE cst16_off26f0Atom.bytes 0 =
      word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5b0Atom.bytes 0 := by decide

/-- The 22 spilled CBD2 shuffle constants at `ab 0 + [2128..2480)` (`chunks 133..154`) expressed
    directly using the `libcrux_ml_kem_cst16_off460..off5b0Atom` terms of `Decaps768ReencNoiseCbdPure`. -/
private def cbd2CstChunk (k : Nat) : Option (BitVec 128) :=
  match k with
  | 106 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0)
  | 107 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
  | 133 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5b0Atom.bytes 0)
  | 134 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5a0Atom.bytes 0)
  | 135 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off590Atom.bytes 0)
  | 136 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off580Atom.bytes 0)
  | 137 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off570Atom.bytes 0)
  | 138 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off560Atom.bytes 0)
  | 139 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off550Atom.bytes 0)
  | 140 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off540Atom.bytes 0)
  | 141 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off530Atom.bytes 0)
  | 142 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off520Atom.bytes 0)
  | 143 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off510Atom.bytes 0)
  | 144 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off500Atom.bytes 0)
  | 145 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4f0Atom.bytes 0)
  | 146 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4e0Atom.bytes 0)
  | 147 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4d0Atom.bytes 0)
  | 148 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4a0Atom.bytes 0)
  | 149 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0)
  | 150 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0)
  | 151 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0)
  | 152 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0)
  | 153 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4c0Atom.bytes 0)
  | 154 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
  | _ => none

private theorem cbd2CstChunk_bounds {k : Nat} {v : BitVec 128} (h : cbd2CstChunk k = some v) :
    (106 ≤ k ∧ k ≤ 107) ∨ (133 ≤ k ∧ k ≤ 154) := by
  by_cases h1 : (106 ≤ k ∧ k ≤ 107) ∨ (133 ≤ k ∧ k ≤ 154)
  · exact h1
  · exfalso; unfold cbd2CstChunk at h; split at h <;> (try exact h1 (by decide)); cases h

private def stackHasCbd2Csts (bs : List (BitVec 8)) : Prop :=
  ∀ k v, cbd2CstChunk k = some v → (bs.drop (16 * k)).take 16 = leBytes128 v

/-- Smoke test: step one half of `e2` CBD2 (`b205..b210`) with symbolic `c0..c3` and check
    that all 16 output vectors match `hwCbd2OutVec`! -/
private def chunkWithOv (f : Nat → BitVec 128) (ov : Nat → Option (BitVec 128)) (k : Nat) :
    BitVec 128 :=
  match ov k with
  | some v => v
  | none => f k

private def cbd2Ov (inBaseChunk : Nat) (c0 c1 c2 c3 : BitVec 128) (k : Nat) :
    Option (BitVec 128) :=
  match cbd2CstChunk k with
  | some v => some v
  | none =>
      if Nat.beq k inBaseChunk then some c0
      else if Nat.beq k (inBaseChunk + 1) then some c1
      else if Nat.beq k (inBaseChunk + 2) then some c2
      else if Nat.beq k (inBaseChunk + 3) then some c3
      else none

private theorem chunkWithOv_cbd2Ov_eq {bs : List (BitVec 8)} {inBaseChunk : Nat}
    {bs64 : List (BitVec 8)}
    (hLen : bs.length = 32976) (hCst : stackHasCbd2Csts bs)
    (hIn : 16 * inBaseChunk + 64 ≤ 32976)
    (hBs64 : (bs.drop (16 * inBaseChunk)).take 64 = bs64)
    (hBs64Len : bs64.length = 64) :
    chunkWithOv (fun k => word128OfBytesLE bs (16 * k))
      (cbd2Ov inBaseChunk (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
        (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48)) =
      (fun k => word128OfBytesLE bs (16 * k)) := by
  funext k
  unfold chunkWithOv cbd2Ov
  cases hC : cbd2CstChunk k with
  | some v =>
    have hSlice := hCst k v hC
    have hW := congrArg (fun l => word128OfBytesLE l 0) hSlice
    have h1 : word128OfBytesLE ((bs.drop (16 * k)).take 16) 0 = word128OfBytesLE bs (16 * k) := by
      have hDrop : (bs.drop (16 * k)).take 16 = leBytes128 (word128OfBytesLE bs (16 * k)) := by
        have hk : 16 * k + 16 ≤ bs.length := by
          have := cbd2CstChunk_bounds hC; omega
        exact (leBytes128_word128_slice (by omega)).symm
      rw [hDrop, AtomSep.Pure.word128OfBytesLE_leBytes128]
    rw [h1, AtomSep.Pure.word128OfBytesLE_leBytes128] at hW
    exact hW.symm
  | none =>
    have hChunk : ∀ j < 4,
        word128OfBytesLE bs64 (16 * j) = word128OfBytesLE bs (16 * (inBaseChunk + j)) := by
      intro j hj
      have hSl : (bs64.drop (16 * j)).take 16 = (bs.drop (16 * (inBaseChunk + j))).take 16 := by
        rw [← hBs64, List.drop_take, List.drop_drop, List.take_take]
        have hMin : min 16 (64 - 16 * j) = 16 := by omega
        rw [hMin]; congr 2; omega
      have hL1 : (bs64.drop (16 * j)).take 16 = leBytes128 (word128OfBytesLE bs64 (16 * j)) :=
        (leBytes128_word128_slice (by omega)).symm
      have hL2 : (bs.drop (16 * (inBaseChunk + j))).take 16 =
          leBytes128 (word128OfBytesLE bs (16 * (inBaseChunk + j))) :=
        (leBytes128_word128_slice (by omega)).symm
      rw [hL1, hL2] at hSl
      have hW := congrArg (fun l => word128OfBytesLE l 0) hSl
      simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hW
    by_cases h0 : k = inBaseChunk
    · subst h0; simp [hChunk 0 (by omega)]
    · by_cases h1 : k = inBaseChunk + 1
      · subst h1; simp [show ¬(Nat.beq (inBaseChunk + 1) inBaseChunk = true) by simp, hChunk 1 (by omega)]
      · by_cases h2 : k = inBaseChunk + 2
        · subst h2
          simp [show ¬(Nat.beq (inBaseChunk + 2) inBaseChunk = true) by simp,
                show ¬(Nat.beq (inBaseChunk + 2) (inBaseChunk + 1) = true) by simp,
                hChunk 2 (by omega)]
        · by_cases h3 : k = inBaseChunk + 3
          · subst h3
            simp [show ¬(Nat.beq (inBaseChunk + 3) inBaseChunk = true) by simp,
                  show ¬(Nat.beq (inBaseChunk + 3) (inBaseChunk + 1) = true) by simp,
                  show ¬(Nat.beq (inBaseChunk + 3) (inBaseChunk + 2) = true) by simp,
                  hChunk 3 (by omega)]
          · simp [show ¬(Nat.beq k inBaseChunk = true) by simp [h0],
                  show ¬(Nat.beq k (inBaseChunk + 1) = true) by simp [h1],
                  show ¬(Nat.beq k (inBaseChunk + 2) = true) by simp [h2],
                  show ¬(Nat.beq k (inBaseChunk + 3) = true) by simp [h3]]

private theorem kencBlocks_len : mlkemV5KyberEnc_l1.blocks.length = 310 := by decide +kernel

private def blkOps (bid : Nat) : List Op :=
  (mlkemV5KyberEnc_l1.blocks[bid]!).ops

private def blkOpsFE (bid : Nat) : List Op :=
  match mlkemV5KyberEnc_l1.blocks[bid]? with | some b => b.ops | none => []

private theorem blkOpsFE_eq {bid : Nat} (h : bid < mlkemV5KyberEnc_l1.blocks.length) :
    blkOpsFE bid = blkOps bid := by
  unfold blkOpsFE blkOps
  rw [List.getElem?_eq_getElem h, List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem h]; rfl

private inductive NChunkEnv (α : Type) where
  | c0 (rest : List (α × α × α × α × α × α × α × α))
  | c1 (a0 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c2 (a0 a1 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c3 (a0 a1 a2 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c4 (a0 a1 a2 a3 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c5 (a0 a1 a2 a3 a4 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (rest : List (α × α × α × α × α × α × α × α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (rest : List (α × α × α × α × α × α × α × α))

private def NChunkEnv.push {α : Type} (v : α) : NChunkEnv α → NChunkEnv α
  | .c0 rest => .c1 v rest
  | .c1 a0 rest => .c2 v a0 rest
  | .c2 a0 a1 rest => .c3 v a0 a1 rest
  | .c3 a0 a1 a2 rest => .c4 v a0 a1 a2 rest
  | .c4 a0 a1 a2 a3 rest => .c5 v a0 a1 a2 a3 rest
  | .c5 a0 a1 a2 a3 a4 rest => .c6 v a0 a1 a2 a3 a4 rest
  | .c6 a0 a1 a2 a3 a4 a5 rest => .c7 v a0 a1 a2 a3 a4 a5 rest
  | .c7 a0 a1 a2 a3 a4 a5 a6 rest => .c0 ((v, a0, a1, a2, a3, a4, a5, a6) :: rest)

private def NChunkEnv.pushRev {α : Type} (xs : List α) (ce : NChunkEnv α) : NChunkEnv α :=
  xs.foldl (fun c v => c.push v) ce

private def NChunkEnv.ofArgs {α : Type} (args : List α) : NChunkEnv α :=
  NChunkEnv.pushRev args (.c0 [])

private def NChunkEnv.ofEnv {α : Type} (env : List α) : NChunkEnv α :=
  NChunkEnv.ofArgs env.reverse

private def NChunkEnv.getBlocks {α : Type} (d : α) :
    List (α × α × α × α × α × α × α × α) → Nat → Nat → α
  | [], _, _ => d
  | (b0, b1, b2, b3, b4, b5, b6, b7) :: rest, q, r =>
      match q with
      | 0 => match r with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3
        | 4 => b4 | 5 => b5 | 6 => b6 | _ => b7
      | q' + 1 => NChunkEnv.getBlocks d rest q' r

private def NChunkEnv.getD {α : Type} (d : α) : NChunkEnv α → Nat → α
  | .c0 rest, i => NChunkEnv.getBlocks d rest (i / 8) (i % 8)
  | .c1 a0 rest, i =>
      match i with | 0 => a0 | i' + 1 => NChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c2 a0 a1 rest, i =>
      match i with | 0 => a0 | 1 => a1 | i' + 2 => NChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c3 a0 a1 a2 rest, i =>
      match i with | 0 => a0 | 1 => a1 | 2 => a2 | i' + 3 => NChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c4 a0 a1 a2 a3 rest, i =>
      match i with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3
      | i' + 4 => NChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c5 a0 a1 a2 a3 a4 rest, i =>
      match i with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4
      | i' + 5 => NChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c6 a0 a1 a2 a3 a4 a5 rest, i =>
      match i with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5
      | i' + 6 => NChunkEnv.getBlocks d rest (i' / 8) (i' % 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 rest, i =>
      match i with
      | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6
      | i' + 7 => NChunkEnv.getBlocks d rest (i' / 8) (i' % 8)

private def NChunkEnv.toBlocks {α : Type} : List (α × α × α × α × α × α × α × α) → List α
  | [] => []
  | (b0, b1, b2, b3, b4, b5, b6, b7) :: rest =>
      b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: NChunkEnv.toBlocks rest

private def NChunkEnv.toList {α : Type} : NChunkEnv α → List α
  | .c0 rest => NChunkEnv.toBlocks rest
  | .c1 a0 rest => a0 :: NChunkEnv.toBlocks rest
  | .c2 a0 a1 rest => a0 :: a1 :: NChunkEnv.toBlocks rest
  | .c3 a0 a1 a2 rest => a0 :: a1 :: a2 :: NChunkEnv.toBlocks rest
  | .c4 a0 a1 a2 a3 rest => a0 :: a1 :: a2 :: a3 :: NChunkEnv.toBlocks rest
  | .c5 a0 a1 a2 a3 a4 rest => a0 :: a1 :: a2 :: a3 :: a4 :: NChunkEnv.toBlocks rest
  | .c6 a0 a1 a2 a3 a4 a5 rest => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: NChunkEnv.toBlocks rest
  | .c7 a0 a1 a2 a3 a4 a5 a6 rest => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: NChunkEnv.toBlocks rest

private theorem NChunkEnv.toList_push {α : Type} (v : α) (ce : NChunkEnv α) :
    (ce.push v).toList = v :: ce.toList := by
  cases ce <;> rfl

private theorem NChunkEnv.toList_pushRev {α : Type} (xs : List α) (ce : NChunkEnv α) :
    (ce.pushRev xs).toList = xs.reverse ++ ce.toList := by
  induction xs generalizing ce with
  | nil => rfl
  | cons x xs ih =>
      change (NChunkEnv.pushRev xs (ce.push x)).toList = (x :: xs).reverse ++ ce.toList
      rw [ih (ce.push x), NChunkEnv.toList_push, List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem NChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (NChunkEnv.ofArgs args).toList = args.reverse := by
  simpa [NChunkEnv.ofArgs, NChunkEnv.toList, NChunkEnv.toBlocks] using NChunkEnv.toList_pushRev args (.c0 [])

private theorem NChunkEnv.toList_ofEnv {α : Type} (env : List α) :
    (NChunkEnv.ofEnv env).toList = env := by
  rw [NChunkEnv.ofEnv, NChunkEnv.toList_ofArgs, List.reverse_reverse]

private theorem NChunkEnv.getBlocks_eq {α : Type} (d : α) :
    ∀ (rest : List (α × α × α × α × α × α × α × α)) (i : Nat),
      NChunkEnv.getBlocks d rest (i / 8) (i % 8) = (NChunkEnv.toBlocks rest).getD i d
  | [], i => by simp [NChunkEnv.getBlocks, NChunkEnv.toBlocks]
  | (b0, b1, b2, b3, b4, b5, b6, b7) :: rest, i => by
      by_cases hi : i < 8
      · rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
        match i, hi with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · have hdiv : i / 8 = (i - 8) / 8 + 1 := by omega
        have hmod : i % 8 = (i - 8) % 8 := by omega
        rw [hdiv, hmod]
        simp only [NChunkEnv.getBlocks, NChunkEnv.toBlocks]
        rw [NChunkEnv.getBlocks_eq d rest (i - 8)]
        obtain ⟨k, rfl⟩ : ∃ k, i = k + 8 := ⟨i - 8, by omega⟩
        simp [List.getD]

private theorem NChunkEnv.getD_eq_toList {α : Type} (d : α) (ce : NChunkEnv α) (i : Nat) :
    ce.getD d i = ce.toList.getD i d := by
  cases ce with
  | c0 rest => exact NChunkEnv.getBlocks_eq d rest i
  | c1 a0 rest => cases i with | zero => rfl | succ i' => exact NChunkEnv.getBlocks_eq d rest i'
  | c2 a0 a1 rest => match i with | 0 | 1 => rfl | i' + 2 => exact NChunkEnv.getBlocks_eq d rest i'
  | c3 a0 a1 a2 rest => match i with | 0 | 1 | 2 => rfl | i' + 3 => exact NChunkEnv.getBlocks_eq d rest i'
  | c4 a0 a1 a2 a3 rest => match i with | 0 | 1 | 2 | 3 => rfl | i' + 4 => exact NChunkEnv.getBlocks_eq d rest i'
  | c5 a0 a1 a2 a3 a4 rest => match i with | 0 | 1 | 2 | 3 | 4 => rfl | i' + 5 => exact NChunkEnv.getBlocks_eq d rest i'
  | c6 a0 a1 a2 a3 a4 a5 rest => match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl | i' + 6 => exact NChunkEnv.getBlocks_eq d rest i'
  | c7 a0 a1 a2 a3 a4 a5 a6 rest => match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl | i' + 7 => exact NChunkEnv.getBlocks_eq d rest i'

private def nEnvGet (ce : NChunkEnv SymVal) (v : VarId) : SymVal :=
  ce.getD (.val (.int .w64 0#64)) v

private theorem nEnvGet_eq (ce : NChunkEnv SymVal) (v : VarId) :
    nEnvGet ce v = symEnvGet ce.toList v := by
  unfold nEnvGet symEnvGet
  exact NChunkEnv.getD_eq_toList (SymVal.val (.int .w64 0#64)) ce v

private theorem nEnvGet_map_eq (ce : NChunkEnv SymVal) (vs : List VarId) :
    vs.map (nEnvGet ce) = vs.map (symEnvGet ce.toList) :=
  List.map_congr_left fun v _ => nEnvGet_eq ce v

private def stepMlKemOpEnvFE (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (fe : NChunkEnv SymVal) (sbufs : List SymBuf) :
    Option (NChunkEnv SymVal × List SymBuf) :=
  match op with
  | .pure p argVars => (stepMlKemPure symMap allocaMap p (argVars.map (nEnvGet fe))).map fun sv => (fe.push sv, sbufs)
  | .assert condVar => match nEnvGet fe condVar with | .val (.bool true) => some (fe, sbufs) | _ => none
  | .isaRaw id argVars =>
      (MlKemV5BufSim.extractVals (argVars.map (nEnvGet fe))).bind fun vals =>
        (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushRev (outs.map .val), sbufs)
  | .load w addrVar =>
      match nEnvGet fe addrVar with
      | .ptr i off => (sbufs[i]?).bind fun sb => (MlKemV5BufSim.symBufLoad sb w off).map fun v => (fe.push (.val v), sbufs)
      | _ => none
  | .store w addrVar valVar =>
      match nEnvGet fe addrVar with
      | .ptr i off => (sbufs[i]?).bind fun sb => (MlKemV5BufSim.symBufStore sb w off (nEnvGet fe valVar)).map fun sb' => (fe, sbufs.set i sb')
      | _ => none
  | _ => none

private def stepMlKemOpsEnvFE (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → NChunkEnv SymVal → List SymBuf → Option (NChunkEnv SymVal × List SymBuf)
  | [], fe, sbufs => some (fe, sbufs)
  | op :: rest, fe, sbufs =>
      match stepMlKemOpEnvFE symMap allocaMap op fe sbufs with
      | none => none
      | some (fe', sbufs') => stepMlKemOpsEnvFE symMap allocaMap rest fe' sbufs'

private theorem stepMlKemOpEnvFE_sound {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {op : Op} {fe fe' : NChunkEnv SymVal} {sbufs sbufs' : List SymBuf}
    (h : stepMlKemOpEnvFE symMap allocaMap op fe sbufs = some (fe', sbufs')) :
    MlKemV5BufSim.stepMlKemOp symMap allocaMap op fe.toList sbufs = some (fe'.toList, sbufs') := by
  cases op with
  | pure p argVars =>
      simp only [stepMlKemOpEnvFE, nEnvGet_map_eq, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨sv, hP, rfl, rfl⟩
      simp [MlKemV5BufSim.stepMlKemOp, hP, NChunkEnv.toList_push]
  | assert condVar =>
      simp only [stepMlKemOpEnvFE, nEnvGet_eq] at h
      cases hG : symEnvGet fe.toList condVar with
      | val v =>
          rw [hG] at h
          cases v with
          | bool b =>
              cases b with
              | true => cases h; simp [MlKemV5BufSim.stepMlKemOp, hG]
              | false => cases h
          | _ => cases h
      | _ => rw [hG] at h; cases h
  | isaRaw id argVars =>
      simp only [stepMlKemOpEnvFE, nEnvGet_map_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      rcases h with ⟨vals, hEx, outs, hRaw, rfl, rfl⟩
      simp only [MlKemV5BufSim.stepMlKemOp, hEx, hRaw, Option.bind_some, Option.map_some,
        NChunkEnv.toList_pushRev, List.map_reverse]
  | load w addrVar =>
      simp only [stepMlKemOpEnvFE, nEnvGet_eq] at h
      cases hG : symEnvGet fe.toList addrVar with
      | ptr i off =>
          rw [hG] at h
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨sb, hSb, v, hLd, rfl, rfl⟩
          simp [MlKemV5BufSim.stepMlKemOp, hG, hSb, hLd, NChunkEnv.toList_push]
      | _ => rw [hG] at h; cases h
  | store w addrVar valVar =>
      simp only [stepMlKemOpEnvFE, nEnvGet_eq] at h
      cases hG : symEnvGet fe.toList addrVar with
      | ptr i off =>
          rw [hG] at h
          simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
          rcases h with ⟨sb, hSb, sb', hSt, rfl, rfl⟩
          simp [MlKemV5BufSim.stepMlKemOp, hG, hSb, hSt]
      | _ => rw [hG] at h; cases h
  | _ => cases h

private theorem stepMlKemOpsEnvFE_sound {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal} :
    ∀ (ops : List Op) {fe fe' : NChunkEnv SymVal} {sbufs sbufs' : List SymBuf},
      stepMlKemOpsEnvFE symMap allocaMap ops fe sbufs = some (fe', sbufs') →
      stepMlKemOpsFast symMap allocaMap ops fe.toList sbufs = some (fe'.toList, sbufs')
  | [], _, _, _, _, h => by cases h; rfl
  | op :: rest, fe, fe', sbufs, sbufs', h => by
      unfold stepMlKemOpsEnvFE at h
      cases h1 : stepMlKemOpEnvFE symMap allocaMap op fe sbufs with
      | none => rw [h1] at h; cases h
      | some p =>
          rcases p with ⟨fe1, s1⟩; rw [h1] at h
          have hS1 := stepMlKemOpEnvFE_sound h1
          have hS2 := stepMlKemOpsEnvFE_sound rest h
          rw [MlKemV5BufSim.stepMlKemOpsFast_eq] at hS2 ⊢
          simp only [stepMlKemOps, hS1, Option.bind_some, hS2]

private theorem stepMlKemOpsFast_preserves_discarded {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} :
    ∀ (ops : List Op) {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf},
      stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs') →
      ∀ (i : Nat) (sb : SymBuf), sbufs[i]? = some sb → isDfracFull sb.dq = false → sbufs'[i]? = some sb
  | [], _, _, _, _, h, i, sb, hG, _ => by cases h; exact hG
  | op :: rest, senv, senv', sbufs, sbufs', h, i, sb, hG, hND => by
      rw [MlKemV5BufSim.stepMlKemOpsFast_eq] at h
      simp only [stepMlKemOps] at h
      cases h1 : MlKemV5BufSim.stepMlKemOp symMap allocaMap op senv sbufs with
      | none => rw [h1] at h; cases h
      | some p =>
          rcases p with ⟨e1, b1⟩; rw [h1, Option.bind_some] at h
          have hStep : b1[i]? = some sb := by
            unfold MlKemV5BufSim.stepMlKemOp at h1
            cases op with
            | pure _ _ => simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1; rcases h1 with ⟨_, _, _, rfl⟩; exact hG
            | assert v =>
                dsimp only at h1
                cases hV : symEnvGet senv v with
                | val vv =>
                    rw [hV] at h1
                    cases vv with
                    | bool b => cases b <;> cases h1; exact hG
                    | _ => cases h1
                | _ => rw [hV] at h1; cases h1
            | isaRaw _ _ => simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1; rcases h1 with ⟨_, _, _, _, _, rfl⟩; exact hG
            | load _ a =>
                dsimp only at h1
                cases hA : symEnvGet senv a with
                | ptr _ _ => rw [hA] at h1; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1; rcases h1 with ⟨_, _, _, _, _, rfl⟩; exact hG
                | _ => rw [hA] at h1; cases h1
            | store w a _ =>
                dsimp only at h1
                cases hA : symEnvGet senv a with
                | ptr j off =>
                    rw [hA] at h1
                    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h1
                    rcases h1 with ⟨sbJ, hJ, sbJ', hSt, _, rfl⟩
                    by_cases hEq : j = i
                    · subst hEq; rw [hG] at hJ; cases hJ
                      unfold MlKemV5BufSim.symBufStore at hSt; simp [hND] at hSt
                    · rw [List.getElem?_set_ne hEq, hG]
                | _ => rw [hA] at h1; cases h1
            | _ => cases h1
          rw [← MlKemV5BufSim.stepMlKemOpsFast_eq] at h
          exact stepMlKemOpsFast_preserves_discarded rest h i sb hStep hND

private theorem runBrChain_preserves_discarded {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} :
    ∀ (n : Nat) {b b' : BlockId} {sargs a' : List SymVal} {sbufs sbufs' : List SymBuf},
      runBrChain mlkemV5KyberEnc_l1 symMap allocaMap n b sargs sbufs = some (b', a', sbufs') →
      ∀ (i : Nat) (sb : SymBuf), sbufs[i]? = some sb → isDfracFull sb.dq = false → sbufs'[i]? = some sb
  | 0, _, _, _, _, _, _, h, i, sb, hG, _ => by cases h; exact hG
  | n + 1, b, b', sargs, a', sbufs, sbufs', h, i, sb, hG, hND => by
      simp only [runBrChain] at h
      cases h1 : MlKemV5BufSim.stepBlockBrFast mlkemV5KyberEnc_l1 symMap allocaMap b sargs sbufs with
      | none => rw [h1] at h; cases h
      | some p =>
          rcases p with ⟨b1, a1, bs1⟩; rw [h1, Option.bind_some] at h
          unfold MlKemV5BufSim.stepBlockBrFast at h1
          cases hBlk : mlkemV5KyberEnc_l1.blocks[b]? with
          | none => rw [hBlk] at h1; cases h1
          | some blk =>
              rw [hBlk] at h1; dsimp only at h1
              cases hT : blk.term with
              | br nb na =>
                  rw [hT] at h1; dsimp only at h1
                  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h1
                  rcases h1 with ⟨⟨e1, bs1'⟩, hOps, _, _, rfl⟩
                  exact runBrChain_preserves_discarded n h i sb
                    (stepMlKemOpsFast_preserves_discarded blk.ops hOps i sb hG hND) hND
              | _ => rw [hT] at h1; cases h1

private theorem list_eq_cons_of_getElem?_tail {α : Type} {xs ys : List α} {x : α}
    (hLen : xs.length = (x :: ys).length) (h0 : xs[0]? = some x)
    (hTail : ∀ k < ys.length, xs[k + 1]? = ys[k]?) : xs = x :: ys := by
  refine List.ext_getElem hLen fun i hi1 hi2 => ?_
  cases i with
  | zero =>
      have h1 : xs[0]? = some xs[0] := List.getElem?_eq_getElem hi1
      rw [h1] at h0; exact Option.some.inj h0
  | succ k =>
      have hk : k < ys.length := by simp at hi2; omega
      have hT := hTail k hk
      rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hk] at hT
      exact Option.some.inj hT

private def e2PartBEnv (x20 : BitVec 64) (half : Nat) (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 : SymVal) : List SymVal :=
  [ .val (.v128 ah1), .val (.v128 ah0), .val (.v128 hi0), .val (.v128 lo0),
    .val (.v128 hi1), .val (.v128 lo1),
    d0, d1, d2, d3, d4, d5,
    .val (.v128 15577128263718858478524816087515139#128),
    d6, d7, d8, d9, d10, d11, d12, d13,
    .ptr 0 33056, .val (.int .w64 x20), .ptr 0 12880,
    .ptr 0 2000, .ptr 0 2032, .ptr 0 (32784 + 64 * half + 64),
    .val (.int .w64 (BitVec.ofNat 64 (256 * half))) ]

private def extractE2Live (l : List SymVal) : Nat × List SymVal × Option SymVal × List SymVal :=
  (l.length, l.take 6, l[12]?, l.drop 21)

private theorem list_eq_28_of_live (l : List SymVal)
    (a0 a1 a2 a3 a4 a5 a12 a21 a22 a23 a24 a25 a26 a27 : SymVal)
    (h : extractE2Live l = (28, [a0, a1, a2, a3, a4, a5], some a12, [a21, a22, a23, a24, a25, a26, a27])) :
    ∃ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13,
      l = [a0, a1, a2, a3, a4, a5, d0, d1, d2, d3, d4, d5, a12,
           d6, d7, d8, d9, d10, d11, d12, d13, a21, a22, a23, a24, a25, a26, a27] := by
  dsimp only [extractE2Live] at h
  rcases Prod.mk.inj h with ⟨hLen, hRest⟩
  rcases Prod.mk.inj hRest with ⟨hHead, hRest2⟩
  rcases Prod.mk.inj hRest2 with ⟨h12, hTail⟩
  have h12' : l[12]'(by rw [hLen]; decide) = a12 :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by rw [hLen]; decide), h12])
  refine ⟨l[6]'(by rw [hLen]; decide), l[7]'(by rw [hLen]; decide), l[8]'(by rw [hLen]; decide),
    l[9]'(by rw [hLen]; decide), l[10]'(by rw [hLen]; decide), l[11]'(by rw [hLen]; decide),
    l[13]'(by rw [hLen]; decide), l[14]'(by rw [hLen]; decide), l[15]'(by rw [hLen]; decide),
    l[16]'(by rw [hLen]; decide), l[17]'(by rw [hLen]; decide), l[18]'(by rw [hLen]; decide),
    l[19]'(by rw [hLen]; decide), l[20]'(by rw [hLen]; decide), ?_⟩
  have hSplit : l = l.take 6 ++ ((l.drop 6).take 15) ++ l.drop 21 := by
    rw [show l.drop 21 = (l.drop 6).drop 15 by rw [List.drop_drop], List.append_assoc,
        List.take_append_drop, List.take_append_drop]
  have hMid : (l.drop 6).take 15 =
      [l[6]'(by rw [hLen]; decide), l[7]'(by rw [hLen]; decide), l[8]'(by rw [hLen]; decide),
       l[9]'(by rw [hLen]; decide), l[10]'(by rw [hLen]; decide), l[11]'(by rw [hLen]; decide),
       l[12]'(by rw [hLen]; decide), l[13]'(by rw [hLen]; decide), l[14]'(by rw [hLen]; decide),
       l[15]'(by rw [hLen]; decide), l[16]'(by rw [hLen]; decide), l[17]'(by rw [hLen]; decide),
       l[18]'(by rw [hLen]; decide), l[19]'(by rw [hLen]; decide), l[20]'(by rw [hLen]; decide)] := by
    rw [list_drop_take_succ l 6 14 (by rw [hLen]; decide), list_drop_take_succ l 7 13 (by rw [hLen]; decide),
        list_drop_take_succ l 8 12 (by rw [hLen]; decide), list_drop_take_succ l 9 11 (by rw [hLen]; decide),
        list_drop_take_succ l 10 10 (by rw [hLen]; decide), list_drop_take_succ l 11 9 (by rw [hLen]; decide),
        list_drop_take_succ l 12 8 (by rw [hLen]; decide), list_drop_take_succ l 13 7 (by rw [hLen]; decide),
        list_drop_take_succ l 14 6 (by rw [hLen]; decide), list_drop_take_succ l 15 5 (by rw [hLen]; decide),
        list_drop_take_succ l 16 4 (by rw [hLen]; decide), list_drop_take_succ l 17 3 (by rw [hLen]; decide),
        list_drop_take_succ l 18 2 (by rw [hLen]; decide), list_drop_take_succ l 19 1 (by rw [hLen]; decide),
        list_drop_take_succ l 20 0 (by rw [hLen]; decide), List.take_zero]
  conv_lhs => rw [hSplit, hHead, hTail, hMid, h12']
  rfl

private def e2HalfPartAStep (base x20 : BitVec 64) (f : Nat → BitVec 128)
    (bs64 : List (BitVec 8)) (half : Nat) :=
  let c0 := word128OfBytesLE bs64 0
  let c1 := word128OfBytesLE bs64 16
  let c2 := word128OfBytesLE bs64 32
  let c3 := word128OfBytesLE bs64 48
  let sb0 : SymBuf :=
    { base := base, len := 32976,
      chunk16 := some (chunkWithOv f (cbd2Ov (2049 + 4 * half) c0 c1 c2 c3)) }
  let sargs0 : List SymVal := [
    .val (.int .w64 (BitVec.ofNat 64 (256 * half))),
    .ptr 0 (32784 + 64 * half),
    .ptr 0 12880,
    .val (.int .w64 x20),
    .ptr 0 33056
  ]
  let preEnv : List SymVal := [
    .val (.v128 (AsmCore.simdDeinterleaveReg true 0#2 4 3 c0 c1 c2 c3)),
    .val (.v128 (AsmCore.simdDeinterleaveReg true 0#2 4 2 c0 c1 c2 c3)),
    .val (.v128 (AsmCore.simdDeinterleaveReg true 0#2 4 1 c0 c1 c2 c3)),
    .val (.v128 (AsmCore.simdDeinterleaveReg true 0#2 4 0 c0 c1 c2 c3)),
    .val (.v128 c3), .ptr 0 (32784 + 64 * half + 48), .val (.int .w64 48#64),
    .val (.v128 c2), .ptr 0 (32784 + 64 * half + 32), .val (.int .w64 32#64),
    .val (.v128 c1), .ptr 0 (32784 + 64 * half + 16), .val (.int .w64 16#64),
    .val (.v128 c0)
  ] ++ sargs0.reverse
  (stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 205).drop 14) preEnv [sb0]).bind
    fun (e205, s205) =>
      let a206 := match (mlkemV5KyberEnc_l1.blocks[205]!).term with
        | .br _ args => args.map (symEnvGet e205)
        | _ => []
      (stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 206).take 9) a206.reverse s205).map
        fun (e206a, s206a) => (e205, s205, e206a, s206a)

set_option maxRecDepth 4096 in
private theorem e2Half_partA (base x20 : BitVec 64) (f : Nat → BitVec 128)
    (bs64 : List (BitVec 8)) (half : Fin 2) :
    let c0 := word128OfBytesLE bs64 0
    let c1 := word128OfBytesLE bs64 16
    let c2 := word128OfBytesLE bs64 32
    let c3 := word128OfBytesLE bs64 48
    let sb0 : SymBuf :=
      { base := base, len := 32976,
        chunk16 := some (chunkWithOv f (cbd2Ov (2049 + 4 * half.val) c0 c1 c2 c3)) }
    let sargs0 : List SymVal := [
      .val (.int .w64 (BitVec.ofNat 64 (256 * half.val))),
      .ptr 0 (32784 + 64 * half.val),
      .ptr 0 12880,
      .val (.int .w64 x20),
      .ptr 0 33056
    ]
    let pA := Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64
    ∃ (e205 : List SymVal) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 : SymVal),
      stepMlKemOpsFast (fun _ => none) byteAllocaMap (blkOps 205) sargs0.reverse [sb0] =
        some (e205, [sb0]) ∧
      stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 206).take 9)
        ((match (mlkemV5KyberEnc_l1.blocks[205]!).term with
          | .br _ args => args.map (symEnvGet e205)
          | _ => []).reverse) [sb0] =
        some (e2PartBEnv x20 half.val pA.1 pA.2.1 pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2
                d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13, [sb0]) := by
  intro c0 c1 c2 c3 sb0 sargs0 pA
  have hSplit205 : blkOps 205 = (blkOps 205).take 14 ++ (blkOps 205).drop 14 :=
    (List.take_append_drop 14 (blkOps 205)).symm
  have hLd0 := simdDeinterleave4_16b_bytes_eq 0 bs64
  have hLd1 := simdDeinterleave4_16b_bytes_eq 1 bs64
  have hLd2 := simdDeinterleave4_16b_bytes_eq 2 bs64
  have hLd3 := simdDeinterleave4_16b_bytes_eq 3 bs64
  let hVal := half.val
  let offIn := 32784 + 64 * half.val
  let offOut := 256 * half.val
  fin_cases half <;> (
    have hStepA : ∃ e205 e206a,
        e2HalfPartAStep base x20 f bs64 hVal = some (e205, [sb0], e206a, [sb0]) ∧
        extractE2Live e206a =
          (28,
           [.val (.v128 pA.2.2.2.2.2), .val (.v128 pA.2.2.1),
            .val (.v128 pA.2.1), .val (.v128 pA.1),
            .val (.v128 pA.2.2.2.2.1), .val (.v128 pA.2.2.2.1)],
           some (.val (.v128 15577128263718858478524816087515139#128)),
           [.ptr 0 33056, .val (.int .w64 x20), .ptr 0 12880,
            .ptr 0 2000, .ptr 0 2032, .ptr 0 (offIn + 64),
            .val (.int .w64 (BitVec.ofNat 64 offOut))]) := by
      refine ⟨_, _, rfl, ?_⟩
      dsimp only [extractE2Live, pA, Decaps768ReencNoiseCbdPure.hwCbd2PartA,
        Decaps768ReencNoiseCbdPure.hwGatherU32x4]
      rfl
    rcases hStepA with ⟨e205, e206a, hA, hLiveEq⟩
    dsimp only [e2HalfPartAStep] at hA
    rw [Option.bind_eq_some_iff] at hA
    rcases hA with ⟨⟨e205', s205'⟩, h205drop, h206map⟩
    rw [Option.map_eq_some_iff] at h206map
    rcases h206map with ⟨⟨e206a', s206a'⟩, h206take, hEq⟩
    cases hEq
    rcases list_eq_28_of_live e206a' _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLiveEq with
      ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, hL⟩
    refine ⟨e205', d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, ?_, ?_⟩
    · rw [hSplit205, MlKemV5BufSim.stepMlKemOpsFast_append]
      have hPre : stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 205).take 14) sargs0.reverse [sb0] =
          some ([
            .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c0 c1 c2 c3)),
            .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c0 c1 c2 c3)),
            .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c0 c1 c2 c3)),
            .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c0 c1 c2 c3)),
            .val (.v128 c3), .ptr 0 (offIn + 48), .val (.int .w64 48#64),
            .val (.v128 c2), .ptr 0 (offIn + 32), .val (.int .w64 32#64),
            .val (.v128 c1), .ptr 0 (offIn + 16), .val (.int .w64 16#64),
            .val (.v128 c0)
          ] ++ sargs0.reverse, [sb0]) := rfl
      rw [hPre, Option.bind_some, hLd0, hLd1, hLd2, hLd3]
      exact h205drop
    · dsimp only [e2PartBEnv]
      rw [h206take, hL]
      rfl)

private def strictSymValHead {β : Type} (sv : SymVal) (k : SymVal → β) : β :=
  match sv with
  | .val v => k (.val v)
  | .ptr i o => k (.ptr i o)
  | .ptrPage i o => k (.ptrPage i o)
  | .ptrPageOff i o => k (.ptrPageOff i o)

private def strictSymValList {β : Type} : List SymVal → (List SymVal → β) → β
  | [], k => k []
  | x :: xs, k => strictSymValHead x fun x' => strictSymValList xs fun xs' => k (x' :: xs')

private theorem strictSymValList_eq {β : Type} (xs : List SymVal) (k : List SymVal → β) :
    strictSymValList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> exact ih (fun xs' => k (_ :: xs'))

private def stepBlockBrForced (fn : V4Fn) (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf) : Option (BlockId × List SymVal × List SymBuf) :=
  match fn.blocks[b]? with
  | some blk => match blk.term with
      | .br nextBlk nextArgs =>
        strictSymValList sargs.reverse fun senv0 =>
          match stepMlKemOpsFast symMap allocaMap blk.ops senv0 sbufs with
          | none => none
          | some (e', b') =>
            strictSymValList (nextArgs.map (symEnvGet e')) fun a' =>
              some (nextBlk, a', b')
      | _ => none
  | none => none

private theorem stepBlockBrForced_eq (fn : V4Fn) (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf) :
    stepBlockBrForced fn symMap allocaMap b sargs sbufs =
      MlKemV5BufSim.stepBlockBrFast fn symMap allocaMap b sargs sbufs := by
  dsimp only [stepBlockBrForced, MlKemV5BufSim.stepBlockBrFast]
  cases fn.blocks[b]? with
  | none => rfl
  | some blk =>
    dsimp only
    cases blk.term with
    | br nextBlk nextArgs =>
      dsimp only
      rw [strictSymValList_eq]
      cases stepMlKemOpsFast symMap allocaMap blk.ops sargs.reverse sbufs with
      | none => rfl
      | some res =>
        rcases res with ⟨e', b'⟩
        dsimp only
        rw [strictSymValList_eq]
        rfl
    | _ => rfl

private def runBrChainForced (fn : V4Fn) (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    Nat → BlockId → List SymVal → List SymBuf → Option (BlockId × List SymVal × List SymBuf)
  | 0, b, sargs, sbufs => some (b, sargs, sbufs)
  | n + 1, b, sargs, sbufs =>
    match stepBlockBrForced fn symMap allocaMap b sargs sbufs with
    | none => none
    | some (b', a', s') => runBrChainForced fn symMap allocaMap n b' a' s'

private theorem runBrChainForced_eq (fn : V4Fn) (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    ∀ n b sargs sbufs,
      runBrChainForced fn symMap allocaMap n b sargs sbufs =
        MlKemV5BufSim.runBrChain fn symMap allocaMap n b sargs sbufs
  | 0, _, _, _ => rfl
  | n + 1, b, sargs, sbufs => by
    dsimp only [runBrChainForced, MlKemV5BufSim.runBrChain]
    rw [stepBlockBrForced_eq]
    cases MlKemV5BufSim.stepBlockBrFast fn symMap allocaMap b sargs sbufs with
    | none => rfl
    | some res =>
      rcases res with ⟨b', a', s'⟩
      exact runBrChainForced_eq fn symMap allocaMap n b' a' s'

private def cbd2Out16 (sb : SymBuf) (baseOff : Nat) : List (Option (BitVec 128)) :=
  (List.range 16).map fun m => lookupNat sb.cache16 (baseOff + 16 * m)

private def e2HalfPartBStep (base x20 : BitVec 64) (f : Nat → BitVec 128)
    (c0 c1 c2 c3 : BitVec 128) (half : Nat)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 : SymVal) :=
  let sb0 : SymBuf :=
    { base := base, len := 32976,
      chunk16 := some (chunkWithOv f (cbd2Ov (2049 + 4 * half) c0 c1 c2 c3)) }
  let e206a := e2PartBEnv x20 half lo0 hi0 ah0 lo1 hi1 ah1
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13
  (stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 206).drop 9) e206a [sb0]).bind
    fun (e206, s206) =>
      let a207 := match (mlkemV5KyberEnc_l1.blocks[206]!).term with
        | .br _ args => args.map (symEnvGet e206)
        | _ => []
      (runBrChainForced mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 3 207 a207 s206).bind
        fun (bEnd, aEnd, sEnd) =>
          match mlkemV5KyberEnc_l1.blocks[bEnd]? with
          | some blk =>
              strictSymValList aEnd.reverse fun senvEnd =>
                (stepMlKemOpsFast (fun _ => none) byteAllocaMap blk.ops senvEnd sEnd).map
                  fun (e210, s210) => (e206, s206, bEnd, aEnd, sEnd, e210, s210)
          | none => none

private def e2CacheKeysOk (half : Nat) (sb : SymBuf) : Bool :=
  sb.cache16.all fun (k, _) =>
    (1728 ≤ k && k < 2128) || (12880 + 256 * half ≤ k && k < 12880 + 256 * half + 256)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem e2Half_partB (base x20 : BitVec 64) (f : Nat → BitVec 128)
    (c0 c1 c2 c3 lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 : SymVal) (half : Fin 2) :
    let sb0 : SymBuf :=
      { base := base, len := 32976,
        chunk16 := some (chunkWithOv f (cbd2Ov (2049 + 4 * half.val) c0 c1 c2 c3)) }
    ∃ e206 s206 a210 s210in e210 sbEnd,
      e2HalfPartBStep base x20 f c0 c1 c2 c3 half.val lo0 hi0 ah0 lo1 hi1 ah1
        d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 =
        some (e206, s206, 210, a210, s210in, e210, [sbEnd]) ∧
      sbEnd.base = base ∧ sbEnd.dq = .full ∧ sbEnd.len = 32976 ∧
      sbEnd.chunk16 = sb0.chunk16 ∧
      e2CacheKeysOk half.val sbEnd = true ∧
      cbd2Out16 sbEnd (12880 + 256 * half.val) =
        ((List.finRange 16).map fun m =>
          some (Decaps768ReencNoiseCbdPure.hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m)) ∧
      symEnvGet e210 0 = .val (.bool (half.val == 0)) ∧
      (if half.val = 0 then
        ([51, 50, 48, 47, 46].map (symEnvGet e210)) =
          [.val (.int .w64 256#64), .ptr 0 32848, .ptr 0 12880, .val (.int .w64 x20), .ptr 0 33056]
      else
        ([47, 46].map (symEnvGet e210)) = [.val (.int .w64 x20), .ptr 0 33056]) := by
  intro sb0
  fin_cases half <;> (
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
    conv_rhs =>
      dsimp only [List.finRange, List.range, List.range.loop, List.map,
        Decaps768ReencNoiseCbdPure.hwCbd2PartB, Decaps768ReencNoiseCbdPure.hwCbd2Row,
        Decaps768ReencNoiseCbdPure.hwTranspose8x8]
    rfl)

private theorem lookupNat_none_of_all {α : Type} {xs : List (Nat × α)} {P : Nat → Bool}
    (hAll : xs.all (fun p => P p.1) = true) {k : Nat} (hNot : P k = false) :
    lookupNat xs k = none := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    dsimp only [lookupNat]
    have hNe : Nat.beq hd.1 k = false := by
      cases hEq : Nat.beq hd.1 k with
      | false => rfl
      | true =>
        have hK : hd.1 = k := Nat.eq_of_beq_eq_true hEq
        rw [hK] at hAll
        rw [hNot] at hAll
        cases hAll.1
    rw [hNe]
    exact ih hAll.2

private theorem symBuf_matches_init_chunk16 {base : BitVec 64} {bs : List (BitVec 8)}
    {f : Nat → BitVec 128} (hB : bs.length ≤ 2 ^ 64)
    (hC : ∀ k, 16 * k + 16 ≤ bs.length → (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k))) :
    SymBuf.Matches { base := base, len := bs.length, chunk16 := some f } (.init base .full bs) :=
  ⟨bs, rfl, rfl, hB, (fun _ h => by cases h), (fun _ _ h => by cases h), (fun _ _ h => by cases h),
   (fun _ k hCh _ hk => by cases hCh; exact hC k hk)⟩

private theorem cbd2Out16_lookup {sb : SymBuf} {baseOff : Nat} {f : Fin 16 → BitVec 128}
    (h : cbd2Out16 sb baseOff = (List.finRange 16).map fun m => some (f m)) (m : Fin 16) :
    lookupNat sb.cache16 (baseOff + 16 * m.val) = some (f m) := by
  have hm := congrArg (fun l => l[m.val]?) h
  fin_cases m <;> (
    dsimp only [cbd2Out16, List.finRange, List.range, List.range.loop, List.map] at hm
    exact Option.some.inj hm)

private theorem runBrChain_preserves_bases
    {fn : V4Fn} {sm : SymId → Option SymVal} {am : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} :
    ∀ {n : Nat} {b b' : BlockId} {sa sa' : List SymVal} {sb1 sb2 : List SymBuf},
      runBrChain fn sm am n b sa sb1 = some (b', sa', sb2) →
      (∀ (j : Nat) (x : SymBuf), sb1[j]? = some x → x.base = bases j) →
      ∀ (j : Nat) (x : SymBuf), sb2[j]? = some x → x.base = bases j
  | 0, _, _, _, _, _, _, hRun, hB => by cases hRun; exact hB
  | k + 1, b, b', sa, sa', sb1, sb2, hRun, hB => by
    simp only [runBrChain, Option.bind_eq_some_iff] at hRun
    rcases hRun with ⟨⟨b1, sa1, sbMid⟩, hStep, hRest⟩
    dsimp only [MlKemV5BufSim.stepBlockBrFast] at hStep
    cases hBlk : fn.blocks[b]? with
    | none => simp [hBlk] at hStep
    | some blk =>
      simp only [hBlk] at hStep
      cases hTerm : blk.term with
      | br nb na =>
        simp only [hTerm, Option.map_eq_some_iff] at hStep
        rcases hStep with ⟨⟨_, sMid⟩, hOps, hEq⟩
        cases hEq
        exact runBrChain_preserves_bases hRest (MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hOps hB)
      | _ => simp [hTerm] at hStep

private theorem e2Half_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls x20 : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {bs0 bs64 : List (BitVec 8)} (half : Fin 2)
    (hLen : bs0.length = 32976) (hCst : stackHasCbd2Csts bs0)
    (hBs64 : (bs0.drop (32784 + 64 * half.val)).take 64 = bs64) (hBs64Len : bs64.length = 64)
    (hNext : ∀ bs1 : List (BitVec 8),
      bs1.length = 32976 →
      (∀ m : Fin 16,
        (bs1.drop (12880 + 256 * half.val + 16 * m.val)).take 16 =
          Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 m))) →
      (∀ idx < 32976,
        ¬(1728 ≤ idx ∧ idx < 2128) →
        ¬(12880 + 256 * half.val ≤ idx ∧ idx < 12880 + 256 * half.val + 256) →
        bs1[idx]? = bs0[idx]?) →
      if half.val = 0 then
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 205
          [.int .w64 256#64, .int .w64 (ab 0 + 32848#64), .int .w64 (ab 0 + 12880#64),
           .int .w64 x20, .int .w64 (ab 0 + 33056#64)]
          rs [.init (ab 0) .full bs1] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 211
          [.int .w64 x20, .int .w64 (ab 0 + 33056#64)]
          rs [.init (ab 0) .full bs1] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 205
      [.int .w64 (BitVec.ofNat 64 (256 * half.val)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (32784 + 64 * half.val)),
       .int .w64 (ab 0 + 12880#64),
       .int .w64 x20, .int .w64 (ab 0 + 33056#64)]
      rs [.init (ab 0) .full bs0] arm64BufRawSem := by
  let f : Nat → BitVec 128 := fun k => word128OfBytesLE bs0 (16 * k)
  let c0 := word128OfBytesLE bs64 0
  let c1 := word128OfBytesLE bs64 16
  let c2 := word128OfBytesLE bs64 32
  let c3 := word128OfBytesLE bs64 48
  let sb0 : SymBuf :=
    { base := ab 0, len := 32976,
      chunk16 := some (chunkWithOv f (cbd2Ov (2049 + 4 * half.val) c0 c1 c2 c3)) }
  have hChEq : chunkWithOv f (cbd2Ov (2049 + 4 * half.val) c0 c1 c2 c3) = f := by
    have hIn : 16 * (2049 + 4 * half.val) = 32784 + 64 * half.val := by omega
    exact chunkWithOv_cbd2Ov_eq hLen hCst (by omega) (by rw [hIn]; exact hBs64) hBs64Len
  have hMatch0 : SymBufsMatch [sb0] [.init (ab 0) .full bs0] := by
    refine symBufsMatch_cons ?_ symBufsMatch_nil
    have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bs0) (f := f)
      (by omega) (fun k hk => by
        simpa [Val.encodeLE, f] using (leBytes128_word128_slice (bs := bs0) (off := 16 * k) hk).symm)
    simpa [sb0, hLen, hChEq] using hInit
  let pA := Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64
  rcases e2Half_partA (ab 0) x20 f bs64 half with
    ⟨e205, d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, h205, h206a⟩
  rcases e2Half_partB (ab 0) x20 f c0 c1 c2 c3 pA.1 pA.2.1 pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1
    pA.2.2.2.2.2 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 half with
    ⟨e206, s206, a210, s210in, e210, sbEnd, hPartB, hBaseEnd, hDqEnd, hLenEnd, hChEnd,
     hKeysOk, hOut16, hCond, hArgsEnd⟩
  dsimp only [e2HalfPartBStep] at hPartB
  rw [Option.bind_eq_some_iff] at hPartB
  rcases hPartB with ⟨⟨e206', s206'⟩, h206b, hRest⟩
  rw [Option.bind_eq_some_iff] at hRest
  rcases hRest with ⟨⟨bEnd', aEnd', sEnd'⟩, hChain, h210⟩
  rw [runBrChainForced_eq] at hChain
  cases hB : mlkemV5KyberEnc_l1.blocks[bEnd']? with
  | none => simp [hB] at h210
  | some blk =>
  simp only [hB, strictSymValList_eq, Option.map_eq_some_iff] at h210
  rcases h210 with ⟨⟨e210', s210'⟩, h210step, hEq⟩
  cases hEq
  have hB210 : blk = mlkemV5KyberEnc_l1.blocks[210]! :=
    Option.some.inj (hB.symm.trans (rfl : mlkemV5KyberEnc_l1.blocks[210]? = some (mlkemV5KyberEnc_l1.blocks[210]!)))
  subst hB210
  have h206full : stepMlKemOpsFast (fun _ => none) byteAllocaMap (blkOps 206)
      ((match (mlkemV5KyberEnc_l1.blocks[205]!).term with
        | .br _ args => args.map (symEnvGet e205)
        | _ => []).reverse) [sb0] = some (e206, s206) := by
    have hSp : blkOps 206 = (blkOps 206).take 9 ++ (blkOps 206).drop 9 :=
      (List.take_append_drop 9 (blkOps 206)).symm
    rw [hSp, MlKemV5BufSim.stepMlKemOpsFast_append, h206a, Option.bind_some]
    exact h206b
  have hBases0 : ∀ (i : Nat) (sb : SymBuf), ([sb0] : List SymBuf)[i]? = some sb → sb.base = (fun _ => ab 0) i := by
    intro i sb h; cases i with | zero => cases h; rfl | succ n => cases h
  have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (symAddr s) := by intro _ _ h; cases h
  have hAlloca : ∀ slot sv, byteAllocaMap slot = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; rfl | succ n => cases h
  have hBlk205 : mlkemV5KyberEnc_l1.blocks[205]? = some (mlkemV5KyberEnc_l1.blocks[205]!) := rfl
  have hBlk206 : mlkemV5KyberEnc_l1.blocks[206]? = some (mlkemV5KyberEnc_l1.blocks[206]!) := rfl
  have hBlk210 : mlkemV5KyberEnc_l1.blocks[210]? = some (mlkemV5KyberEnc_l1.blocks[210]!) := rfl
  have hTerm205 : (mlkemV5KyberEnc_l1.blocks[205]!).term =
      .br 206 [87, 67, 66, 65, 85, 84, 83, 2, 1, 6, 7, 3, 8, 5, 4, 19, 10, 9, 0] := rfl
  have hTerm206 : (mlkemV5KyberEnc_l1.blocks[206]!).term =
      .br 207 [83, 82, 81, 80, 79, 78, 77, 6, 15, 2, 8, 7, 60, 5, 16, 23, 10, 37, 58, 18, 1, 56, 11, 4, 68, 3, 25, 34, 0, 26, 12] := rfl
  have hTerm210 : (mlkemV5KyberEnc_l1.blocks[210]!).term =
      .condBr 0 205 [51, 50, 48, 47, 46] 211 [47, 46] := rfl
  have hArgs0Eval :
      ([.val (.int .w64 (BitVec.ofNat 64 (256 * half.val))),
        .ptr 0 (32784 + 64 * half.val), .ptr 0 12880,
        .val (.int .w64 x20), .ptr 0 33056] : List SymVal).map (SymVal.eval (fun _ => ab 0)) =
      [.int .w64 (BitVec.ofNat 64 (256 * half.val)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (32784 + 64 * half.val)),
       .int .w64 (ab 0 + 12880#64), .int .w64 x20, .int .w64 (ab 0 + 33056#64)] := by
    fin_cases half <;> rfl
  rw [← hArgs0Eval]
  refine bufReaches_br_of_stepMlKemOpsFast hBlk205 hTerm205 hBases0 hSym hAlloca h205 hMatch0 ?_
  intro m205 hMatch205
  have h206full' : stepMlKemOpsFast (fun _ => none) byteAllocaMap (mlkemV5KyberEnc_l1.blocks[206]!).ops
      (([87, 67, 66, 65, 85, 84, 83, 2, 1, 6, 7, 3, 8, 5, 4, 19, 10, 9, 0].map (symEnvGet e205)).reverse)
      [sb0] = some (e206, s206) := by
    rw [hTerm205] at h206full
    exact h206full
  refine bufReaches_br_of_stepMlKemOpsFast hBlk206 hTerm206 hBases0 hSym hAlloca h206full' hMatch205 ?_
  intro m206 hMatch206
  have hBases206 : ∀ (i : Nat) (sb : SymBuf), s206[i]? = some sb → sb.base = (fun _ => ab 0) i :=
    MlKemV5BufSim.stepMlKemOpsFast_preserves_bases h206full' hBases0
  have hChain' : runBrChain mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 3 207
      ([83, 82, 81, 80, 79, 78, 77, 6, 15, 2, 8, 7, 60, 5, 16, 23, 10, 37, 58, 18, 1, 56, 11, 4, 68, 3, 25, 34, 0, 26, 12].map (symEnvGet e206))
      s206 = some (210, a210, s210in) := by
    rw [hTerm206] at hChain
    exact hChain
  refine bufReaches_runBrChain 3 hBases206 hSym hAlloca hChain' hMatch206 ?_
  intro m210 hMatch210
  have hBases210 : ∀ (i : Nat) (sb : SymBuf), s210in[i]? = some sb → sb.base = (fun _ => ab 0) i :=
    runBrChain_preserves_bases hChain' hBases206
  have hCondEval : (symEnvGet e210' 0).eval (fun _ => ab 0) = .bool (half.val == 0) := by
    rw [hCond]; rfl
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk210 hTerm210 hBases210 hSym hAlloca h210step
    hCondEval hMatch210 ?_
  intro mEnd hMatchEnd
  rcases symBufsMatch_cons_elim hMatchEnd with ⟨cEnd, restEnd, rfl, hMEnd, hNilEnd⟩
  have hRestNil : restEnd = [] := symBufsMatch_nil_elim hNilEnd
  subst hRestNil
  rcases hMEnd with ⟨bs1, hCellEq, hBs1Len, hLenLe, hConst, hC16, hC8, hCh16⟩
  have hMEnd' : sbEnd.Matches (.init (ab 0) .full bs1) :=
    ⟨bs1, by rw [hBaseEnd, hDqEnd], hBs1Len, hLenLe, hConst, hC16, hC8, hCh16⟩
  rw [hCellEq, hBaseEnd, hDqEnd]
  have hBs1Len' : bs1.length = 32976 := by rw [hBs1Len, hLenEnd]
  have hOutVecs : ∀ m : Fin 16,
      (bs1.drop (12880 + 256 * half.val + 16 * m.val)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 m)) := by
    intro m
    have hLk := cbd2Out16_lookup hOut16 m
    have hSl := (hMEnd'.get_cache16 hLk).2.2
    simpa [Decaps768ReencNoiseCbdPure.hwCbd2OutVec, pA] using hSl
  have hPres : ∀ idx < 32976,
      ¬(1728 ≤ idx ∧ idx < 2128) →
      ¬(12880 + 256 * half.val ≤ idx ∧ idx < 12880 + 256 * half.val + 256) →
      bs1[idx]? = bs0[idx]? := by
    intro idx hIdx hNot1 hNot2
    have hChEnd' : sbEnd.chunk16 = some f := by rw [hChEnd]; simpa [sb0] using congrArg some hChEq
    have hMiss : lookupNat sbEnd.cache16 (16 * (idx / 16)) = none := by
      refine lookupNat_none_of_all
        (P := fun k => (1728 ≤ k && k < 2128) ||
          (12880 + 256 * half.val ≤ k && k < 12880 + 256 * half.val + 256)) hKeysOk ?_
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> omega
    exact symBuf_matches_chunk16_byte hMEnd' hChEnd' (by omega) (by rw [hLenEnd])
      (fun k _ => rfl) (by rw [hLenEnd]; exact hIdx) hMiss
  have hCall := hNext bs1 hBs1Len' hOutVecs hPres
  fin_cases half
  · simp only [beq_self_eq_true, ↓reduceIte] at hCall hArgsEnd ⊢
    rw [hArgsEnd]; exact hCall
  · simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hCall hArgsEnd ⊢
    rw [hArgsEnd]; exact hCall

set_option maxRecDepth 4096 in
private theorem kyberEncV5_b204_to_b211
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack prf8 : List (BitVec 8)}
    (hStackLen : stack.length = 32992) (hCst : stackHasCbd2Csts stack)
    (hPrf8Len : prf8.length = 128)
    (hPrf8 : (stack.drop 32784).take 128 = prf8)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      (stack'.drop 12880).take 512 = Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prf8) →
      (∀ idx < 32992,
        ¬(1728 ≤ idx ∧ idx < 2128) →
        ¬(12880 ≤ idx ∧ idx < 13392) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 211 [.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 204
        [.int .w64 0#64, .int .w64 (ab 0 + 32784#64), .int .w64 (ab 0 + 12880#64),
         .int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64), .v128 0#128] [] := by
  let tail16 := stack.drop 32976
  let bs0 := stack.take 32976
  have hBs0Len : bs0.length = 32976 := by simp [bs0, hStackLen]
  have hCst0 : stackHasCbd2Csts bs0 := by
    intro k v hK
    have hkLt : 16 * k + 16 ≤ 32976 := by
      have := cbd2CstChunk_bounds hK; omega
    have hSl : (bs0.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 := by
      simp only [bs0, List.drop_take, List.take_take]
      rw [show min 16 (32976 - 16 * k) = 16 by omega]
    rw [hSl]; exact hCst k v hK
  have hPrf8_0 : (bs0.drop 32784).take 128 = prf8 := by
    have hSl : (bs0.drop 32784).take 128 = (stack.drop 32784).take 128 := by
      simp only [bs0, List.drop_take, List.take_take]
      rw [show min 128 (32976 - 32784) = 128 by decide]
    rw [hSl]; exact hPrf8
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ bs3 : List (BitVec 8),
      out = .jump 211 [.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)] [] ∧
      m' = [.init (ab 0) .full bs3] ∧
      bs3.length = 32976 ∧
      (bs3.drop 12880).take 512 = Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prf8) ∧
      (∀ idx < 32976,
        ¬(1728 ≤ idx ∧ idx < 2128) →
        ¬(12880 ≤ idx ∧ idx < 13392) →
        bs3[idx]? = bs0[idx]?)
  have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase Stop 204
      [.int .w64 0#64, .int .w64 (ab 0 + 32784#64), .int .w64 (ab 0 + 12880#64),
       .int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64), .v128 0#128]
      [] [.init (ab 0) .full bs0] arm64BufRawSem := by
    -- Step b204 -> b205
    let f0 : Nat → BitVec 128 := fun k => word128OfBytesLE bs0 (16 * k)
    let sb0 : SymBuf := { base := ab 0, len := 32976, chunk16 := some f0 }
    have hMatch0 : SymBufsMatch [sb0] [.init (ab 0) .full bs0] := by
      refine symBufsMatch_cons ?_ symBufsMatch_nil
      have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bs0) (f := f0)
        (by omega) (fun k hk => by
          simpa [Val.encodeLE, f0] using (leBytes128_word128_slice (bs := bs0) (off := 16 * k) hk).symm)
      simpa [sb0, hBs0Len] using hInit
    let sargs204 : List SymVal := [
      .val (.int .w64 0#64), .ptr 0 32784, .ptr 0 12880,
      .val (.int .w64 (envCtx.symAddr 36)), .ptr 0 33056, .val (.v128 0#128)
    ]
    have h204 : ∃ e204 sb1,
        stepMlKemOpsFast (fun _ => none) byteAllocaMap (mlkemV5KyberEnc_l1.blocks[204]!).ops
          sargs204.reverse [sb0] = some (e204, [sb1]) ∧
        sb1.base = ab 0 ∧ sb1.dq = .full ∧ sb1.len = 32976 ∧ sb1.chunk16 = some f0 ∧
        sb1.cache16.all (fun p => 12880 ≤ p.1 && p.1 < 13184) = true ∧
        ([24, 23, 22, 21, 20].map (symEnvGet e204)) =
          [.val (.int .w64 0#64), .ptr 0 32784, .ptr 0 12880,
           .val (.int .w64 (envCtx.symAddr 36)), .ptr 0 33056] :=
      ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rcases h204 with ⟨e204, sb1, h204step, hB1, hD1, hL1, hCh1, hK1, hA1⟩
    have hBlk204 : mlkemV5KyberEnc_l1.blocks[204]? = some (mlkemV5KyberEnc_l1.blocks[204]!) := rfl
    have hTerm204 : (mlkemV5KyberEnc_l1.blocks[204]!).term = .br 205 [24, 23, 22, 21, 20] := rfl
    have hBases0 : ∀ (i : Nat) (sb : SymBuf), ([sb0] : List SymBuf)[i]? = some sb → sb.base = (fun _ => ab 0) i := by
      intro i sb h; cases i with | zero => cases h; rfl | succ n => cases h
    have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
        sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
    have hAlloca : ∀ slot sv, byteAllocaMap slot = some sv →
        sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => cases h; rfl | succ n => cases h
    have hArgs204 : sargs204.map (SymVal.eval (fun _ => ab 0)) =
        [.int .w64 0#64, .int .w64 (ab 0 + 32784#64), .int .w64 (ab 0 + 12880#64),
         .int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64), .v128 0#128] := rfl
    rw [← hArgs204]
    refine bufReaches_br_of_stepMlKemOpsFast hBlk204 hTerm204 hBases0 hSym hAlloca h204step hMatch0 ?_
    intro m1 hMatch1
    rcases symBufsMatch_cons_elim hMatch1 with ⟨c1, rest1, rfl, hM1, hNil1⟩
    have hRest1 : rest1 = [] := symBufsMatch_nil_elim hNil1
    subst hRest1
    rcases hM1 with ⟨bs1, hCell1, hBs1Len, hLenLe1, hConst1, hC16_1, hC8_1, hCh16_1⟩
    have hM1' : sb1.Matches (.init (ab 0) .full bs1) :=
      ⟨bs1, by rw [hB1, hD1], hBs1Len, hLenLe1, hConst1, hC16_1, hC8_1, hCh16_1⟩
    rw [hCell1, hB1, hD1, hA1]
    have hBs1Len' : bs1.length = 32976 := by rw [hBs1Len, hL1]
    have hPres1 : ∀ idx < 32976, ¬(12880 ≤ idx ∧ idx < 13184) → bs1[idx]? = bs0[idx]? := by
      intro idx hIdx hNot
      have hMiss : lookupNat sb1.cache16 (16 * (idx / 16)) = none := by
        refine lookupNat_none_of_all (P := fun k => 12880 ≤ k && k < 13184) hK1 ?_
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      exact symBuf_matches_chunk16_byte hM1' hCh1 (by omega) (by rw [hL1]) (fun k _ => rfl)
        (by rw [hL1]; exact hIdx) hMiss
    have hCst1 : stackHasCbd2Csts bs1 := by
      intro k v hK
      have hkLt : 16 * k + 16 ≤ 32976 ∧ 16 * k + 16 ≤ 12880 := by
        have := cbd2CstChunk_bounds hK; omega
      rw [list_slice_eq_of_getElem? (fun idx ha hb => hPres1 idx (by omega) (by omega))]
      exact hCst0 k v hK
    have hPrf8_1 : (bs1.drop 32784).take 128 = prf8 := by
      rw [list_slice_eq_of_getElem? (fun idx ha hb => hPres1 idx (by omega) (by omega))]
      exact hPrf8_0
    -- Half 0 (b205..b210 -> b205)
    have hHalf0In : (bs1.drop (32784 + 64 * 0)).take 64 = prf8.take 64 := by
      have hT : ((bs1.drop 32784).take 128).take 64 = (bs1.drop 32784).take 64 := by
        rw [List.take_take]; rfl
      rw [← hPrf8_1, hT]
    refine e2Half_bufReaches (half := 0) hBs1Len' hCst1 hHalf0In (by simp [hPrf8Len]) ?_
    intro bs2 hBs2Len hOut0 hPres2
    have hCst2 : stackHasCbd2Csts bs2 := by
      intro k v hK
      have hkBnd : 16 * k + 16 ≤ 32976 ∧ ¬(1728 ≤ 16 * k ∧ 16 * k < 2128) ∧ 16 * k + 16 ≤ 12880 := by
        have := cbd2CstChunk_bounds hK; omega
      rw [list_slice_eq_of_getElem? (fun idx ha hb => hPres2 idx (by omega) (by omega) (by omega))]
      exact hCst1 k v hK
    have hPrf8_2 : (bs2.drop 32784).take 128 = prf8 := by
      rw [list_slice_eq_of_getElem? (fun idx ha hb => hPres2 idx (by omega) (by omega) (by omega))]
      exact hPrf8_1
    have hHalf1In : (bs2.drop (32784 + 64 * 1)).take 64 = prf8.drop 64 := by
      have hD : ((bs2.drop 32784).take 128).drop 64 = (bs2.drop 32848).take 64 := by
        rw [List.drop_take, List.drop_drop]
      rw [← hPrf8_2, hD]
    -- Half 1 (b205..b210 -> b211)
    refine e2Half_bufReaches (half := 1) hBs2Len hCst2 hHalf1In (by simp [hPrf8Len]) ?_
    intro bs3 hBs3Len hOut1 hPres3
    refine BufReaches.done _ _ _ _ ?_
    refine ⟨bs3, rfl, rfl, hBs3Len, ?_, ?_⟩
    · apply poly16ToBytes_eq_of_slices (by omega)
      intro k
      rw [← Decaps768ReencNoiseCbdPure.hwCbd2Full_eq_polyVec128 prf8 k]
      split_ifs with hk
      · have hKeep : (bs3.drop (12880 + 16 * k.val)).take 16 = (bs2.drop (12880 + 16 * k.val)).take 16 :=
          list_slice_eq_of_getElem? (fun idx ha hb => hPres3 idx (by omega) (by omega) (by omega))
        rw [hKeep]
        simpa using hOut0 ⟨k.val, hk⟩
      · have hEqOff : 12880 + 16 * k.val = 12880 + 256 * 1 + 16 * (k.val - 16) := by omega
        rw [hEqOff]
        exact hOut1 ⟨k.val - 16, by omega⟩
    · intro idx hIdx hNot1 hNot2
      rw [hPres3 idx hIdx hNot1 (by omega), hPres2 idx hIdx hNot1 (by omega), hPres1 idx hIdx (by omega)]
  have hReachKept := bufReaches_keptAllocaPlan (sz := 32992) hReach
  have hSplitPre : ptsTo (ab 0) .full stack =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs0] ∗
       ptsTo (ab 0 + 32976#64) .full tail16) := by
    have hEqStack : stack = bs0 ++ tail16 := (List.take_append_drop 32976 stack).symm
    have hTailLen : tail16.length = 16 := by simp [tail16, hStackLen]
    have hApp : ptsTo (ab 0) .full (bs0 ++ tail16) =
        (ptsTo (ab 0) .full bs0 ∗ ptsTo (ab 0 + BitVec.ofNat 64 bs0.length) .full tail16) :=
      ptsTo_append (by rw [hBs0Len, hTailLen]; decide)
    conv_lhs => rw [hEqStack]
    rw [hApp, hBs0Len]
    simp only [interpBufMem, interpBufCell]
    change _ = (ptsTo (ab 0) .full bs0 ∗ AtomSep.emp) ∗ _
    rw [AtomSep.sepConj_emp]
  rw [hSplitPre, AtomSep.sepConj_assoc]
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReachKept ?_ ?_
  · intro nb nvs nrs m' hStop
    rcases hStop with ⟨bs3, hOutEq, rfl, hBs3Len, hPoly, hPres⟩
    cases hOutEq
    let stack' := bs3 ++ tail16
    have hStack'Len : stack'.length = 32992 := by simp [stack', tail16, hBs3Len, hStackLen]
    have hJoin : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs3] ∗
        (ptsTo (ab 0 + 32976#64) .full tail16 ∗ F)) = (ptsTo (ab 0) .full stack' ∗ F) := by
      have hTailLen : tail16.length = 16 := by simp [tail16, hStackLen]
      have hApp : ptsTo (ab 0) .full (bs3 ++ tail16) =
          (ptsTo (ab 0) .full bs3 ∗ ptsTo (ab 0 + BitVec.ofNat 64 bs3.length) .full tail16) :=
        ptsTo_append (by rw [hBs3Len, hTailLen]; decide)
      rw [hBs3Len] at hApp
      simp only [interpBufMem, interpBufCell]
      change (ptsTo (ab 0) .full bs3 ∗ AtomSep.emp) ∗ (ptsTo (ab 0 + 32976#64) .full tail16 ∗ F) = _
      rw [AtomSep.sepConj_emp, ← AtomSep.sepConj_assoc]
      exact congrArg (· ∗ F) hApp.symm
    rw [hJoin]
    refine hCont stack' hStack'Len ?_ ?_
    · have hSl : (stack'.drop 12880).take 512 = (bs3.drop 12880).take 512 := by
        dsimp only [stack']
        rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hBs3Len])]
      rw [hSl]; exact hPoly
    · intro idx hIdx hNot1 hNot2
      by_cases hLt : idx < 32976
      · rw [show stack'[idx]? = bs3[idx]? by simp [stack', List.getElem?_append_left, hBs3Len, hLt]]
        rw [hPres idx hLt hNot1 hNot2]
        simp [bs0, List.getElem?_take_of_lt hLt]
      · rw [show stack'[idx]? = tail16[idx - 32976]? by
          simp [stack', List.getElem?_append_right, hBs3Len, show 32976 ≤ idx by omega]]
        simp [tail16, List.getElem?_drop, show 32976 + (idx - 32976) = idx by omega]
  · intro vals nrs m' hStop
    rcases hStop with ⟨_, hOutEq, _⟩
    cases hOutEq

/-! ## 4. Part B1 Pure Loop: `e1[0..3]` CBD2 (`b194..b202` -> `b203`) -/

private def e1PartBEnv (iVal prfPtrVal i1Val off256Val e1BaseVal x20Val nextInPtrVal : SymVal)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 : SymVal) : List SymVal :=
  [ .val (.v128 ah1), .val (.v128 ah0), .val (.v128 hi0), .val (.v128 lo0),
    .val (.v128 hi1), .val (.v128 lo1),
    d0, d1, d2,
    .ptr 0 2000, .ptr 0 2032, nextInPtrVal,
    d3, d4, d5,
    .val (.v128 15577128263718858478524816087515139#128),
    d6, d7, d8, d9, d10, d11, d12, d13,
    .ptr 0 33056, .ptr 0 12880, x20Val, e1BaseVal, off256Val, i1Val, prfPtrVal, iVal ]

private def extractE1Live (l : List SymVal) :
    Nat × List SymVal × Option SymVal × Option SymVal × Option SymVal × Option SymVal × List SymVal :=
  (l.length, l.take 6, l[9]?, l[10]?, l[11]?, l[15]?, l.drop 24)

private theorem list_eq_32_of_live (l : List SymVal)
    (a0 a1 a2 a3 a4 a5 a9 a10 a11 a15 a24 a25 a26 a27 a28 a29 a30 a31 : SymVal)
    (h : extractE1Live l =
      (32, [a0, a1, a2, a3, a4, a5], some a9, some a10, some a11, some a15,
       [a24, a25, a26, a27, a28, a29, a30, a31])) :
    ∃ d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13,
      l = [a0, a1, a2, a3, a4, a5, d0, d1, d2, a9, a10, a11, d3, d4, d5, a15,
           d6, d7, d8, d9, d10, d11, d12, d13, a24, a25, a26, a27, a28, a29, a30, a31] := by
  dsimp only [extractE1Live] at h
  rcases Prod.mk.inj h with ⟨hLen, h1⟩
  rcases Prod.mk.inj h1 with ⟨hHead, h2⟩
  rcases Prod.mk.inj h2 with ⟨h9, h3⟩
  rcases Prod.mk.inj h3 with ⟨h10, h4⟩
  rcases Prod.mk.inj h4 with ⟨h11, h5⟩
  rcases Prod.mk.inj h5 with ⟨h15, hTail⟩
  have h9' : l[9]'(by rw [hLen]; decide) = a9 :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by rw [hLen]; decide), h9])
  have h10' : l[10]'(by rw [hLen]; decide) = a10 :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by rw [hLen]; decide), h10])
  have h11' : l[11]'(by rw [hLen]; decide) = a11 :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by rw [hLen]; decide), h11])
  have h15' : l[15]'(by rw [hLen]; decide) = a15 :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (by rw [hLen]; decide), h15])
  refine ⟨l[6]'(by rw [hLen]; decide), l[7]'(by rw [hLen]; decide), l[8]'(by rw [hLen]; decide),
    l[12]'(by rw [hLen]; decide), l[13]'(by rw [hLen]; decide), l[14]'(by rw [hLen]; decide),
    l[16]'(by rw [hLen]; decide), l[17]'(by rw [hLen]; decide), l[18]'(by rw [hLen]; decide),
    l[19]'(by rw [hLen]; decide), l[20]'(by rw [hLen]; decide), l[21]'(by rw [hLen]; decide),
    l[22]'(by rw [hLen]; decide), l[23]'(by rw [hLen]; decide), ?_⟩
  have hSplit : l = l.take 6 ++ ((l.drop 6).take 18) ++ l.drop 24 := by
    rw [show l.drop 24 = (l.drop 6).drop 18 by rw [List.drop_drop], List.append_assoc,
        List.take_append_drop, List.take_append_drop]
  have hMid : (l.drop 6).take 18 =
      [l[6]'(by rw [hLen]; decide), l[7]'(by rw [hLen]; decide), l[8]'(by rw [hLen]; decide),
       l[9]'(by rw [hLen]; decide), l[10]'(by rw [hLen]; decide), l[11]'(by rw [hLen]; decide),
       l[12]'(by rw [hLen]; decide), l[13]'(by rw [hLen]; decide), l[14]'(by rw [hLen]; decide),
       l[15]'(by rw [hLen]; decide), l[16]'(by rw [hLen]; decide), l[17]'(by rw [hLen]; decide),
       l[18]'(by rw [hLen]; decide), l[19]'(by rw [hLen]; decide), l[20]'(by rw [hLen]; decide),
       l[21]'(by rw [hLen]; decide), l[22]'(by rw [hLen]; decide), l[23]'(by rw [hLen]; decide)] := by
    rw [list_drop_take_succ l 6 17 (by rw [hLen]; decide), list_drop_take_succ l 7 16 (by rw [hLen]; decide),
        list_drop_take_succ l 8 15 (by rw [hLen]; decide), list_drop_take_succ l 9 14 (by rw [hLen]; decide),
        list_drop_take_succ l 10 13 (by rw [hLen]; decide), list_drop_take_succ l 11 12 (by rw [hLen]; decide),
        list_drop_take_succ l 12 11 (by rw [hLen]; decide), list_drop_take_succ l 13 10 (by rw [hLen]; decide),
        list_drop_take_succ l 14 9 (by rw [hLen]; decide), list_drop_take_succ l 15 8 (by rw [hLen]; decide),
        list_drop_take_succ l 16 7 (by rw [hLen]; decide), list_drop_take_succ l 17 6 (by rw [hLen]; decide),
        list_drop_take_succ l 18 5 (by rw [hLen]; decide), list_drop_take_succ l 19 4 (by rw [hLen]; decide),
        list_drop_take_succ l 20 3 (by rw [hLen]; decide), list_drop_take_succ l 21 2 (by rw [hLen]; decide),
        list_drop_take_succ l 22 1 (by rw [hLen]; decide), list_drop_take_succ l 23 0 (by rw [hLen]; decide),
        List.take_zero]
  conv_lhs => rw [hSplit, hHead, hTail, hMid, h9', h10', h11', h15']
  rfl

private def e1HalfPartAStep (base : BitVec 64) (f : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (iVal prfPtrVal i1Val off256Val e1BaseVal x20Val inPtrVal nextInPtrVal
     inP16 inP32 inP48 : SymVal) :=
  let c0 := word128OfBytesLE bs64 0
  let c1 := word128OfBytesLE bs64 16
  let c2 := word128OfBytesLE bs64 32
  let c3 := word128OfBytesLE bs64 48
  let sb0 : SymBuf :=
    { base := base, len := 32976, chunk16 := some (chunkWithOv f cbd2CstChunk) }
  let sargs0 : List SymVal :=
    [iVal, prfPtrVal, i1Val, off256Val, e1BaseVal, x20Val, .ptr 0 12880, .ptr 0 33056, inPtrVal]
  let preEnv : List SymVal := [
    nextInPtrVal, .val (.int .w64 64#64),
    .val (.v128 (AsmCore.simdDeinterleaveReg true 0#2 4 3 c0 c1 c2 c3)),
    .val (.v128 (AsmCore.simdDeinterleaveReg true 0#2 4 2 c0 c1 c2 c3)),
    .val (.v128 (AsmCore.simdDeinterleaveReg true 0#2 4 1 c0 c1 c2 c3)),
    .val (.v128 (AsmCore.simdDeinterleaveReg true 0#2 4 0 c0 c1 c2 c3)),
    .val (.v128 c3), inP48, .val (.int .w64 48#64),
    .val (.v128 c2), inP32, .val (.int .w64 32#64),
    .val (.v128 c1), inP16, .val (.int .w64 16#64),
    .val (.v128 c0)
  ] ++ sargs0.reverse
  (stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 196).drop 16) preEnv [sb0]).bind
    fun (e196, s196) =>
      let a197 := match (mlkemV5KyberEnc_l1.blocks[196]!).term with
        | .br _ args => args.map (symEnvGet e196)
        | _ => []
      (stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 197).take 9) a197.reverse s196).map
        fun (e197a, s197a) => (e196, s196, e197a, s197a)

set_option maxRecDepth 4096 in
private theorem e1Half_partA_core (base : BitVec 64) (f : Nat → BitVec 128)
    (bs64 : List (BitVec 8))
    (iVal prfPtrVal i1Val off256Val e1BaseVal x20Val inPtrVal nextInPtrVal
     inP16 inP32 inP48 : SymVal) :
    let sb0 : SymBuf :=
      { base := base, len := 32976, chunk16 := some (chunkWithOv f cbd2CstChunk) }
    let pA := Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64
    ∃ e196 e197a,
      e1HalfPartAStep base f bs64 iVal prfPtrVal i1Val off256Val e1BaseVal x20Val
        inPtrVal nextInPtrVal inP16 inP32 inP48 = some (e196, [sb0], e197a, [sb0]) ∧
      extractE1Live e197a =
        (32,
         [.val (.v128 pA.2.2.2.2.2), .val (.v128 pA.2.2.1),
          .val (.v128 pA.2.1), .val (.v128 pA.1),
          .val (.v128 pA.2.2.2.2.1), .val (.v128 pA.2.2.2.1)],
         some (.ptr 0 2000), some (.ptr 0 2032), some nextInPtrVal,
         some (.val (.v128 15577128263718858478524816087515139#128)),
         [.ptr 0 33056, .ptr 0 12880, x20Val, e1BaseVal, off256Val, i1Val, prfPtrVal, iVal]) := by
  intro sb0 pA
  refine ⟨_, _, rfl, ?_⟩
  dsimp only [extractE1Live, pA, Decaps768ReencNoiseCbdPure.hwCbd2PartA,
    Decaps768ReencNoiseCbdPure.hwGatherU32x4]
  rfl

private def e1HalfPartBStep (base : BitVec 64) (f : Nat → BitVec 128) (half : Nat)
    (iVal prfPtrVal i1Val e1BaseVal x20Val nextInPtrVal : SymVal)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 : SymVal) :=
  let sb0 : SymBuf :=
    { base := base, len := 32976, chunk16 := some (chunkWithOv f cbd2CstChunk) }
  let e197a := e1PartBEnv iVal prfPtrVal i1Val (.val (.int .w64 (BitVec.ofNat 64 (256 * half))))
    e1BaseVal x20Val nextInPtrVal lo0 hi0 ah0 lo1 hi1 ah1
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13
  (stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 197).drop 9) e197a [sb0]).bind
    fun (e197, s197) =>
      let a198 := match (mlkemV5KyberEnc_l1.blocks[197]!).term with
        | .br _ args => args.map (symEnvGet e197)
        | _ => []
      (runBrChainForced mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 3 198 a198 s197).bind
        fun (bEnd, aEnd, sEnd) =>
          match mlkemV5KyberEnc_l1.blocks[bEnd]? with
          | some blk =>
              strictSymValList aEnd.reverse fun senvEnd =>
                (stepMlKemOpsFast (fun _ => none) byteAllocaMap blk.ops senvEnd sEnd).map
                  fun (e201, s201) => (e197, s197, bEnd, aEnd, sEnd, e201, s201)
          | none => none

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem e1Half_partB (base : BitVec 64) (f : Nat → BitVec 128)
    (iV i1V x20V : Val) (prfOff e1BaseOff nextInOff : Nat)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 : SymVal) (half : Fin 2) :
    let sb0 : SymBuf :=
      { base := base, len := 32976, chunk16 := some (chunkWithOv f cbd2CstChunk) }
    ∃ e197 s197 a201 s201in e201 sbEnd,
      e1HalfPartBStep base f half.val (.val iV) (.ptr 0 prfOff) (.val i1V) (.ptr 0 e1BaseOff) (.val x20V) (.ptr 0 nextInOff)
        lo0 hi0 ah0 lo1 hi1 ah1 d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 =
        some (e197, s197, 201, a201, s201in, e201, [sbEnd]) ∧
      sbEnd.base = base ∧ sbEnd.dq = .full ∧ sbEnd.len = 32976 ∧
      sbEnd.chunk16 = sb0.chunk16 ∧
      e2CacheKeysOk half.val sbEnd = true ∧
      cbd2Out16 sbEnd (12880 + 256 * half.val) =
        ((List.finRange 16).map fun m =>
          some (Decaps768ReencNoiseCbdPure.hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m)) ∧
      symEnvGet e201 0 = .val (.bool (half.val == 0)) ∧
      (if half.val = 0 then
        ([55, 54, 53, 52, 51, 50, 49, 48, 30].map (symEnvGet e201)) =
          [.val iV, .ptr 0 prfOff, .val i1V, .val (.int .w64 256#64), .ptr 0 e1BaseOff, .val x20V,
           .ptr 0 12880, .ptr 0 33056, .ptr 0 nextInOff]
      else
        ([55, 54, 53, 51, 50, 49, 48].map (symEnvGet e201)) =
          [.val iV, .ptr 0 prfOff, .val i1V, .ptr 0 e1BaseOff, .val x20V, .ptr 0 12880, .ptr 0 33056]) := by
  intro sb0
  fin_cases half <;> (
    refine ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
    conv_rhs =>
      dsimp only [List.finRange, List.range, List.range.loop, List.map,
        Decaps768ReencNoiseCbdPure.hwCbd2PartB, Decaps768ReencNoiseCbdPure.hwCbd2Row,
        Decaps768ReencNoiseCbdPure.hwTranspose8x8]
    rfl)

private theorem chunkWithOv_cbd2Cst_eq {bs : List (BitVec 8)}
    (hLen : bs.length = 32976) (hCst : stackHasCbd2Csts bs) :
    chunkWithOv (fun k => word128OfBytesLE bs (16 * k)) cbd2CstChunk =
      (fun k => word128OfBytesLE bs (16 * k)) := by
  funext k
  unfold chunkWithOv
  cases hC : cbd2CstChunk k with
  | none => rfl
  | some v =>
    have hSlice := hCst k v hC
    have hW := congrArg (fun l => word128OfBytesLE l 0) hSlice
    have hk : 16 * k + 16 ≤ bs.length := by
      have := cbd2CstChunk_bounds hC; omega
    have hDrop : (bs.drop (16 * k)).take 16 = leBytes128 (word128OfBytesLE bs (16 * k)) :=
      (leBytes128_word128_slice (by omega)).symm
    rw [hDrop, AtomSep.Pure.word128OfBytesLE_leBytes128, AtomSep.Pure.word128OfBytesLE_leBytes128] at hW
    exact hW.symm

set_option maxRecDepth 4096 in
private theorem e1Half_pre16 (base : BitVec 64) (f : Nat → BitVec 128)
    (iVal prfPtrVal i1Val off256Val e1BaseVal x20Val : SymVal)
    (idx : Fin 4) (half : Fin 2) :
    let inOff := 28896 + 128 * idx.val + 64 * half.val
    let inCh := 1806 + 8 * idx.val + 4 * half.val
    let sb0 : SymBuf := { base := base, len := 32976, chunk16 := some (chunkWithOv f cbd2CstChunk) }
    let sargs0 : List SymVal :=
      [iVal, prfPtrVal, i1Val, off256Val, e1BaseVal, x20Val, .ptr 0 12880, .ptr 0 33056, .ptr 0 inOff]
    let c0 := f inCh
    let c1 := f (inCh + 1)
    let c2 := f (inCh + 2)
    let c3 := f (inCh + 3)
    stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 196).take 16) sargs0.reverse [sb0] =
      some ([
        .ptr 0 (inOff + 64), .val (.int .w64 64#64),
        .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c0 c1 c2 c3)),
        .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c0 c1 c2 c3)),
        .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c0 c1 c2 c3)),
        .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c0 c1 c2 c3)),
        .val (.v128 c3), .ptr 0 (inOff + 48), .val (.int .w64 48#64),
        .val (.v128 c2), .ptr 0 (inOff + 32), .val (.int .w64 32#64),
        .val (.v128 c1), .ptr 0 (inOff + 16), .val (.int .w64 16#64),
        .val (.v128 c0)
      ] ++ sargs0.reverse, [sb0]) := by
  fin_cases idx <;> fin_cases half <;> rfl

private theorem e1Half_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls x20 : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {bs0 bs64 : List (BitVec 8)} (idx : Fin 4) (half : Fin 2)
    (hLen : bs0.length = 32976) (hCst : stackHasCbd2Csts bs0)
    (hBs64 : (bs0.drop (28896 + 128 * idx.val + 64 * half.val)).take 64 = bs64)
    (hBs64Len : bs64.length = 64)
    (hNext : ∀ bs1 : List (BitVec 8),
      bs1.length = 32976 →
      (∀ m : Fin 16,
        (bs1.drop (12880 + 256 * half.val + 16 * m.val)).take 16 =
          Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 m))) →
      (∀ j < 32976,
        ¬(1728 ≤ j ∧ j < 2128) →
        ¬(12880 + 256 * half.val ≤ j ∧ j < 12880 + 256 * half.val + 256) →
        bs1[j]? = bs0[j]?) →
      if half.val = 0 then
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 196
          [.int .w64 (BitVec.ofNat 64 idx.val), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
           .int .w64 (BitVec.ofNat 64 (idx.val + 1)), .int .w64 256#64,
           .int .w64 (ab 0 + 26816#64), .int .w64 x20, .int .w64 (ab 0 + 12880#64),
           .int .w64 (ab 0 + 33056#64), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val + 64))]
          rs [.init (ab 0) .full bs1] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 202
          [.int .w64 (BitVec.ofNat 64 idx.val), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
           .int .w64 (BitVec.ofNat 64 (idx.val + 1)), .int .w64 (ab 0 + 26816#64),
           .int .w64 x20, .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64)]
          rs [.init (ab 0) .full bs1] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 196
      [.int .w64 (BitVec.ofNat 64 idx.val), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
       .int .w64 (BitVec.ofNat 64 (idx.val + 1)), .int .w64 (BitVec.ofNat 64 (256 * half.val)),
       .int .w64 (ab 0 + 26816#64), .int .w64 x20, .int .w64 (ab 0 + 12880#64),
       .int .w64 (ab 0 + 33056#64), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val + 64 * half.val))]
      rs [.init (ab 0) .full bs0] arm64BufRawSem := by
  let f : Nat → BitVec 128 := fun k => word128OfBytesLE bs0 (16 * k)
  let inOff := 28896 + 128 * idx.val + 64 * half.val
  let inCh := 1806 + 8 * idx.val + 4 * half.val
  let sb0 : SymBuf := { base := ab 0, len := 32976, chunk16 := some (chunkWithOv f cbd2CstChunk) }
  have hChEq : chunkWithOv f cbd2CstChunk = f := chunkWithOv_cbd2Cst_eq hLen hCst
  have hMatch0 : SymBufsMatch [sb0] [.init (ab 0) .full bs0] := by
    refine symBufsMatch_cons ?_ symBufsMatch_nil
    have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bs0) (f := f)
      (by omega) (fun k hk => by
        simpa [Val.encodeLE, f] using (leBytes128_word128_slice (bs := bs0) (off := 16 * k) hk).symm)
    simpa [sb0, hLen, hChEq] using hInit
  have hChunkEq : ∀ j < 4, f (inCh + j) = word128OfBytesLE bs64 (16 * j) := by
    intro j hj
    have hSl : (bs0.drop (16 * (inCh + j))).take 16 = (bs64.drop (16 * j)).take 16 := by
      rw [← hBs64, List.drop_take, List.drop_drop, List.take_take]
      have hMin : min 16 (64 - 16 * j) = 16 := by omega
      rw [hMin]; congr 2; omega
    have hL1 : (bs0.drop (16 * (inCh + j))).take 16 = leBytes128 (f (inCh + j)) :=
      (leBytes128_word128_slice (by omega)).symm
    have hL2 : (bs64.drop (16 * j)).take 16 = leBytes128 (word128OfBytesLE bs64 (16 * j)) :=
      (leBytes128_word128_slice (by omega)).symm
    rw [hL1, hL2] at hSl
    have hW := congrArg (fun l => word128OfBytesLE l 0) hSl
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hW
  let iVal : SymVal := .val (.int .w64 (BitVec.ofNat 64 idx.val))
  let prfPtrVal : SymVal := .ptr 0 (28896 + 128 * idx.val)
  let i1Val : SymVal := .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1)))
  let off256Val : SymVal := .val (.int .w64 (BitVec.ofNat 64 (256 * half.val)))
  let e1BaseVal : SymVal := .ptr 0 26816
  let x20Val : SymVal := .val (.int .w64 x20)
  let inPtrVal : SymVal := .ptr 0 inOff
  let nextInPtrVal : SymVal := .ptr 0 (inOff + 64)
  let sargs0 : List SymVal :=
    [iVal, prfPtrVal, i1Val, off256Val, e1BaseVal, x20Val, .ptr 0 12880, .ptr 0 33056, inPtrVal]
  let pA := Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64
  rcases e1Half_partA_core (ab 0) f bs64 iVal prfPtrVal i1Val off256Val e1BaseVal x20Val
    inPtrVal nextInPtrVal (.ptr 0 (inOff + 16)) (.ptr 0 (inOff + 32)) (.ptr 0 (inOff + 48)) with
    ⟨e196, e197a, hA, hLiveEq⟩
  dsimp only [e1HalfPartAStep] at hA
  rw [Option.bind_eq_some_iff] at hA
  rcases hA with ⟨⟨e196', s196'⟩, h196drop, h197map⟩
  rw [Option.map_eq_some_iff] at h197map
  rcases h197map with ⟨⟨e197a', s197a'⟩, h197take, hEqA⟩
  cases hEqA
  rcases list_eq_32_of_live e197a' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLiveEq with
    ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, hL⟩
  have h196full : stepMlKemOpsFast (fun _ => none) byteAllocaMap (blkOps 196) sargs0.reverse [sb0] =
      some (e196', [sb0]) := by
    have hSp : blkOps 196 = (blkOps 196).take 16 ++ (blkOps 196).drop 16 :=
      (List.take_append_drop 16 (blkOps 196)).symm
    rw [hSp, MlKemV5BufSim.stepMlKemOpsFast_append]
    have hPre := e1Half_pre16 (ab 0) f iVal prfPtrVal i1Val off256Val e1BaseVal x20Val idx half
    have hC0 : f inCh = word128OfBytesLE bs64 0 := by simpa using hChunkEq 0 (by omega)
    rw [hPre, Option.bind_some, hC0, hChunkEq 1 (by omega),
        hChunkEq 2 (by omega), hChunkEq 3 (by omega),
        simdDeinterleave4_16b_bytes_eq 0 bs64, simdDeinterleave4_16b_bytes_eq 1 bs64,
        simdDeinterleave4_16b_bytes_eq 2 bs64, simdDeinterleave4_16b_bytes_eq 3 bs64]
    exact h196drop
  rcases e1Half_partB (ab 0) f (.int .w64 (BitVec.ofNat 64 idx.val))
    (.int .w64 (BitVec.ofNat 64 (idx.val + 1))) (.int .w64 x20)
    (28896 + 128 * idx.val) 26816 (inOff + 64)
    pA.1 pA.2.1 pA.2.2.1 pA.2.2.2.1 pA.2.2.2.2.1 pA.2.2.2.2.2
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 half with
    ⟨e197, s197, a201, s201in, e201, sbEnd, hPartB, hBaseEnd, hDqEnd, hLenEnd, hChEnd,
     hKeysOk, hOut16, hCond, hArgsEnd⟩
  dsimp only [e1HalfPartBStep] at hPartB
  rw [Option.bind_eq_some_iff] at hPartB
  rcases hPartB with ⟨⟨e197', s197'⟩, h197drop, hRest⟩
  rw [Option.bind_eq_some_iff] at hRest
  rcases hRest with ⟨⟨bEnd', aEnd', sEnd'⟩, hChain, h201⟩
  rw [runBrChainForced_eq] at hChain
  cases hB : mlkemV5KyberEnc_l1.blocks[bEnd']? with
  | none => simp [hB] at h201
  | some blk =>
  simp only [hB, strictSymValList_eq, Option.map_eq_some_iff] at h201
  rcases h201 with ⟨⟨e201', s201'⟩, h201step, hEqB⟩
  cases hEqB
  have hB201 : blk = mlkemV5KyberEnc_l1.blocks[201]! :=
    Option.some.inj (hB.symm.trans (rfl : mlkemV5KyberEnc_l1.blocks[201]? = some (mlkemV5KyberEnc_l1.blocks[201]!)))
  subst hB201
  have h197full : stepMlKemOpsFast (fun _ => none) byteAllocaMap (blkOps 197)
      ((match (mlkemV5KyberEnc_l1.blocks[196]!).term with
        | .br _ args => args.map (symEnvGet e196')
        | _ => []).reverse) [sb0] = some (e197, s197) := by
    have hSp : blkOps 197 = (blkOps 197).take 9 ++ (blkOps 197).drop 9 :=
      (List.take_append_drop 9 (blkOps 197)).symm
    rw [hSp, MlKemV5BufSim.stepMlKemOpsFast_append, h197take, Option.bind_some, hL]
    exact h197drop
  have hBases0 : ∀ (i : Nat) (sb : SymBuf), ([sb0] : List SymBuf)[i]? = some sb → sb.base = (fun _ => ab 0) i := by
    intro i sb h; cases i with | zero => cases h; rfl | succ n => cases h
  have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (symAddr s) := by intro _ _ h; cases h
  have hAlloca : ∀ slot sv, byteAllocaMap slot = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; rfl | succ n => cases h
  have hBlk196 : mlkemV5KyberEnc_l1.blocks[196]? = some (mlkemV5KyberEnc_l1.blocks[196]!) := rfl
  have hBlk197 : mlkemV5KyberEnc_l1.blocks[197]? = some (mlkemV5KyberEnc_l1.blocks[197]!) := rfl
  have hBlk201 : mlkemV5KyberEnc_l1.blocks[201]? = some (mlkemV5KyberEnc_l1.blocks[201]!) := rfl
  have hTerm196 : (mlkemV5KyberEnc_l1.blocks[196]!).term =
      .br 197 [91, 90, 89, 88, 87, 86, 85, 84, 2, 1, 6, 7, 3, 8, 5, 4, 19, 10, 9, 0, 67, 66, 65] := rfl
  have hTerm197 : (mlkemV5KyberEnc_l1.blocks[197]!).term =
      .br 198 [87, 86, 85, 84, 83, 82, 81, 80, 6, 15, 2, 8, 7, 60, 5, 16, 23, 10, 37, 58, 18, 1, 56, 11, 4, 71, 3, 25, 34, 0, 26, 12, 67, 66, 65] := rfl
  have hTerm201 : (mlkemV5KyberEnc_l1.blocks[201]!).term =
      .condBr 0 196 [55, 54, 53, 52, 51, 50, 49, 48, 30] 202 [55, 54, 53, 51, 50, 49, 48] := rfl
  have hArgs0Eval : sargs0.map (SymVal.eval (fun _ => ab 0)) =
      [.int .w64 (BitVec.ofNat 64 idx.val), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
       .int .w64 (BitVec.ofNat 64 (idx.val + 1)), .int .w64 (BitVec.ofNat 64 (256 * half.val)),
       .int .w64 (ab 0 + 26816#64), .int .w64 x20, .int .w64 (ab 0 + 12880#64),
       .int .w64 (ab 0 + 33056#64), .int .w64 (ab 0 + BitVec.ofNat 64 inOff)] := by
    fin_cases idx <;> fin_cases half <;> rfl
  rw [← hArgs0Eval]
  refine bufReaches_br_of_stepMlKemOpsFast hBlk196 hTerm196 hBases0 hSym hAlloca h196full hMatch0 ?_
  intro m196 hMatch196
  have h197full' : stepMlKemOpsFast (fun _ => none) byteAllocaMap (mlkemV5KyberEnc_l1.blocks[197]!).ops
      (([91, 90, 89, 88, 87, 86, 85, 84, 2, 1, 6, 7, 3, 8, 5, 4, 19, 10, 9, 0, 67, 66, 65].map (symEnvGet e196')).reverse)
      [sb0] = some (e197, s197) := by
    rw [hTerm196] at h197full; exact h197full
  refine bufReaches_br_of_stepMlKemOpsFast hBlk197 hTerm197 hBases0 hSym hAlloca h197full' hMatch196 ?_
  intro m197 hMatch197
  have hBases197 : ∀ (i : Nat) (sb : SymBuf), s197[i]? = some sb → sb.base = (fun _ => ab 0) i :=
    MlKemV5BufSim.stepMlKemOpsFast_preserves_bases h197full' hBases0
  have hChain' : runBrChain mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 3 198
      ([87, 86, 85, 84, 83, 82, 81, 80, 6, 15, 2, 8, 7, 60, 5, 16, 23, 10, 37, 58, 18, 1, 56, 11, 4, 71, 3, 25, 34, 0, 26, 12, 67, 66, 65].map (symEnvGet e197))
      s197 = some (201, a201, s201in) := by
    rw [hTerm197] at hChain; exact hChain
  refine bufReaches_runBrChain 3 hBases197 hSym hAlloca hChain' hMatch197 ?_
  intro m201 hMatch201
  have hBases201 : ∀ (i : Nat) (sb : SymBuf), s201in[i]? = some sb → sb.base = (fun _ => ab 0) i :=
    runBrChain_preserves_bases hChain' hBases197
  have hCondEval : (symEnvGet e201' 0).eval (fun _ => ab 0) = .bool (half.val == 0) := by
    rw [hCond]; rfl
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk201 hTerm201 hBases201 hSym hAlloca h201step
    hCondEval hMatch201 ?_
  intro mEnd hMatchEnd
  rcases symBufsMatch_cons_elim hMatchEnd with ⟨cEnd, restEnd, rfl, hMEnd, hNilEnd⟩
  have hRestNil : restEnd = [] := symBufsMatch_nil_elim hNilEnd
  subst hRestNil
  rcases hMEnd with ⟨bs1, hCellEq, hBs1Len, hLenLe, hConst, hC16, hC8, hCh16⟩
  have hMEnd' : sbEnd.Matches (.init (ab 0) .full bs1) :=
    ⟨bs1, by rw [hBaseEnd, hDqEnd], hBs1Len, hLenLe, hConst, hC16, hC8, hCh16⟩
  rw [hCellEq, hBaseEnd, hDqEnd]
  have hBs1Len' : bs1.length = 32976 := by rw [hBs1Len, hLenEnd]
  have hOutVecs : ∀ m : Fin 16,
      (bs1.drop (12880 + 256 * half.val + 16 * m.val)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 m)) := by
    intro m
    have hLk := cbd2Out16_lookup hOut16 m
    have hSl := (hMEnd'.get_cache16 hLk).2.2
    simpa [Decaps768ReencNoiseCbdPure.hwCbd2OutVec, pA] using hSl
  have hPres : ∀ j < 32976,
      ¬(1728 ≤ j ∧ j < 2128) →
      ¬(12880 + 256 * half.val ≤ j ∧ j < 12880 + 256 * half.val + 256) →
      bs1[j]? = bs0[j]? := by
    intro j hIdx hNot1 hNot2
    have hChEnd' : sbEnd.chunk16 = some f := by rw [hChEnd]; simpa [sb0] using congrArg some hChEq
    have hMiss : lookupNat sbEnd.cache16 (16 * (j / 16)) = none := by
      refine lookupNat_none_of_all
        (P := fun k => (1728 ≤ k && k < 2128) ||
          (12880 + 256 * half.val ≤ k && k < 12880 + 256 * half.val + 256)) hKeysOk ?_
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> omega
    exact symBuf_matches_chunk16_byte hMEnd' hChEnd' (by omega) (by rw [hLenEnd])
      (fun k _ => rfl) (by rw [hLenEnd]; exact hIdx) hMiss
  have hCall := hNext bs1 hBs1Len' hOutVecs hPres
  fin_cases half
  · simp only [beq_self_eq_true, ↓reduceIte] at hCall hArgsEnd ⊢
    rw [hArgsEnd]
    have hEvalT :
        ([iVal, prfPtrVal, i1Val, .val (.int .w64 256#64), e1BaseVal, x20Val,
          .ptr 0 12880, .ptr 0 33056, nextInPtrVal] : List SymVal).map (SymVal.eval (fun _ => ab 0)) =
        [.int .w64 (BitVec.ofNat 64 idx.val), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
         .int .w64 (BitVec.ofNat 64 (idx.val + 1)), .int .w64 256#64,
         .int .w64 (ab 0 + 26816#64), .int .w64 x20, .int .w64 (ab 0 + 12880#64),
         .int .w64 (ab 0 + 33056#64), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val + 64))] := by
      fin_cases idx <;> rfl
    rw [hEvalT]; exact hCall
  · simp only [Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hCall hArgsEnd ⊢
    rw [hArgsEnd]
    have hEvalE :
        ([iVal, prfPtrVal, i1Val, e1BaseVal, x20Val, .ptr 0 12880, .ptr 0 33056] : List SymVal).map
          (SymVal.eval (fun _ => ab 0)) =
        [.int .w64 (BitVec.ofNat 64 idx.val), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
         .int .w64 (BitVec.ofNat 64 (idx.val + 1)), .int .w64 (ab 0 + 26816#64),
         .int .w64 x20, .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64)] := by
      fin_cases idx <;> rfl
    rw [hEvalE]; exact hCall

private def copyOut32 (sb : SymBuf) (baseOff : Nat) : List (Option (BitVec 128)) :=
  (List.range 32).map fun m => lookupNat sb.cache16 (baseOff + 16 * m)

private theorem copyOut32_lookup {sb : SymBuf} {baseOff : Nat} {f : Fin 32 → BitVec 128}
    (h : copyOut32 sb baseOff = (List.finRange 32).map fun m => some (f m)) (m : Fin 32) :
    lookupNat sb.cache16 (baseOff + 16 * m.val) = some (f m) := by
  have hm := congrArg (fun l => l[m.val]?) h
  fin_cases m <;> (
    dsimp only [copyOut32, List.finRange, List.range, List.range.loop, List.map] at hm
    exact Option.some.inj hm)

private theorem bufFuncMReaches_pure_or_zero_l
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {m : BufMem} {v0 v1 : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop} {x : BitVec 64}
    (h0 : envGet env v0 = .int .w64 0#64) (h1 : envGet env v1 = .int .w64 x)
    (hCont : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls rest (.int .w64 x :: env) regs k) Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.pure (.bin .or .w64) [v0, v1]) :: rest) env regs k)
      Q arm64BufRawSem := by
  have hEval : evalCorePureOp symAddr ab tls (.bin .or .w64) (envGetList env [v0, v1]) =
      .int .w64 x := by
    simp only [envGetList, List.map, h0, h1]
    change Val.int .w64 (0#64 ||| x) = Val.int .w64 x
    rw [BitVec.zero_or]
  simpa only [evalPromotedOps, hEval] using hCont

set_option maxRecDepth 4096 in
private theorem b195_step_split (base x20 : BitVec 64) (f : Nat → BitVec 128) (idx : Fin 4) :
    let sb0 : SymBuf := { base := base, len := 32976, chunk16 := some f }
    let sargs : List SymVal :=
      [.val (.int .w64 (BitVec.ofNat 64 idx.val)), .ptr 0 (28896 + 128 * idx.val),
       .ptr 0 26816, .val (.int .w64 x20), .ptr 0 12880, .ptr 0 33056]
    let e7 : List SymVal :=
      [.val (.int .w64 0#64), .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))),
       .val (.int .w64 1#64), .val (.int .w64 0#64), .val (.int .w64 0#64),
       .val (.int .w64 0#64), .val (.v128 0#128)] ++ sargs.reverse
    let e8 : List SymVal := .ptr 0 (28896 + 128 * idx.val) :: e7
    stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 195).take 7) sargs.reverse [sb0] =
      some (e7, [sb0]) ∧
    ∃ e195 sb1,
      stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 195).drop 8) e8 [sb0] =
        some (e195, [sb1]) ∧
      sb1.base = base ∧ sb1.dq = .full ∧ sb1.len = 32976 ∧ sb1.chunk16 = some f ∧
      sb1.cache16.all (fun p => 12880 ≤ p.1 && p.1 < 13392) = true ∧
      ([45, 44, 34, 36, 43, 42, 41, 40, 32].map (symEnvGet e195)) =
        [.val (.int .w64 (BitVec.ofNat 64 idx.val)), .ptr 0 (28896 + 128 * idx.val),
         .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))), .val (.int .w64 0#64),
         .ptr 0 26816, .val (.int .w64 x20), .ptr 0 12880, .ptr 0 33056,
         .ptr 0 (28896 + 128 * idx.val)] := by
  fin_cases idx <;> exact ⟨rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem b202_step_core (base x20 : BitVec 64) (f : Nat → BitVec 128) (idx : Fin 4) :
    let sb0 : SymBuf := { base := base, len := 32976, chunk16 := some f }
    let sargs : List SymVal :=
      [.val (.int .w64 (BitVec.ofNat 64 idx.val)), .ptr 0 (28896 + 128 * idx.val),
       .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))), .ptr 0 26816,
       .val (.int .w64 x20), .ptr 0 12880, .ptr 0 33056]
    ∃ e202 sb1,
      stepMlKemOpsFast (fun _ => none) byteAllocaMap (blkOps 202) sargs.reverse [sb0] =
        some (e202, [sb1]) ∧
      sb1.base = base ∧ sb1.dq = .full ∧ sb1.len = 32976 ∧ sb1.chunk16 = some f ∧
      sb1.cache16.all (fun p => 26816 + 512 * idx.val ≤ p.1 && p.1 < 26816 + 512 * idx.val + 512) = true ∧
      copyOut32 sb1 (26816 + 512 * idx.val) =
        ((List.finRange 32).map fun k => some (f (805 + k.val))) ∧
      symEnvGet e202 0 = .val (.bool (idx.val < 3)) ∧
      (if idx.val < 3 then
        ([115, 123, 144, 143, 142, 141].map (symEnvGet e202)) =
          [.val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))), .ptr 0 (28896 + 128 * (idx.val + 1)),
           .ptr 0 26816, .val (.int .w64 x20), .ptr 0 12880, .ptr 0 33056]
      else
        ([143, 141].map (symEnvGet e202)) = [.val (.int .w64 x20), .ptr 0 33056]) := by
  fin_cases idx <;> exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 400000 in
private theorem e1Iter_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls x20 : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {bs0 prfI : List (BitVec 8)} (idx : Fin 4)
    (hLen : bs0.length = 32976) (hCst : stackHasCbd2Csts bs0)
    (hPrfLen : prfI.length = 128)
    (hPrf : (bs0.drop (28896 + 128 * idx.val)).take 128 = prfI)
    (hNext : ∀ bsOut : List (BitVec 8),
      bsOut.length = 32976 →
      (bsOut.drop (26816 + 512 * idx.val)).take 512 =
        Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prfI) →
      (∀ j < 32976,
        ¬(1728 ≤ j ∧ j < 2128) →
        ¬(12880 ≤ j ∧ j < 13392) →
        ¬(26816 + 512 * idx.val ≤ j ∧ j < 26816 + 512 * idx.val + 512) →
        bsOut[j]? = bs0[j]?) →
      if idx.val < 3 then
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 195
          [.int .w64 (BitVec.ofNat 64 (idx.val + 1)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * (idx.val + 1))),
           .int .w64 (ab 0 + 26816#64), .int .w64 x20,
           .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64)]
          rs [.init (ab 0) .full bsOut] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 203
          [.int .w64 x20, .int .w64 (ab 0 + 33056#64)]
          rs [.init (ab 0) .full bsOut] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 195
      [.int .w64 (BitVec.ofNat 64 idx.val),
       .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
       .int .w64 (ab 0 + 26816#64), .int .w64 x20,
       .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64)]
      rs [.init (ab 0) .full bs0] arm64BufRawSem := by
  let f0 : Nat → BitVec 128 := fun k => word128OfBytesLE bs0 (16 * k)
  let sb0 : SymBuf := { base := ab 0, len := 32976, chunk16 := some f0 }
  have hMatch0 : SymBufsMatch [sb0] [.init (ab 0) .full bs0] := by
    refine symBufsMatch_cons ?_ symBufsMatch_nil
    have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bs0) (f := f0)
      (by omega) (fun k hk => by
        simpa [Val.encodeLE, f0] using (leBytes128_word128_slice (bs := bs0) (off := 16 * k) hk).symm)
    simpa [sb0, hLen] using hInit
  rcases b195_step_split (ab 0) x20 f0 idx with
    ⟨h195pre, e195, sb1, h195post, hB1, hD1, hL1, hCh1, hK1, hA1⟩
  have hBlk195 : mlkemV5KyberEnc_l1.blocks[195]? = some (mlkemV5KyberEnc_l1.blocks[195]!) := rfl
  have hTerm195 : (mlkemV5KyberEnc_l1.blocks[195]!).term = .br 196 [45, 44, 34, 36, 43, 42, 41, 40, 32] := rfl
  have hBases0 : ∀ (i : Nat) (sb : SymBuf), ([sb0] : List SymBuf)[i]? = some sb → sb.base = (fun _ => ab 0) i := by
    intro i sb h; cases i with | zero => cases h; rfl | succ n => cases h
  have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (symAddr s) := by intro _ _ h; cases h
  have hAlloca : ∀ slot sv, byteAllocaMap slot = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; rfl | succ n => cases h
  let sargs195 : List SymVal :=
    [.val (.int .w64 (BitVec.ofNat 64 idx.val)), .ptr 0 (28896 + 128 * idx.val),
     .ptr 0 26816, .val (.int .w64 x20), .ptr 0 12880, .ptr 0 33056]
  have hArgs195 : sargs195.map (SymVal.eval (fun _ => ab 0)) =
      [.int .w64 (BitVec.ofNat 64 idx.val), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
       .int .w64 (ab 0 + 26816#64), .int .w64 x20, .int .w64 (ab 0 + 12880#64),
       .int .w64 (ab 0 + 33056#64)] := by fin_cases idx <;> rfl
  rw [← hArgs195]
  have hOps195 : (promoteBlock Mem2RegPlan.empty 195 (mlkemV5KyberEnc_l1.blocks[195]!)).ops =
      ((blkOps 195).take 7).map .orig ++
        (.orig (.pure (.bin .or .w64) [0, 11]) :: (((blkOps 195).drop 8).map .orig ++ [])) := by
    rfl
  refine BufReaches.step_blk_eq hBlk195 hOps195 ?_
  rw [← List.map_reverse]
  refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast hBases0 hSym hAlloca h195pre hMatch0 ?_
  intro m7 hMatch7
  let e7 : List SymVal :=
    [.val (.int .w64 0#64), .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))),
     .val (.int .w64 1#64), .val (.int .w64 0#64), .val (.int .w64 0#64),
     .val (.int .w64 0#64), .val (.v128 0#128)] ++ sargs195.reverse
  have hOr0 : envGet (e7.map (SymVal.eval (fun _ => ab 0))) 0 = .int .w64 0#64 := rfl
  have hOr1 : envGet (e7.map (SymVal.eval (fun _ => ab 0))) 11 =
      .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)) := by
    fin_cases idx <;> rfl
  refine bufFuncMReaches_pure_or_zero_l hOr0 hOr1 ?_
  have hPre8Eq : (.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)) ::
      (e7.map (SymVal.eval (fun _ => ab 0)))) =
      ((SymVal.ptr 0 (28896 + 128 * idx.val) :: e7).map (SymVal.eval (fun _ => ab 0))) := by
    fin_cases idx <;> rfl
  rw [hPre8Eq]
  refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast hBases0 hSym hAlloca h195post hMatch7 ?_
  intro m1 hMatch1
  simp only [evalPromotedOps, hTerm195, evalPromotedTerm]
  refine BufFuncMReaches.ret ?_
  have hListEval : envGetList (e195.map (SymVal.eval (fun _ => ab 0))) [45, 44, 34, 36, 43, 42, 41, 40, 32] =
      ([45, 44, 34, 36, 43, 42, 41, 40, 32].map (symEnvGet e195)).map (SymVal.eval (fun _ => ab 0)) := by
    simp only [envGetList, List.map_map]
    refine List.map_congr_left fun v _ => ?_
    simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases h : e195[v]? <;> rfl
  rw [hListEval, hA1]
  rcases symBufsMatch_cons_elim hMatch1 with ⟨c1, rest1, rfl, hM1, hNil1⟩
  have hRest1 : rest1 = [] := symBufsMatch_nil_elim hNil1
  subst hRest1
  rcases hM1 with ⟨bs1, hCell1, hBs1Len, hLenLe1, hConst1, hC16_1, hC8_1, hCh16_1⟩
  have hM1' : sb1.Matches (.init (ab 0) .full bs1) :=
    ⟨bs1, by rw [hB1, hD1], hBs1Len, hLenLe1, hConst1, hC16_1, hC8_1, hCh16_1⟩
  rw [hCell1, hB1, hD1]
  have hBs1Len' : bs1.length = 32976 := by rw [hBs1Len, hL1]
  have hPres1 : ∀ j < 32976, ¬(12880 ≤ j ∧ j < 13392) → bs1[j]? = bs0[j]? := by
    intro j hIdx hNot
    have hMiss : lookupNat sb1.cache16 (16 * (j / 16)) = none := by
      refine lookupNat_none_of_all (P := fun k => 12880 ≤ k && k < 13392) hK1 ?_
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact symBuf_matches_chunk16_byte hM1' hCh1 (by omega) (by rw [hL1]) (fun k _ => rfl)
      (by rw [hL1]; exact hIdx) hMiss
  have hCst1 : stackHasCbd2Csts bs1 := by
    intro k v hK
    have hkLt : 16 * k + 16 ≤ 32976 ∧ 16 * k + 16 ≤ 12880 := by
      have := cbd2CstChunk_bounds hK; omega
    rw [list_slice_eq_of_getElem? (fun j ha hb => hPres1 j (by omega) (by omega))]
    exact hCst k v hK
  have hPrf1 : (bs1.drop (28896 + 128 * idx.val)).take 128 = prfI := by
    rw [list_slice_eq_of_getElem? (fun j ha hb => hPres1 j (by omega) (by omega))]
    exact hPrf
  have hArgs196 :
      ([.val (.int .w64 (BitVec.ofNat 64 idx.val)), .ptr 0 (28896 + 128 * idx.val),
        .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))), .val (.int .w64 0#64),
        .ptr 0 26816, .val (.int .w64 x20), .ptr 0 12880, .ptr 0 33056,
        .ptr 0 (28896 + 128 * idx.val)] : List SymVal).map (SymVal.eval (fun _ => ab 0)) =
      [.int .w64 (BitVec.ofNat 64 idx.val), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
       .int .w64 (BitVec.ofNat 64 (idx.val + 1)), .int .w64 (BitVec.ofNat 64 (256 * (0 : Fin 2).val)),
       .int .w64 (ab 0 + 26816#64), .int .w64 x20, .int .w64 (ab 0 + 12880#64),
       .int .w64 (ab 0 + 33056#64),
       .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val + 64 * (0 : Fin 2).val))] := by
    fin_cases idx <;> rfl
  rw [hArgs196]
  have hHalf0In : (bs1.drop (28896 + 128 * idx.val + 64 * (0 : Fin 2).val)).take 64 = prfI.take 64 := by
    have hT : ((bs1.drop (28896 + 128 * idx.val)).take 128).take 64 =
        (bs1.drop (28896 + 128 * idx.val)).take 64 := by rw [List.take_take]; rfl
    rw [← hPrf1, hT]; rfl
  refine e1Half_bufReaches idx 0 hBs1Len' hCst1 hHalf0In (by simp [hPrfLen]) ?_
  intro bs2 hBs2Len hOut0 hPres2
  have hCst2 : stackHasCbd2Csts bs2 := by
    intro k v hK
    have hkBnd : 16 * k + 16 ≤ 32976 ∧ ¬(1728 ≤ 16 * k ∧ 16 * k < 2128) ∧ 16 * k + 16 ≤ 12880 := by
      have := cbd2CstChunk_bounds hK; omega
    rw [list_slice_eq_of_getElem? (fun j ha hb => hPres2 j (by omega) (by omega) (by omega))]
    exact hCst1 k v hK
  have hPrf2 : (bs2.drop (28896 + 128 * idx.val)).take 128 = prfI := by
    rw [list_slice_eq_of_getElem? (fun j ha hb => hPres2 j (by omega) (by omega) (by omega))]
    exact hPrf1
  have hHalf1In : (bs2.drop (28896 + 128 * idx.val + 64 * (1 : Fin 2).val)).take 64 = prfI.drop 64 := by
    have hD : ((bs2.drop (28896 + 128 * idx.val)).take 128).drop 64 =
        (bs2.drop (28896 + 128 * idx.val + 64)).take 64 := by rw [List.drop_take, List.drop_drop]
    rw [← hPrf2, hD]; rfl
  refine e1Half_bufReaches idx 1 hBs2Len hCst2 hHalf1In (by simp [hPrfLen]) ?_
  intro bs3 hBs3Len hOut1 hPres3
  -- Now at b202: copy [12880..13392) to [26816 + 512 * idx .. +512)
  let f3 : Nat → BitVec 128 := fun k => word128OfBytesLE bs3 (16 * k)
  let sb3 : SymBuf := { base := ab 0, len := 32976, chunk16 := some f3 }
  have hMatch3 : SymBufsMatch [sb3] [.init (ab 0) .full bs3] := by
    refine symBufsMatch_cons ?_ symBufsMatch_nil
    have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bs3) (f := f3)
      (by omega) (fun k hk => by
        simpa [Val.encodeLE, f3] using (leBytes128_word128_slice (bs := bs3) (off := 16 * k) hk).symm)
    simpa [sb3, hBs3Len] using hInit
  rcases b202_step_core (ab 0) x20 f3 idx with
    ⟨e202, sb4, h202step, hB4, hD4, hL4, hCh4, hK4, hCopy4, hCond4, hArgs4⟩
  have hBlk202 : mlkemV5KyberEnc_l1.blocks[202]? = some (mlkemV5KyberEnc_l1.blocks[202]!) := rfl
  have hTerm202 : (mlkemV5KyberEnc_l1.blocks[202]!).term =
      .condBr 0 195 [115, 123, 144, 143, 142, 141] 203 [143, 141] := rfl
  have hBases3 : ∀ (i : Nat) (sb : SymBuf), ([sb3] : List SymBuf)[i]? = some sb → sb.base = (fun _ => ab 0) i := by
    intro i sb h; cases i with | zero => cases h; rfl | succ n => cases h
  have hArgs202 :
      ([.val (.int .w64 (BitVec.ofNat 64 idx.val)), .ptr 0 (28896 + 128 * idx.val),
        .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))), .ptr 0 26816,
        .val (.int .w64 x20), .ptr 0 12880, .ptr 0 33056] : List SymVal).map
        (SymVal.eval (fun _ => ab 0)) =
      [.int .w64 (BitVec.ofNat 64 idx.val), .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
       .int .w64 (BitVec.ofNat 64 (idx.val + 1)), .int .w64 (ab 0 + 26816#64),
       .int .w64 x20, .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64)] := by
    fin_cases idx <;> rfl
  rw [← hArgs202]
  have hCond4Eval : (symEnvGet e202 0).eval (fun _ => ab 0) = .bool (idx.val < 3) := by
    rw [hCond4]; rfl
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk202 hTerm202 hBases3 hSym hAlloca h202step
    hCond4Eval hMatch3 ?_
  intro m4 hMatch4
  rcases symBufsMatch_cons_elim hMatch4 with ⟨c4, rest4, rfl, hM4, hNil4⟩
  have hRest4 : rest4 = [] := symBufsMatch_nil_elim hNil4
  subst hRest4
  rcases hM4 with ⟨bs4, hCell4, hBs4Len, hLenLe4, hConst4, hC16_4, hC8_4, hCh16_4⟩
  have hM4' : sb4.Matches (.init (ab 0) .full bs4) :=
    ⟨bs4, by rw [hB4, hD4], hBs4Len, hLenLe4, hConst4, hC16_4, hC8_4, hCh16_4⟩
  rw [hCell4, hB4, hD4]
  have hBs4Len' : bs4.length = 32976 := by rw [hBs4Len, hL4]
  have hPoly : (bs4.drop (26816 + 512 * idx.val)).take 512 =
      Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prfI) := by
    apply poly16ToBytes_eq_of_slices (by omega)
    intro k
    have hLk := copyOut32_lookup hCopy4 k
    have hSl := (hM4'.get_cache16 hLk).2.2
    rw [hSl]
    refine congrArg (fun v => Val.encodeLE .w128 (.v128 v)) ?_
    -- f3 (805 + k.val) = PolyVec128 (neonCbd2Poly16 prfI) k
    rw [← Decaps768ReencNoiseCbdPure.hwCbd2Full_eq_polyVec128 prfI k]
    have hEqOff : 16 * (805 + k.val) = 12880 + 16 * k.val := by omega
    have hF3 : Val.encodeLE .w128 (.v128 (f3 (805 + k.val))) = (bs3.drop (12880 + 16 * k.val)).take 16 := by
      rw [← hEqOff]
      simpa [Val.encodeLE, f3] using leBytes128_word128_slice (bs := bs3) (off := 16 * (805 + k.val)) (by omega)
    have hTarget : (bs3.drop (12880 + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (if hk : k.val < 16 then
          Decaps768ReencNoiseCbdPure.hwCbd2OutVec (prfI.take 64) ⟨k.val, hk⟩
        else Decaps768ReencNoiseCbdPure.hwCbd2OutVec (prfI.drop 64) ⟨k.val - 16, by omega⟩)) := by
      split_ifs with hk
      · have hKeep : (bs3.drop (12880 + 16 * k.val)).take 16 = (bs2.drop (12880 + 16 * k.val)).take 16 :=
          list_slice_eq_of_getElem? (fun j ha hb => hPres3 j (by omega) (by omega) (by omega))
        rw [hKeep]
        simpa using hOut0 ⟨k.val, hk⟩
      · have hEq2 : 12880 + 16 * k.val = 12880 + 256 * 1 + 16 * (k.val - 16) := by omega
        rw [hEq2]
        exact hOut1 ⟨k.val - 16, by omega⟩
    have hEnc := hF3.trans hTarget
    simp only [Val.encodeLE] at hEnc
    have hW := congrArg (fun l => word128OfBytesLE l 0) hEnc
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hW
  have hPres4 : ∀ j < 32976,
      ¬(1728 ≤ j ∧ j < 2128) → ¬(12880 ≤ j ∧ j < 13392) →
      ¬(26816 + 512 * idx.val ≤ j ∧ j < 26816 + 512 * idx.val + 512) →
      bs4[j]? = bs0[j]? := by
    intro j hIdx hNot1 hNot2 hNot3
    have hMiss : lookupNat sb4.cache16 (16 * (j / 16)) = none := by
      refine lookupNat_none_of_all
        (P := fun k => 26816 + 512 * idx.val ≤ k && k < 26816 + 512 * idx.val + 512) hK4 ?_
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    have h43 : bs4[j]? = bs3[j]? :=
      symBuf_matches_chunk16_byte hM4' hCh4 (by omega) (by rw [hL4]) (fun k _ => rfl)
        (by rw [hL4]; exact hIdx) hMiss
    rw [h43, hPres3 j hIdx hNot1 (by omega), hPres2 j hIdx hNot1 (by omega), hPres1 j hIdx hNot2]
  have hCall := hNext bs4 hBs4Len' hPoly hPres4
  by_cases hLt3 : idx.val < 3
  · simp only [hLt3, decide_true, ↓reduceIte] at hCall hArgs4 ⊢
    rw [hArgs4]
    have hEq : ([.val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))),
        .ptr 0 (28896 + 128 * (idx.val + 1)), .ptr 0 26816,
        .val (.int .w64 x20), .ptr 0 12880, .ptr 0 33056] : List SymVal).map
        (SymVal.eval (fun _ => ab 0)) =
      [.int .w64 (BitVec.ofNat 64 (idx.val + 1)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * (idx.val + 1))),
       .int .w64 (ab 0 + 26816#64), .int .w64 x20,
       .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64)] := by
      simp [SymVal.eval]
    rw [hEq]; exact hCall
  · simp only [hLt3, decide_false, ↓reduceIte] at hCall hArgs4 ⊢
    rw [hArgs4]; exact hCall

set_option maxRecDepth 4096 in
private theorem b194_step_core (base x20 : BitVec 64) (f : Nat → BitVec 128)
    (v32032 v32016 v12944 : BitVec 128) :
    let sb0 : SymBuf := { base := base, len := 32976, chunk16 := some f }
    let sargs : List SymVal :=
      [.val (.int .w64 0#64), .ptr 0 28896, .ptr 0 26816, .val (.int .w64 x20),
       .ptr 0 12880, .ptr 0 33056, .val (.v128 v32032), .val (.v128 v32016), .val (.v128 v12944)]
    ∃ e194 sb1,
      stepMlKemOpsFast (fun _ => none) byteAllocaMap (blkOps 194) sargs.reverse [sb0] =
        some (e194, [sb1]) ∧
      sb1.base = base ∧ sb1.dq = .full ∧ sb1.len = 32976 ∧ sb1.chunk16 = some f ∧
      sb1.cache16.all (fun p => (29056 ≤ p.1 && p.1 < 29088) || (29152 ≤ p.1 && p.1 < 29408)) = true ∧
      lookupNat sb1.cache16 29056 = some v32016 ∧
      lookupNat sb1.cache16 29072 = some v32032 ∧
      (List.range 8).map (fun j => lookupNat sb1.cache16 (29152 + 16 * j)) =
        (List.range 8).map (fun j => some (f (2021 + j))) ∧
      (List.range 8).map (fun j => lookupNat sb1.cache16 (29280 + 16 * j)) =
        [some (f 805), some (f 806), some (f 807), some (f 808),
         some v12944, some (f 810), some (f 811), some (f 812)] ∧
      ([56, 55, 54, 53, 52, 51].map (symEnvGet e194)) =
        [.val (.int .w64 0#64), .ptr 0 28896, .ptr 0 26816, .val (.int .w64 x20),
         .ptr 0 12880, .ptr 0 33056] :=
  ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem kyberEncV5_b194_to_b203
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack prf4 prf5 prf6 prf7 : List (BitVec 8)}
    (hStackLen : stack.length = 32992) (hCst : stackHasCbd2Csts stack)
    (hP4Len : prf4.length = 128) (hP5Len : prf5.length = 128)
    (hP6Len : prf6.length = 128) (hP7Len : prf7.length = 128)
    -- Pre-existing slices written by b193 before jumping to b194:
    (h28896 : (stack.drop 28896).take 128 = prf4)
    (h29024 : (stack.drop 29024).take 32 = prf5.take 32)
    (h29088 : (stack.drop 29088).take 64 = prf5.drop 64)
    (h32336 : (stack.drop 32336).take 128 = prf6)
    (h12880 : (stack.drop 12880).take 128 = prf7)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      (stack'.drop 26816).take 512 = Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prf4) →
      (stack'.drop 27328).take 512 = Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prf5) →
      (stack'.drop 27840).take 512 = Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prf6) →
      (stack'.drop 28352).take 512 = Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prf7) →
      (∀ idx < 32992,
        ¬(1728 ≤ idx ∧ idx < 2128) →
        ¬(12880 ≤ idx ∧ idx < 13392) →
        ¬(26816 ≤ idx ∧ idx < 28864) →
        ¬(29056 ≤ idx ∧ idx < 29408) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 203 [.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 194
        [.int .w64 0#64, .int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 26816#64),
         .int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64),
         .v128 (word128OfBytesLE prf5 48), .v128 (word128OfBytesLE prf5 32),
         .v128 (word128OfBytesLE prf7 64)] [] := by
  let tail16 := stack.drop 32976
  let bs0 := stack.take 32976
  have hBs0Len : bs0.length = 32976 := by simp [bs0, hStackLen]
  have hSlice0 : ∀ off n, off + n ≤ 32976 → (bs0.drop off).take n = (stack.drop off).take n := by
    intro off n hle
    simp only [bs0, List.drop_take, List.take_take]
    rw [show min n (32976 - off) = n by omega]
  have hCst0 : stackHasCbd2Csts bs0 := by
    intro k v hK
    have hkLt : 16 * k + 16 ≤ 32976 := by
      have := cbd2CstChunk_bounds hK; omega
    rw [hSlice0 (16 * k) 16 hkLt]; exact hCst k v hK
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ bsF : List (BitVec 8),
      out = .jump 203 [.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)] [] ∧
      m' = [.init (ab 0) .full bsF] ∧
      bsF.length = 32976 ∧
      (bsF.drop 26816).take 512 = Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prf4) ∧
      (bsF.drop 27328).take 512 = Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prf5) ∧
      (bsF.drop 27840).take 512 = Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prf6) ∧
      (bsF.drop 28352).take 512 = Encaps2Defs.poly16ToBytes (neonCbd2Poly16 prf7) ∧
      (∀ idx < 32976,
        ¬(1728 ≤ idx ∧ idx < 2128) →
        ¬(12880 ≤ idx ∧ idx < 13392) →
        ¬(26816 ≤ idx ∧ idx < 28864) →
        ¬(29056 ≤ idx ∧ idx < 29408) →
        bsF[idx]? = bs0[idx]?)
  have hReach : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase Stop 194
      [.int .w64 0#64, .int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 26816#64),
       .int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64),
       .v128 (word128OfBytesLE prf5 48), .v128 (word128OfBytesLE prf5 32),
       .v128 (word128OfBytesLE prf7 64)]
      [] [.init (ab 0) .full bs0] arm64BufRawSem := by
    let f0 : Nat → BitVec 128 := fun k => word128OfBytesLE bs0 (16 * k)
    let sb0 : SymBuf := { base := ab 0, len := 32976, chunk16 := some f0 }
    have hMatch0 : SymBufsMatch [sb0] [.init (ab 0) .full bs0] := by
      refine symBufsMatch_cons ?_ symBufsMatch_nil
      have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bs0) (f := f0)
        (by omega) (fun k hk => by
          simpa [Val.encodeLE, f0] using (leBytes128_word128_slice (bs := bs0) (off := 16 * k) hk).symm)
      simpa [sb0, hBs0Len] using hInit
    rcases b194_step_core (ab 0) (envCtx.symAddr 36) f0
      (word128OfBytesLE prf5 48) (word128OfBytesLE prf5 32) (word128OfBytesLE prf7 64) with
      ⟨e194, sb1, h194step, hB1, hD1, hL1, hCh1, hK1, hLk5a, hLk5b, hLk6, hLk7, hA1⟩
    have hBlk194 : mlkemV5KyberEnc_l1.blocks[194]? = some (mlkemV5KyberEnc_l1.blocks[194]!) := rfl
    have hTerm194 : (mlkemV5KyberEnc_l1.blocks[194]!).term = .br 195 [56, 55, 54, 53, 52, 51] := rfl
    have hBases0 : ∀ (i : Nat) (sb : SymBuf), ([sb0] : List SymBuf)[i]? = some sb → sb.base = (fun _ => ab 0) i := by
      intro i sb h; cases i with | zero => cases h; rfl | succ n => cases h
    have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
        sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
    have hAlloca : ∀ slot sv, byteAllocaMap slot = some sv →
        sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => cases h; rfl | succ n => cases h
    have hArgs194 :
        ([.val (.int .w64 0#64), .ptr 0 28896, .ptr 0 26816, .val (.int .w64 (envCtx.symAddr 36)),
          .ptr 0 12880, .ptr 0 33056, .val (.v128 (word128OfBytesLE prf5 48)),
          .val (.v128 (word128OfBytesLE prf5 32)), .val (.v128 (word128OfBytesLE prf7 64))] : List SymVal).map
          (SymVal.eval (fun _ => ab 0)) =
        [.int .w64 0#64, .int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 26816#64),
         .int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64),
         .v128 (word128OfBytesLE prf5 48), .v128 (word128OfBytesLE prf5 32),
         .v128 (word128OfBytesLE prf7 64)] := rfl
    rw [← hArgs194]
    refine bufReaches_br_of_stepMlKemOpsFast hBlk194 hTerm194 hBases0 hSym hAlloca h194step hMatch0 ?_
    intro m1 hMatch1
    rcases symBufsMatch_cons_elim hMatch1 with ⟨c1, rest1, rfl, hM1, hNil1⟩
    have hRest1 : rest1 = [] := symBufsMatch_nil_elim hNil1
    subst hRest1
    rcases hM1 with ⟨bs1, hCell1, hBs1Len, hLenLe1, hConst1, hC16_1, hC8_1, hCh16_1⟩
    have hM1' : sb1.Matches (.init (ab 0) .full bs1) :=
      ⟨bs1, by rw [hB1, hD1], hBs1Len, hLenLe1, hConst1, hC16_1, hC8_1, hCh16_1⟩
    rw [hCell1, hB1, hD1, hA1]
    have hBs1Len' : bs1.length = 32976 := by rw [hBs1Len, hL1]
    have hPres1 : ∀ j < 32976, ¬((29056 ≤ j ∧ j < 29088) ∨ (29152 ≤ j ∧ j < 29408)) → bs1[j]? = bs0[j]? := by
      intro j hIdx hNot
      have hMiss : lookupNat sb1.cache16 (16 * (j / 16)) = none := by
        refine lookupNat_none_of_all (P := fun k => (29056 ≤ k && k < 29088) || (29152 ≤ k && k < 29408)) hK1 ?_
        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      exact symBuf_matches_chunk16_byte hM1' hCh1 (by omega) (by rw [hL1]) (fun k _ => rfl)
        (by rw [hL1]; exact hIdx) hMiss
    have hCst1 : stackHasCbd2Csts bs1 := by
      intro k v hK
      have hkLt : 16 * k + 16 ≤ 32976 ∧ 16 * k + 16 ≤ 29056 := by
        have := cbd2CstChunk_bounds hK; omega
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPres1 j (by omega) (by omega))]
      exact hCst0 k v hK
    -- Helper: rebuild 128B slice from 8 16B slices
    have hSlice128 : ∀ (dstOff : Nat) (p : List (BitVec 8)), dstOff + 128 ≤ 32976 → p.length = 128 →
        (∀ m : Fin 8, (bs1.drop (dstOff + 16 * m.val)).take 16 = (p.drop (16 * m.val)).take 16) →
        (bs1.drop dstOff).take 128 = p := by
      intro dstOff p hDst hPL hM8
      apply List.ext_getElem?
      intro j
      by_cases hj : j < 128
      · have hK : j / 16 < 8 := by omega
        have hMod : j % 16 < 16 := Nat.mod_lt _ (by decide)
        have hEl := congrArg (fun l => l[j % 16]?) (hM8 ⟨j / 16, hK⟩)
        simp only [List.getElem?_take, hMod, ↓reduceIte, List.getElem?_drop] at hEl
        rw [List.getElem?_take_of_lt hj, List.getElem?_drop]
        have h1 : dstOff + j = dstOff + 16 * (j / 16) + j % 16 := by omega
        have h2 : j = 16 * (j / 16) + j % 16 := by omega
        rw [h1, hEl, ← h2]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by omega)]
    have hP4_1 : (bs1.drop (28896 + 128 * 0)).take 128 = prf4 := by
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPres1 j (by omega) (by omega)),
          hSlice0 28896 128 (by decide)]
      exact h28896
    have hP5_1 : (bs1.drop (28896 + 128 * 1)).take 128 = prf5 := by
      have h5a : (bs1.drop 29024).take 32 = prf5.take 32 := by
        rw [list_slice_eq_of_getElem? (fun j ha hb => hPres1 j (by omega) (by omega)),
            hSlice0 29024 32 (by decide)]
        exact h29024
      have h5b : (bs1.drop 29056).take 16 = (prf5.drop 32).take 16 := by
        have hSl := (hM1'.get_cache16 hLk5a).2.2
        simpa [Val.encodeLE, leBytes128_word128_slice (bs := prf5) (off := 32) (by omega)] using hSl
      have h5c : (bs1.drop 29072).take 16 = (prf5.drop 48).take 16 := by
        have hSl := (hM1'.get_cache16 hLk5b).2.2
        simpa [Val.encodeLE, leBytes128_word128_slice (bs := prf5) (off := 48) (by omega)] using hSl
      have h5d : (bs1.drop 29088).take 64 = prf5.drop 64 := by
        rw [list_slice_eq_of_getElem? (fun j ha hb => hPres1 j (by omega) (by omega)),
            hSlice0 29088 64 (by decide)]
        exact h29088
      have h64 : (bs1.drop 29024).take 64 = prf5.take 64 := by
        have h48 := slice_append_eq h5a h5b (by omega)
        have h64' := slice_append_eq h48 h5c (by omega)
        rw [h64']
        have hSplit : prf5.take 64 = prf5.take 32 ++ (prf5.drop 32).take 16 ++ (prf5.drop 48).take 16 := by
          have s1 := (List.take_append_drop 32 (prf5.take 64)).symm
          have s2 := (List.take_append_drop 16 ((prf5.take 64).drop 32)).symm
          simp only [List.take_take, List.drop_take, List.drop_drop] at s1 s2
          rw [show min 32 64 = 32 by decide] at s1
          rw [show 64 - 32 = 32 by decide, show min 16 32 = 16 by decide,
              show 32 - 16 = 16 by decide] at s2
          rw [s1, s2, List.append_assoc]
        exact hSplit.symm
      have hAll := slice_append_eq h64 h5d (by omega)
      simpa [List.take_append_drop] using hAll
    have hP6_1 : (bs1.drop (28896 + 128 * 2)).take 128 = prf6 := by
      apply hSlice128 29152 prf6 (by decide) hP6Len
      intro m
      have hLk : lookupNat sb1.cache16 (29152 + 16 * m.val) = some (f0 (2021 + m.val)) := by
        have hm := congrArg (fun l => l[m.val]?) hLk6
        fin_cases m <;> (dsimp only [List.range, List.range.loop, List.map] at hm; exact Option.some.inj hm)
      have hSl := (hM1'.get_cache16 hLk).2.2
      have hEq : (bs0.drop (16 * (2021 + m.val))).take 16 = (prf6.drop (16 * m.val)).take 16 := by
        rw [← h32336, ← hSlice0 32336 128 (by decide)]
        simp only [List.drop_take, List.drop_drop, List.take_take]
        have hMin : min 16 (128 - 16 * m.val) = 16 := by omega
        have hOff : 32336 + 16 * m.val = 16 * (2021 + m.val) := by omega
        rw [hMin, hOff]
      rw [hSl, ← hEq]
      simpa [Val.encodeLE, f0] using leBytes128_word128_slice (bs := bs0) (off := 16 * (2021 + m.val)) (by omega)
    have hP7_1 : (bs1.drop (28896 + 128 * 3)).take 128 = prf7 := by
      apply hSlice128 29280 prf7 (by decide) hP7Len
      intro m
      have hm := congrArg (fun l => l[m.val]?) hLk7
      have hEq0 : ∀ (j : Nat), j < 8 →
          (bs0.drop (16 * (805 + j))).take 16 = (prf7.drop (16 * j)).take 16 := by
        intro j hj
        rw [← h12880, ← hSlice0 12880 128 (by decide)]
        simp only [List.drop_take, List.drop_drop, List.take_take]
        have hMin : min 16 (128 - 16 * j) = 16 := by omega
        have hOff : 12880 + 16 * j = 16 * (805 + j) := by omega
        rw [hMin, hOff]
      fin_cases m
      · dsimp only [List.range, List.range.loop, List.map] at hm
        have hSl := (hM1'.get_cache16 (Option.some.inj hm)).2.2
        rw [hSl, ← hEq0 0 (by decide)]; simpa [Val.encodeLE, f0] using leBytes128_word128_slice (bs := bs0) (off := 16 * 805) (by omega)
      · dsimp only [List.range, List.range.loop, List.map] at hm
        have hSl := (hM1'.get_cache16 (Option.some.inj hm)).2.2
        rw [hSl, ← hEq0 1 (by decide)]; simpa [Val.encodeLE, f0] using leBytes128_word128_slice (bs := bs0) (off := 16 * 806) (by omega)
      · dsimp only [List.range, List.range.loop, List.map] at hm
        have hSl := (hM1'.get_cache16 (Option.some.inj hm)).2.2
        rw [hSl, ← hEq0 2 (by decide)]; simpa [Val.encodeLE, f0] using leBytes128_word128_slice (bs := bs0) (off := 16 * 807) (by omega)
      · dsimp only [List.range, List.range.loop, List.map] at hm
        have hSl := (hM1'.get_cache16 (Option.some.inj hm)).2.2
        rw [hSl, ← hEq0 3 (by decide)]; simpa [Val.encodeLE, f0] using leBytes128_word128_slice (bs := bs0) (off := 16 * 808) (by omega)
      · dsimp only [List.range, List.range.loop, List.map] at hm
        have hSl := (hM1'.get_cache16 (Option.some.inj hm)).2.2
        rw [hSl]; simpa [Val.encodeLE] using leBytes128_word128_slice (bs := prf7) (off := 64) (by omega)
      · dsimp only [List.range, List.range.loop, List.map] at hm
        have hSl := (hM1'.get_cache16 (Option.some.inj hm)).2.2
        rw [hSl, ← hEq0 5 (by decide)]; simpa [Val.encodeLE, f0] using leBytes128_word128_slice (bs := bs0) (off := 16 * 810) (by omega)
      · dsimp only [List.range, List.range.loop, List.map] at hm
        have hSl := (hM1'.get_cache16 (Option.some.inj hm)).2.2
        rw [hSl, ← hEq0 6 (by decide)]; simpa [Val.encodeLE, f0] using leBytes128_word128_slice (bs := bs0) (off := 16 * 811) (by omega)
      · dsimp only [List.range, List.range.loop, List.map] at hm
        have hSl := (hM1'.get_cache16 (Option.some.inj hm)).2.2
        rw [hSl, ← hEq0 7 (by decide)]; simpa [Val.encodeLE, f0] using leBytes128_word128_slice (bs := bs0) (off := 16 * 812) (by omega)
    -- Unroll 4 iterations of e1Iter_bufReaches (idx = 0, 1, 2, 3)
    change BufReaches _ _ _ _ _ 195
      [.int .w64 (BitVec.ofNat 64 (0 : Fin 4).val),
       .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * (0 : Fin 4).val)),
       .int .w64 (ab 0 + 26816#64), .int .w64 (envCtx.symAddr 36),
       .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64)] _ _ _
    refine e1Iter_bufReaches 0 hBs1Len' hCst1 hP4Len hP4_1 ?_
    intro bsA hBsALen hOutA hPresA
    have hCstA : stackHasCbd2Csts bsA := by
      intro k v hK
      have hkBnd : 16 * k + 16 ≤ 32976 ∧ ¬(1728 ≤ 16 * k ∧ 16 * k < 2128) ∧ 16 * k + 16 ≤ 12880 := by
        have := cbd2CstChunk_bounds hK; omega
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPresA j (by omega) (by omega) (by omega) (by omega))]
      exact hCst1 k v hK
    have hP5_A : (bsA.drop (28896 + 128 * 1)).take 128 = prf5 := by
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPresA j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)))]
      exact hP5_1
    have hP6_A : (bsA.drop (28896 + 128 * 2)).take 128 = prf6 := by
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPresA j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)))]
      exact hP6_1
    have hP7_A : (bsA.drop (28896 + 128 * 3)).take 128 = prf7 := by
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPresA j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)))]
      exact hP7_1
    refine e1Iter_bufReaches 1 hBsALen hCstA hP5Len hP5_A ?_
    intro bsB hBsBLen hOutB hPresB
    have hCstB : stackHasCbd2Csts bsB := by
      intro k v hK
      have hkBnd : 16 * k + 16 ≤ 32976 ∧ ¬(1728 ≤ 16 * k ∧ 16 * k < 2128) ∧ 16 * k + 16 ≤ 12880 := by
        have := cbd2CstChunk_bounds hK; omega
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPresB j (by omega) (by omega) (by omega) (by omega))]
      exact hCstA k v hK
    have hP6_B : (bsB.drop (28896 + 128 * 2)).take 128 = prf6 := by
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPresB j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)))]
      exact hP6_A
    have hP7_B : (bsB.drop (28896 + 128 * 3)).take 128 = prf7 := by
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPresB j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)))]
      exact hP7_A
    refine e1Iter_bufReaches 2 hBsBLen hCstB hP6Len hP6_B ?_
    intro bsC hBsCLen hOutC hPresC
    have hCstC : stackHasCbd2Csts bsC := by
      intro k v hK
      have hkBnd : 16 * k + 16 ≤ 32976 ∧ ¬(1728 ≤ 16 * k ∧ 16 * k < 2128) ∧ 16 * k + 16 ≤ 12880 := by
        have := cbd2CstChunk_bounds hK; omega
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPresC j (by omega) (by omega) (by omega) (by omega))]
      exact hCstB k v hK
    have hP7_C : (bsC.drop (28896 + 128 * 3)).take 128 = prf7 := by
      rw [list_slice_eq_of_getElem? (fun j ha hb => hPresC j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)))]
      exact hP7_B
    refine e1Iter_bufReaches 3 hBsCLen hCstC hP7Len hP7_C ?_
    intro bsD hBsDLen hOutD hPresD
    refine BufReaches.done _ _ _ _ ?_
    refine ⟨bsD, rfl, rfl, hBsDLen, ?_, ?_, ?_, ?_, ?_⟩
    · have hEq : (bsD.drop 26816).take 512 = (bsA.drop 26816).take 512 :=
        list_slice_eq_of_getElem? (fun j ha hb => by
          rw [hPresD j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
              hPresC j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
              hPresB j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))])
      rw [hEq]; simpa using hOutA
    · have hEq : (bsD.drop 27328).take 512 = (bsB.drop 27328).take 512 :=
        list_slice_eq_of_getElem? (fun j ha hb => by
          rw [hPresD j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
              hPresC j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))])
      rw [hEq]; simpa using hOutB
    · have hEq : (bsD.drop 27840).take 512 = (bsC.drop 27840).take 512 :=
        list_slice_eq_of_getElem? (fun j ha hb =>
          hPresD j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)))
      rw [hEq]; simpa using hOutC
    · simpa using hOutD
    · intro j hIdx hN1 hN2 hN3 hN4
      rw [hPresD j hIdx hN1 hN2 (by change ¬(26816 + 512 * 3 ≤ j ∧ j < 26816 + 512 * 3 + 512); omega),
          hPresC j hIdx hN1 hN2 (by change ¬(26816 + 512 * 2 ≤ j ∧ j < 26816 + 512 * 2 + 512); omega),
          hPresB j hIdx hN1 hN2 (by change ¬(26816 + 512 * 1 ≤ j ∧ j < 26816 + 512 * 1 + 512); omega),
          hPresA j hIdx hN1 hN2 (by change ¬(26816 + 512 * 0 ≤ j ∧ j < 26816 + 512 * 0 + 512); omega),
          hPres1 j hIdx (by omega)]
  have hReachKept := bufReaches_keptAllocaPlan (sz := 32992) hReach
  have hSplitPre : ptsTo (ab 0) .full stack =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs0] ∗
       ptsTo (ab 0 + 32976#64) .full tail16) := by
    have hEqStack : stack = bs0 ++ tail16 := (List.take_append_drop 32976 stack).symm
    have hTailLen : tail16.length = 16 := by simp [tail16, hStackLen]
    have hApp : ptsTo (ab 0) .full (bs0 ++ tail16) =
        (ptsTo (ab 0) .full bs0 ∗ ptsTo (ab 0 + BitVec.ofNat 64 bs0.length) .full tail16) :=
      ptsTo_append (by rw [hBs0Len, hTailLen]; decide)
    conv_lhs => rw [hEqStack]
    rw [hApp, hBs0Len]
    simp only [interpBufMem, interpBufCell]
    change _ = (ptsTo (ab 0) .full bs0 ∗ AtomSep.emp) ∗ _
    rw [AtomSep.sepConj_emp]
  rw [hSplitPre, AtomSep.sepConj_assoc]
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReachKept ?_ ?_
  · intro nb nvs nrs m' hStop
    rcases hStop with ⟨bsF, hOutEq, rfl, hBsFLen, hE1_0, hE1_1, hE1_2, hE1_3, hPres⟩
    cases hOutEq
    let stack' := bsF ++ tail16
    have hStack'Len : stack'.length = 32992 := by simp [stack', tail16, hBsFLen, hStackLen]
    have hJoin : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full bsF] ∗
        (ptsTo (ab 0 + 32976#64) .full tail16 ∗ F)) = (ptsTo (ab 0) .full stack' ∗ F) := by
      have hTailLen : tail16.length = 16 := by simp [tail16, hStackLen]
      have hApp : ptsTo (ab 0) .full (bsF ++ tail16) =
          (ptsTo (ab 0) .full bsF ∗ ptsTo (ab 0 + BitVec.ofNat 64 bsF.length) .full tail16) :=
        ptsTo_append (by rw [hBsFLen, hTailLen]; decide)
      rw [hBsFLen] at hApp
      simp only [interpBufMem, interpBufCell]
      change (ptsTo (ab 0) .full bsF ∗ AtomSep.emp) ∗ (ptsTo (ab 0 + 32976#64) .full tail16 ∗ F) = _
      rw [AtomSep.sepConj_emp, ← AtomSep.sepConj_assoc]
      exact congrArg (· ∗ F) hApp.symm
    rw [hJoin]
    have hSlApp : ∀ off, off + 512 ≤ 32976 → (stack'.drop off).take 512 = (bsF.drop off).take 512 := by
      intro off hle
      dsimp only [stack']
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hBsFLen]; omega)]
    refine hCont stack' hStack'Len
      (by rw [hSlApp 26816 (by decide)]; exact hE1_0)
      (by rw [hSlApp 27328 (by decide)]; exact hE1_1)
      (by rw [hSlApp 27840 (by decide)]; exact hE1_2)
      (by rw [hSlApp 28352 (by decide)]; exact hE1_3) ?_
    intro j hIdx hN1 hN2 hN3 hN4
    by_cases hLt : j < 32976
    · rw [show stack'[j]? = bsF[j]? by simp [stack', List.getElem?_append_left, hBsFLen, hLt]]
      rw [hPres j hLt hN1 hN2 hN3 hN4]
      simp [bs0, List.getElem?_take_of_lt hLt]
    · rw [show stack'[j]? = tail16[j - 32976]? by
        simp [stack', List.getElem?_append_right, hBsFLen, show 32976 ≤ j by omega]]
      simp [tail16, List.getElem?_drop, show 32976 + (j - 32976) = j by omega]
  · intro vals nrs m' hStop
    rcases hStop with ⟨_, hOutEq, _⟩
    cases hOutEq

/-! ### Section 5: Part A Pure Loop (`b163..b191 -> b192`: rodata spill + `r[0..3]` CBD2 + FwdNTT) -/

/-- `symMap` for `b163..b165`: maps `.rodata` symbols `12..35` to buffers `1..24` at offset `0`,
    and `sym 36` (`zetaAtom`) to virtual buffer `25` at offset `0` (so `ADRP + ADD` folds to `.ptr 25 0`). -/
private def roSymMap (s : SymId) : Option SymVal :=
  if 12 ≤ s ∧ s ≤ 35 then some (.ptr (s - 11) 0)
  else if s = 36 then some (.ptr 25 0)
  else none

/-- The 24 `.rodata` stack offsets written by `b163..b165`, ordered by `sym 12..35`. -/
private def roStackOffs : List Nat :=
  [2368, 2320, 2288, 2272, 2256, 2240, 2224, 2208,
   2192, 2176, 2160, 2144, 2432, 2128, 1712, 2416,
   2400, 2384, 2464, 2448, 2352, 2336, 2304, 1696]

/-- The 28 `prf0..3` stack offsets written by `b163..b165` (every 16B chunk in `[28896..29408)`
    except `28912, 28960, 28992, 29008`, which `b162` wrote before branching to `b163`). -/
private def b163PrfDstOffs : List Nat :=
  [28896, 28928, 28944, 28976, 29024, 29040, 29056, 29072,
   29088, 29104, 29120, 29136, 29152, 29168, 29184, 29200,
   29216, 29232, 29248, 29264, 29280, 29296, 29312, 29328,
   29344, 29360, 29376, 29392]

/-- The 20 scalar NTT / Barrett constants carried unchanged across `b166..b191`. -/
private def nttCstVals (x20 : BitVec 64) (stackBase : BitVec 64) : List Val :=
  [.int .w64 411#64, .int .w64 8859#64, .int .w64 (stackBase + 12880#64), .int .w64 x20,
   .int .w64 18426#64, .int .w64 37463#64, .int .w64 1017#64, .int .w64 24313#64,
   .int .w64 (stackBase + 33056#64), .int .w64 55004#64, .int .w64 732#64, .int .w64 608#64,
   .int .w64 26675#64, .int .w64 63965#64, .int .w64 49373#64, .int .w64 62209#64]

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem b163_to_b165_step_core
    (bases : Nat → BitVec 64)
    (f : Nat → BitVec 128) (ro : Nat → BitVec 128)
    (v32032 v32064 v32336 : BitVec 128) :
    let sb0 : SymBuf := { base := bases 0, len := 32976, chunk16 := some f }
    let roBufs : List SymBuf :=
      (List.range 24).map fun k =>
        { base := bases (k + 1), dq := .discarded, len := 16, chunk16 := some (fun _ => ro k) }
    let sargs163 : List SymVal :=
      [.ptrPage 2 0, .ptr 0 12880, .ptrPage 8 0, .ptrPage 9 0,
       .ptr 0 24768, .ptr 0 33056,
       .val (.v128 v32032), .val (.v128 v32064), .val (.v128 v32336),
       .ptrPage 1 0, .ptrPage 3 0, .ptrPage 4 0, .ptrPage 5 0, .ptrPage 6 0, .ptrPage 7 0]
    ∃ sb1,
      MlKemV5BufSim.runBrChain mlkemV5KyberEnc_l1 roSymMap byteAllocaMap 3 163 sargs163 (sb0 :: roBufs) =
        some (166,
          [.ptr 0 28896, .ptr 0 24784,
           .val (.int .w64 411#64), .val (.int .w64 8859#64),
           .ptr 0 12880, .ptr 25 0,
           .val (.int .w64 18426#64), .val (.int .w64 37463#64),
           .val (.int .w64 1017#64), .val (.int .w64 24313#64),
           .ptr 0 33056, .val (.int .w64 55004#64),
           .val (.int .w64 732#64), .val (.int .w64 608#64),
           .val (.int .w64 26675#64), .val (.int .w64 63965#64),
           .val (.int .w64 49373#64), .val (.int .w64 62209#64),
           .val (.int .w64 0#64), .val (.int .w64 20159#64),
           .val (.int .w64 8800#64), .val (.int .w64 64434#64),
           .val (.int .w64 63934#64), .val (.int .w64 21438#64),
           .val (.int .w64 39294#64), .val (.int .w64 64855#64),
           .val (.int .w64 63994#64)],
          sb1 :: roBufs) ∧
      sb1.base = bases 0 ∧ sb1.dq = .full ∧ sb1.len = 32976 ∧ sb1.chunk16 = some f ∧
      sb1.cache16.all (fun p =>
        p.1 = 1696 || p.1 = 1712 || (2128 ≤ p.1 && p.1 < 2480) ||
        (28896 ≤ p.1 && p.1 < 29408 && p.1 ≠ 28912 && p.1 ≠ 28960 && p.1 ≠ 28992 && p.1 ≠ 29008)) = true ∧
      roStackOffs.map (lookupNat sb1.cache16) = (List.range 24).map (fun k => some (ro k)) ∧
      b163PrfDstOffs.map (lookupNat sb1.cache16) =
        [some (f 1999), some (f 2001), some v32032, some v32064,
         some v32336, some (f 2022), some (f 2023), some (f 2024),
         some (f 2025), some (f 2026), some (f 2027), some (f 2028),
         some (f 1966), some (f 1967), some (f 1968), some (f 1969),
         some (f 1970), some (f 1971), some (f 1972), some (f 1973),
         some (f 805),  some (f 806),  some (f 807),  some (f 808),
         some (f 809),  some (f 810),  some (f 811),  some (f 812)] := by
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
/-- `b166`: zero `[12880..13392)` (32 × 16B) and jump to `b167` (`half = 0`).
    Completely parametric in `prfPtr`, `rHatPtr`, `iVal`, `x20` (zero `fin_cases`). -/
private theorem b166_step_split (base x20 : BitVec 64) (f : Nat → BitVec 128)
    (prfOff : Nat) (rHatPtrVal iVal : BitVec 64) :
    let sb0 : SymBuf := { base := base, len := 32976, chunk16 := some f }
    let sargs : List SymVal :=
      [.ptr 0 prfOff, .val (.int .w64 rHatPtrVal),
       .val (.int .w64 411#64), .val (.int .w64 8859#64),
       .ptr 0 12880, .val (.int .w64 x20),
       .val (.int .w64 18426#64), .val (.int .w64 37463#64),
       .val (.int .w64 1017#64), .val (.int .w64 24313#64),
       .ptr 0 33056, .val (.int .w64 55004#64),
       .val (.int .w64 732#64), .val (.int .w64 608#64),
       .val (.int .w64 26675#64), .val (.int .w64 63965#64),
       .val (.int .w64 49373#64), .val (.int .w64 62209#64),
       .val (.int .w64 iVal), .val (.int .w64 20159#64),
       .val (.int .w64 8800#64), .val (.int .w64 64434#64),
       .val (.int .w64 63934#64), .val (.int .w64 21438#64),
       .val (.int .w64 39294#64), .val (.int .w64 64855#64),
       .val (.int .w64 63994#64)]
    let e7 : List SymVal :=
      [.val (.int .w64 0#64), .val (.int .w64 (iVal + 1#64)),
       .val (.int .w64 1#64), .val (.int .w64 0#64), .val (.int .w64 0#64),
       .val (.int .w64 0#64), .val (.v128 0#128)] ++ sargs.reverse
    let e8 : List SymVal := .ptr 0 prfOff :: e7
    stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 166).take 7) sargs.reverse [sb0] =
      some (e7, [sb0]) ∧
    ∃ e166 sb1,
      stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 166).drop 8) e8 [sb0] =
        some (e166, [sb1]) ∧
      sb1.base = base ∧ sb1.dq = .full ∧ sb1.len = 32976 ∧ sb1.chunk16 = some f ∧
      sb1.cache16.all (fun p => 12880 ≤ p.1 && p.1 < 13392) = true ∧
      ([36, 66, 65, 32, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54,
        53, 52, 51, 50, 49, 48, 47, 34, 46, 45, 44, 43, 42, 41, 40].map (symEnvGet e166)) =
        [.val (.int .w64 0#64), .ptr 0 prfOff, .val (.int .w64 rHatPtrVal), .ptr 0 prfOff,
         .val (.int .w64 411#64), .val (.int .w64 8859#64),
         .ptr 0 12880, .val (.int .w64 x20),
         .val (.int .w64 18426#64), .val (.int .w64 37463#64),
         .val (.int .w64 1017#64), .val (.int .w64 24313#64),
         .ptr 0 33056, .val (.int .w64 55004#64),
         .val (.int .w64 732#64), .val (.int .w64 608#64),
         .val (.int .w64 26675#64), .val (.int .w64 63965#64),
         .val (.int .w64 49373#64), .val (.int .w64 62209#64),
         .val (.int .w64 iVal), .val (.int .w64 20159#64),
         .val (.int .w64 (iVal + 1#64)), .val (.int .w64 8800#64),
         .val (.int .w64 64434#64), .val (.int .w64 63934#64),
         .val (.int .w64 21438#64), .val (.int .w64 39294#64),
         .val (.int .w64 64855#64), .val (.int .w64 63994#64)] := by
  exact ⟨rfl, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `b167.take 14`: loads 4×16B at `28896 + 128 * idx + 64 * half` and runs `LD4.16B`. -/
private theorem rHalf_pre14 (base spillBase : BitVec 64) (f : Nat → BitVec 128)
    (off256Val prfPtrVal rHatPtrVal : SymVal)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : SymVal)
    (idx : Fin 4) (half : Fin 2) :
    let inOff := 28896 + 128 * idx.val + 64 * half.val
    let inCh := 1806 + 8 * idx.val + 4 * half.val
    let sb0 : SymBuf := { base := base, len := 32976, chunk16 := some f }
    let sb1 : SymBuf := { base := spillBase, len := 8 }
    let sargs : List SymVal :=
      [off256Val, prfPtrVal, rHatPtrVal, .ptr 0 inOff,
       c0, c1, .ptr 0 12880, c2, c3, c4, c5, c6, .ptr 1 72,
       c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23]
    let w0 := f inCh
    let w1 := f (inCh + 1)
    let w2 := f (inCh + 2)
    let w3 := f (inCh + 3)
    stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 167).take 14) sargs.reverse [sb0, sb1] =
      some (
        [.val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b ⟨3, by decide⟩ w0 w1 w2 w3)),
         .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b ⟨2, by decide⟩ w0 w1 w2 w3)),
         .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b ⟨1, by decide⟩ w0 w1 w2 w3)),
         .val (.v128 (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b ⟨0, by decide⟩ w0 w1 w2 w3)),
         .val (.v128 w3), .ptr 0 (inOff + 48), .val (.int .w64 48#64),
         .val (.v128 w2), .ptr 0 (inOff + 32), .val (.int .w64 32#64),
         .val (.v128 w1), .ptr 0 (inOff + 16), .val (.int .w64 16#64),
         .val (.v128 w0)] ++ sargs.reverse,
        [sb0, sb1]) := by
  fin_cases idx <;> fin_cases half <;> rfl

private def rCbd2PartAFromB167 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let s2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s v6 v2
  let s3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s v0 v1
  (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp1_8h v7 v9,
   LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp2_8h v7 v9,
   LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn2_8h
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h v5 v4) v3 v8,
   LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp1_8h s2 s3,
   LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp2_8h s2 s3,
   LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn2_8h
     (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h v6 v2) v0 v1)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
/-- `b167.drop 14`: spills `rHatPtrVal` to `buf 1` offset `0`, runs CBD2 Part A pre-subtraction,
    and hands 10 intermediate vectors to `b168` whose `rCbd2PartAFromB167` equals `hwCbd2PartA bs64`. -/
private theorem rHalf_b167_post (base spillBase : BitVec 64) (f : Nat → BitVec 128)
    (off256Val prfPtrVal : SymVal) (rHatPtrVal : BitVec 64) (inOff : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : SymVal)
    (bs64 : List (BitVec 8)) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : SymVal) :
    let w0 := word128OfBytesLE bs64 0
    let w1 := word128OfBytesLE bs64 16
    let w2 := word128OfBytesLE bs64 32
    let w3 := word128OfBytesLE bs64 48
    let ld0 := AsmCore.simdDeinterleaveReg true 0#2 4 0 w0 w1 w2 w3
    let ld1 := AsmCore.simdDeinterleaveReg true 0#2 4 1 w0 w1 w2 w3
    let ld2 := AsmCore.simdDeinterleaveReg true 0#2 4 2 w0 w1 w2 w3
    let ld3 := AsmCore.simdDeinterleaveReg true 0#2 4 3 w0 w1 w2 w3
    let sb0 : SymBuf := { base := base, len := 32976, chunk16 := some (chunkWithOv f cbd2CstChunk) }
    let sb1 : SymBuf := { base := spillBase, len := 8 }
    let sargs : List SymVal :=
      [off256Val, prfPtrVal, .val (.int .w64 rHatPtrVal), .ptr 0 inOff,
       c0, c1, .ptr 0 12880, c2, c3, c4, c5, c6, .ptr 1 72,
       c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23]
    let e14 : List SymVal :=
      [.val (.v128 ld3), .val (.v128 ld2), .val (.v128 ld1), .val (.v128 ld0),
       d9, d8, d7, d6, d5, d4, d3, d2, d1, d0] ++ sargs.reverse
    ∃ e167 sb1' v0 v1 v2 v3 v4 v5 v6 v7 v8 v9,
      stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 167).drop 14) e14 [sb0, sb1] =
        some (e167, [sb0, sb1']) ∧
      sb1' = { base := spillBase, len := 8, cache8 := [(0, rHatPtrVal)] } ∧
      ([113, 112, 67, 56, 68, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 3,
        99, 98, 7, 8, 5, 12, 6, 2, 0, 10, 4, 1,
        97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84].map (symEnvGet e167)) =
        [off256Val, prfPtrVal, .ptr 0 2032, .ptr 0 2000, .ptr 0 (inOff + 64),
         c0, c1, .ptr 0 12880, c2, c3, c4, c5, c6, .ptr 1 72, c7, .val (.v128 v0),
         c8, c9, .val (.v128 v1), .val (.v128 v2), .val (.v128 v3), .val (.v128 v4),
         .val (.v128 v5), .val (.v128 v6), .val (.v128 v7), .val (.v128 v8),
         .val (.v128 15577128263718858478524816087515139#128), .val (.v128 v9),
         c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23] ∧
      rCbd2PartAFromB167 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 =
        Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64 := by
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl⟩

/-- Combined `b168..b172` symbolic runner for `r[i]` CBD2 Part B (`half : Fin 2`, 0 `idx` dependence). -/
private def rHalfPartBStep (base spillBase : BitVec 64) (f : Nat → BitVec 128)
    (prfPtrVal : SymVal) (rHatPtrVal : BitVec 64) (nextInPtrVal : SymVal)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : SymVal)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 128) (half : Fin 2) :
    Option (List SymVal × List SymBuf) :=
  let sb0 : SymBuf := { base := base, len := 32976, chunk16 := some (chunkWithOv f cbd2CstChunk) }
  let sb1 : SymBuf := { base := spillBase, len := 8, cache8 := [(0, rHatPtrVal)] }
  let sargs168 : List SymVal :=
    [.val (.int .w64 (BitVec.ofNat 64 (256 * half.val))), prfPtrVal,
     .ptr 0 2032, .ptr 0 2000, nextInPtrVal,
     c0, c1, .ptr 0 12880, c2, c3, c4, c5, c6, .ptr 1 72, c7, .val (.v128 v0),
     c8, c9, .val (.v128 v1), .val (.v128 v2), .val (.v128 v3), .val (.v128 v4),
     .val (.v128 v5), .val (.v128 v6), .val (.v128 v7), .val (.v128 v8),
     .val (.v128 15577128263718858478524816087515139#128), .val (.v128 v9),
     c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23]
  match runBrChainForced mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 4 168 sargs168 [sb0, sb1] with
  | some (172, sargs172, bufs172) =>
    strictSymValList sargs172.reverse fun senv172 =>
      stepMlKemOpsFast (fun _ => none) byteAllocaMap (blkOps 172) senv172 bufs172
  | _ => none

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem rHalf_partB_0 (base spillBase : BitVec 64) (f : Nat → BitVec 128)
    (prfOff : Nat) (rHatPtrVal : BitVec 64) (nextInOff : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : Val)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 128) :
    ∃ e172 sbOut sb1Out,
      rHalfPartBStep base spillBase f (.ptr 0 prfOff) rHatPtrVal (.ptr 0 nextInOff)
        (.val c0) (.val c1) (.val c2) (.val c3) (.val c4) (.val c5) (.val c6) (.val c7)
        (.val c8) (.val c9) (.val c10) (.val c11) (.val c12) (.val c13) (.val c14) (.val c15)
        (.val c16) (.val c17) (.val c18) (.val c19) (.val c20) (.val c21) (.val c22) (.val c23)
        v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 0 = some (e172, [sbOut, sb1Out]) ∧
      sbOut.base = base ∧ sbOut.dq = .full ∧ sbOut.len = 32976 ∧
      sbOut.chunk16 = some (chunkWithOv f cbd2CstChunk) ∧
      sb1Out.base = spillBase ∧ sb1Out.dq = .full ∧ sb1Out.len = 8 ∧
      e2CacheKeysOk 0 sbOut = true ∧
      cbd2Out16 sbOut 12880 =
        ((List.finRange 16).map fun m =>
          let (lo0, hi0, ah0, lo1, hi1, ah1) := rCbd2PartAFromB167 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
          some (Decaps768ReencNoiseCbdPure.hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m)) ∧
      symEnvGet e172 0 = .val (.bool true) ∧
      ([87, 86, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 69, 68,
        55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42].map (symEnvGet e172)) =
        [.val (.int .w64 256#64), .ptr 0 prfOff, .val (.int .w64 rHatPtrVal), .ptr 0 nextInOff,
         .val c0, .val c1, .ptr 0 12880, .val c2, .val c3, .val c4, .val c5, .val c6, .ptr 1 72,
         .val c7, .val c8, .val c9, .val c10, .val c11, .val c12, .val c13, .val c14, .val c15,
         .val c16, .val c17, .val c18, .val c19, .val c20, .val c21, .val c22, .val c23] := by
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  conv_lhs =>
    dsimp +decide only [cbd2Out16, lookupNat, List.finRange, List.range, List.range.loop, List.map,
      Bool.false_eq_true, ↓reduceIte]
    simp only [BitVec.or_self]
  conv_rhs =>
    dsimp only [List.finRange, List.range, List.range.loop, List.map,
      rCbd2PartAFromB167, Decaps768ReencNoiseCbdPure.hwCbd2PartB,
      Decaps768ReencNoiseCbdPure.hwCbd2Row, Decaps768ReencNoiseCbdPure.hwTranspose8x8]
  rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 4096 in
private theorem rHalf_partB_1 (base spillBase : BitVec 64) (f : Nat → BitVec 128)
    (prfOff : Nat) (rHatPtrVal : BitVec 64) (nextInOff : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : Val)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 128) :
    ∃ e172 sbOut sb1Out,
      rHalfPartBStep base spillBase f (.ptr 0 prfOff) rHatPtrVal (.ptr 0 nextInOff)
        (.val c0) (.val c1) (.val c2) (.val c3) (.val c4) (.val c5) (.val c6) (.val c7)
        (.val c8) (.val c9) (.val c10) (.val c11) (.val c12) (.val c13) (.val c14) (.val c15)
        (.val c16) (.val c17) (.val c18) (.val c19) (.val c20) (.val c21) (.val c22) (.val c23)
        v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 1 = some (e172, [sbOut, sb1Out]) ∧
      sbOut.base = base ∧ sbOut.dq = .full ∧ sbOut.len = 32976 ∧
      sbOut.chunk16 = some (chunkWithOv f cbd2CstChunk) ∧
      sb1Out.base = spillBase ∧ sb1Out.dq = .full ∧ sb1Out.len = 8 ∧
      e2CacheKeysOk 1 sbOut = true ∧
      cbd2Out16 sbOut 13136 =
        ((List.finRange 16).map fun m =>
          let (lo0, hi0, ah0, lo1, hi1, ah1) := rCbd2PartAFromB167 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
          some (Decaps768ReencNoiseCbdPure.hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m)) ∧
      symEnvGet e172 0 = .val (.bool false) ∧
      ([86, 84, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 69, 68,
        55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42].map (symEnvGet e172)) =
        [.ptr 0 prfOff, .val (.int .w64 rHatPtrVal),
         .val c0, .val c1, .ptr 0 12880, .val c2, .val c3, .val c4, .val c5, .val c6, .ptr 1 72,
         .val c7, .val c8, .val c9, .val c10, .val c11, .val c12, .val c13, .val c14, .val c15,
         .val c16, .val c17, .val c18, .val c19, .val c20, .val c21, .val c22, .val c23] := by
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  conv_lhs =>
    dsimp +decide only [cbd2Out16, lookupNat, List.finRange, List.range, List.range.loop, List.map,
      Bool.false_eq_true, ↓reduceIte]
    simp only [BitVec.or_self]
  conv_rhs =>
    dsimp only [List.finRange, List.range, List.range.loop, List.map,
      rCbd2PartAFromB167, Decaps768ReencNoiseCbdPure.hwCbd2PartB,
      Decaps768ReencNoiseCbdPure.hwCbd2Row, Decaps768ReencNoiseCbdPure.hwTranspose8x8]
  rfl

private theorem dup8x16_0400 :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16 =
      5316993114016037027336470557871834112#128 := by decide
private theorem dup8x16_f2ff :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16 =
      323002139300386343124531078118684750591#128 := by decide
private theorem dup8x16_ff55 :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xff55#16 =
      339399662985994394816258201186809020245#128 := by decide
private theorem dup8x16_00ca :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x00ca#16 =
      1048859969757069804220670949892686026#128 := by decide
private theorem dup8x16_00b6 :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0x00b6#16 =
      945012447998944081030505509309251766#128 := by decide
private theorem dup8x16_ff33 :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xff33#16 =
      339223122199005581086834919937817182003#128 := by decide
private theorem dup8x16_ff7e :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xff7e#16 =
      339612550405598552548798040340005060478#128 := by decide

private theorem insertLane64_64_or_self (a b : BitVec 128) :
    ((a ||| a) &&& BitVec.ofNat 128 (2 ^ 64 - 1)) |||
      ((b &&& BitVec.ofNat 128 (2 ^ 64 - 1)) <<< 64) =
    LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64 a 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 b 0) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have hL := congrArg (fun x : BitVec 64 => x.getLsbD (k % 64))
    (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.lane64_simdIns64 a 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 b 0) ⟨k / 64, by omega⟩)
  simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64,
    BitVec.getLsbD_extractLsb', Nat.mod_lt _ (by decide : 0 < 64), decide_true, Bool.true_and] at hL
  have hMod : 64 * (k / 64) + k % 64 = k := Nat.div_add_mod k 64
  rw [hMod] at hL
  dsimp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64]
  rw [hL]
  have hMask : ∀ n < 128, (BitVec.ofNat 128 (2 ^ 64 - 1)).getLsbD n = decide (n < 64) := by
    intro n hn
    rw [BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
    simp [hn]
  simp only [BitVec.or_self, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
    hMask k hk]
  by_cases h64 : k < 64
  · have hDiv : k / 64 = 0 := by omega
    have hKMod : k % 64 = k := Nat.mod_eq_of_lt h64
    simp [hDiv, hKMod, h64]
  · have hDiv : k / 64 = 1 := by omega
    have hKMod : k % 64 = k - 64 := by omega
    have hLt : k - 64 < 64 := by omega
    simp [hDiv, hKMod, h64, hk, hLt]

private theorem b186_step_core_of_envFE (polyBase zetaBase : BitVec 64) (f : Nat → BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 : SymVal)
    (c : Fin 16)
    (fe : NChunkEnv SymVal) (vLo' vHi' : BitVec 128)
    (hFE : stepMlKemOpsEnvFE (fun _ => none) (fun _ => none) (blkOpsFE 186)
      (NChunkEnv.ofArgs
        [.val (.int .w64 (BitVec.ofNat 64 (4 * c.val))), d0, d1, .ptr 0 (16 + 32 * c.val),
         d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10, d11, d12,
         .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)),
         .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
         d13, d14, d15, .val (.int .w64 62209#64), d16, d17, d18, d19, d20, d21, d22, d23, d24, d25])
      [{ base := polyBase, len := 512, chunk16 := some f },
       { base := zetaBase, dq := .discarded, len := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length,
         constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }] =
      some (fe,
        [{ base := polyBase, len := 512, chunk16 := some f,
           cache16 := [(32 * c.val + 16, vHi'), (32 * c.val, vLo')] },
         { base := zetaBase, dq := .discarded, len := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length,
           constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }]))
    (hLo : vLo' = (Decaps768ReencNoiseNttPure.hwFwdLayer4Pair (f (2 * c.val)) (f (2 * c.val + 1))
      (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c.val)).1)
    (hHi : vHi' = (Decaps768ReencNoiseNttPure.hwFwdLayer4Pair (f (2 * c.val)) (f (2 * c.val + 1))
      (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c.val)).2)
    (hCond : nEnvGet fe 0 = .val (.bool (c.val < 15)))
    (hArgs : if c.val < 15 then
        ([29, 73, 72, 1, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59,
          58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43].map (nEnvGet fe)) =
          [.val (.int .w64 (BitVec.ofNat 64 (4 * (c.val + 1)))), d0, d1, .ptr 0 (16 + 32 * (c.val + 1)),
           d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10, d11, d12,
           .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)),
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
           d13, d14, d15, .val (.int .w64 62209#64), d16, d17, d18, d19, d20, d21, d22, d23, d24, d25]
      else
        ([73, 72, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 35, 60, 59,
          57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43].map (nEnvGet fe)) =
          [d0, d1, d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
           d11, d12,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
           d13, d14, d15, .val (.int .w64 62209#64), d16, d17, d18, d19, d20, d21, d22, d23, d24, d25]) :
    let sb0 : SymBuf := { base := polyBase, len := 512, chunk16 := some f }
    let sb1 : SymBuf :=
      { base := zetaBase, dq := .discarded, len := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length,
        constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }
    let sargs : List SymVal :=
      [.val (.int .w64 (BitVec.ofNat 64 (4 * c.val))), d0, d1, .ptr 0 (16 + 32 * c.val),
       d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10, d11, d12,
       .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)),
       .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
       d13, d14, d15, .val (.int .w64 62209#64), d16, d17, d18, d19, d20, d21, d22, d23, d24, d25]
    let pair := Decaps768ReencNoiseNttPure.hwFwdLayer4Pair (f (2 * c.val)) (f (2 * c.val + 1))
      (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c.val)
    ∃ e186 sb0' vLo' vHi',
      stepMlKemOpsFast (fun _ => none) (fun _ => none) (blkOps 186) sargs.reverse [sb0, sb1] =
        some (e186, [sb0', sb1]) ∧
      sb0'.base = polyBase ∧ sb0'.dq = .full ∧ sb0'.len = 512 ∧ sb0'.chunk16 = some f ∧
      sb0'.cache16 = [(32 * c.val + 16, vHi'), (32 * c.val, vLo')] ∧
      vLo' = pair.1 ∧ vHi' = pair.2 ∧
      symEnvGet e186 0 = .val (.bool (c.val < 15)) ∧
      (if c.val < 15 then
        ([29, 73, 72, 1, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59,
          58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43].map (symEnvGet e186)) =
          [.val (.int .w64 (BitVec.ofNat 64 (4 * (c.val + 1)))), d0, d1, .ptr 0 (16 + 32 * (c.val + 1)),
           d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10, d11, d12,
           .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)),
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
           d13, d14, d15, .val (.int .w64 62209#64), d16, d17, d18, d19, d20, d21, d22, d23, d24, d25]
      else
        ([73, 72, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 35, 60, 59,
          57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43].map (symEnvGet e186)) =
          [d0, d1, d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
           d11, d12,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
           d13, d14, d15, .val (.int .w64 62209#64), d16, d17, d18, d19, d20, d21, d22, d23, d24, d25]) := by
  have hB186 : 186 < mlkemV5KyberEnc_l1.blocks.length := by rw [kencBlocks_len]; decide
  rw [blkOpsFE_eq hB186] at hFE
  have hS := stepMlKemOpsEnvFE_sound _ hFE
  rw [NChunkEnv.toList_ofArgs] at hS
  refine ⟨fe.toList, _, vLo', vHi', hS, rfl, rfl, rfl, rfl, rfl, hLo, hHi,
    by rw [← nEnvGet_eq]; exact hCond, ?_⟩
  split_ifs with hLt
  · simp only [hLt, ↓reduceIte] at hArgs; rw [← nEnvGet_map_eq]; exact hArgs
  · simp only [hLt, ↓reduceIte] at hArgs; rw [← nEnvGet_map_eq]; exact hArgs

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
/-- `b186` (FwdNTT stage 4, 16-iter self-loop): operates on a 512B polynomial buffer `buf 0`
    and `zetaAtom` in `buf 1` (100% independent of outer loop index `i : Fin 4`!). -/
private theorem b186_step_core (polyBase zetaBase : BitVec 64) (f : Nat → BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 : SymVal)
    (c : Fin 16) :
    let sb0 : SymBuf := { base := polyBase, len := 512, chunk16 := some f }
    let sb1 : SymBuf :=
      { base := zetaBase, dq := .discarded, len := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length,
        constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }
    let sargs : List SymVal :=
      [.val (.int .w64 (BitVec.ofNat 64 (4 * c.val))), d0, d1, .ptr 0 (16 + 32 * c.val),
       d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10, d11, d12,
       .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)),
       .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
       d13, d14, d15, .val (.int .w64 62209#64), d16, d17, d18, d19, d20, d21, d22, d23, d24, d25]
    let pair := Decaps768ReencNoiseNttPure.hwFwdLayer4Pair (f (2 * c.val)) (f (2 * c.val + 1))
      (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c.val)
    ∃ e186 sb0' vLo' vHi',
      stepMlKemOpsFast (fun _ => none) (fun _ => none) (blkOps 186) sargs.reverse [sb0, sb1] =
        some (e186, [sb0', sb1]) ∧
      sb0'.base = polyBase ∧ sb0'.dq = .full ∧ sb0'.len = 512 ∧ sb0'.chunk16 = some f ∧
      sb0'.cache16 = [(32 * c.val + 16, vHi'), (32 * c.val, vLo')] ∧
      vLo' = pair.1 ∧ vHi' = pair.2 ∧
      symEnvGet e186 0 = .val (.bool (c.val < 15)) ∧
      (if c.val < 15 then
        ([29, 73, 72, 1, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59,
          58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43].map (symEnvGet e186)) =
          [.val (.int .w64 (BitVec.ofNat 64 (4 * (c.val + 1)))), d0, d1, .ptr 0 (16 + 32 * (c.val + 1)),
           d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10, d11, d12,
           .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)),
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
           d13, d14, d15, .val (.int .w64 62209#64), d16, d17, d18, d19, d20, d21, d22, d23, d24, d25]
      else
        ([73, 72, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 35, 60, 59,
          57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43].map (symEnvGet e186)) =
          [d0, d1, d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
           d11, d12,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
           d13, d14, d15, .val (.int .w64 62209#64), d16, d17, d18, d19, d20, d21, d22, d23, d24, d25]) := by
  fin_cases c <;> (
    refine b186_step_core_of_envFE polyBase zetaBase f
      d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 _ _ _ _
      rfl ?_ rfl rfl rfl
    dsimp only [Decaps768ReencNoiseNttPure.hwFwdLayer4Pair, Decaps768ReencNoiseNttPure.hwMontMulFwd8h,
      Decaps768ReencNoiseNttPure.hwZetaTblFwd4]
    exact insertLane64_64_or_self _ _)

private theorem b188_step_core_of_envFE (polyBase zetaBase : BitVec 64) (f : Nat → BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 : SymVal)
    (c : Fin 16) (fe : NChunkEnv SymVal)
    (hFE : stepMlKemOpsEnvFE (fun _ => none) (fun _ => none) (blkOpsFE 188)
      (NChunkEnv.ofArgs
        [.ptr 0 (16 + 32 * c.val), d0, d1, .val (.int .w64 (BitVec.ofNat 64 (8 * c.val))),
         d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10,
         .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
         .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0)),
         d11, d12,
         .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
         d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26])
      [{ base := polyBase, len := 512, chunk16 := some f },
       { base := zetaBase, dq := .discarded, len := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length,
         constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }] =
      some (fe,
        [{ base := polyBase, len := 512, chunk16 := some f,
           cache16 := [(32 * c.val + 16, (Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f (2 * c.val)) (f (2 * c.val + 1))
             (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c.val)).2),
             (32 * c.val, (Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f (2 * c.val)) (f (2 * c.val + 1))
             (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c.val)).1)] },
         { base := zetaBase, dq := .discarded, len := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length,
           constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }]))
    (hCond : nEnvGet fe 0 = .val (.bool (c.val < 15)))
    (hArgs : if c.val < 15 then
        ([1, 72, 71, 28, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57,
          56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41].map (nEnvGet fe)) =
          [.ptr 0 (16 + 32 * (c.val + 1)), d0, d1, .val (.int .w64 (BitVec.ofNat 64 (8 * (c.val + 1)))),
           d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
           .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0)),
           d11, d12,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
           d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]
      else
        ([72, 71, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 57, 56, 54,
          53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41].map (nEnvGet fe)) =
          [d0, d1, d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10, d11, d12,
           d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]) :
    let sb0 : SymBuf := { base := polyBase, len := 512, chunk16 := some f }
    let sb1 : SymBuf :=
      { base := zetaBase, dq := .discarded, len := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length,
        constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }
    let sargs : List SymVal :=
      [.ptr 0 (16 + 32 * c.val), d0, d1, .val (.int .w64 (BitVec.ofNat 64 (8 * c.val))),
       d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10,
       .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
       .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0)),
       d11, d12,
       .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
       d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]
    let pair := Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f (2 * c.val)) (f (2 * c.val + 1))
      (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c.val)
    ∃ e188 sb0',
      stepMlKemOpsFast (fun _ => none) (fun _ => none) (blkOps 188) sargs.reverse [sb0, sb1] =
        some (e188, [sb0', sb1]) ∧
      sb0'.base = polyBase ∧ sb0'.dq = .full ∧ sb0'.len = 512 ∧ sb0'.chunk16 = some f ∧
      sb0'.cache16 = [(32 * c.val + 16, pair.2), (32 * c.val, pair.1)] ∧
      symEnvGet e188 0 = .val (.bool (c.val < 15)) ∧
      (if c.val < 15 then
        ([1, 72, 71, 28, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57,
          56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41].map (symEnvGet e188)) =
          [.ptr 0 (16 + 32 * (c.val + 1)), d0, d1, .val (.int .w64 (BitVec.ofNat 64 (8 * (c.val + 1)))),
           d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
           .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0)),
           d11, d12,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
           d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]
      else
        ([72, 71, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 57, 56, 54,
          53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41].map (symEnvGet e188)) =
          [d0, d1, d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10, d11, d12,
           d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]) := by
  have hB188 : 188 < mlkemV5KyberEnc_l1.blocks.length := by rw [kencBlocks_len]; decide
  rw [blkOpsFE_eq hB188] at hFE
  have hS := stepMlKemOpsEnvFE_sound _ hFE
  rw [NChunkEnv.toList_ofArgs] at hS
  refine ⟨fe.toList, _, hS, rfl, rfl, rfl, rfl, rfl,
    by rw [← nEnvGet_eq]; exact hCond, ?_⟩
  split_ifs with hLt
  · simp only [hLt, ↓reduceIte] at hArgs; rw [← nEnvGet_map_eq]; exact hArgs
  · simp only [hLt, ↓reduceIte] at hArgs; rw [← nEnvGet_map_eq]; exact hArgs

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
/-- `b188` (FwdNTT stage 2, 16-iter self-loop): operates on a 512B polynomial buffer `buf 0`
    and `zetaAtom` in `buf 1` (100% independent of outer loop index `i : Fin 4`!). -/
private theorem b188_step_core (polyBase zetaBase : BitVec 64) (f : Nat → BitVec 128)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 : SymVal)
    (c : Fin 16) :
    let sb0 : SymBuf := { base := polyBase, len := 512, chunk16 := some f }
    let sb1 : SymBuf :=
      { base := zetaBase, dq := .discarded, len := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length,
        constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }
    let sargs : List SymVal :=
      [.ptr 0 (16 + 32 * c.val), d0, d1, .val (.int .w64 (BitVec.ofNat 64 (8 * c.val))),
       d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10,
       .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
       .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0)),
       d11, d12,
       .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
       d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]
    let pair := Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f (2 * c.val)) (f (2 * c.val + 1))
      (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c.val)
    ∃ e188 sb0',
      stepMlKemOpsFast (fun _ => none) (fun _ => none) (blkOps 188) sargs.reverse [sb0, sb1] =
        some (e188, [sb0', sb1]) ∧
      sb0'.base = polyBase ∧ sb0'.dq = .full ∧ sb0'.len = 512 ∧ sb0'.chunk16 = some f ∧
      sb0'.cache16 = [(32 * c.val + 16, pair.2), (32 * c.val, pair.1)] ∧
      symEnvGet e188 0 = .val (.bool (c.val < 15)) ∧
      (if c.val < 15 then
        ([1, 72, 71, 28, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57,
          56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41].map (symEnvGet e188)) =
          [.ptr 0 (16 + 32 * (c.val + 1)), d0, d1, .val (.int .w64 (BitVec.ofNat 64 (8 * (c.val + 1)))),
           d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
           .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0)),
           d11, d12,
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
           d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]
      else
        ([72, 71, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 57, 56, 54,
          53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41].map (symEnvGet e188)) =
          [d0, d1, d2, d3, d4, .ptr 1 0, d5, d6, d7, d8, d9, d10, d11, d12,
           d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26]) := by
  fin_cases c <;> exact b188_step_core_of_envFE polyBase zetaBase f
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 _ _
    rfl rfl rfl

/-- Combined `b189..b191` symbolic runner (Barrett reduction on a 512B polynomial buffer `buf 0`). -/
private def b189To191Step (polyBase prfPtrVal rHatPtrVal : BitVec 64) (f : Nat → BitVec 128)
    (d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d21 d22 d23 d24 d25 d26 d27 : SymVal)
    (idxNext : BitVec 64) : Option (List SymVal × List SymBuf) :=
  let sb0 : SymBuf := { base := polyBase, len := 512, chunk16 := some f }
  let sargs189 : List SymVal :=
    [.val (.int .w64 prfPtrVal), .val (.int .w64 rHatPtrVal),
     d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
     .ptr 0 0, .val (.int .w64 20159#64), .val (.int .w64 idxNext),
     d21, d22, d23, d24, d25, d26, d27]
  match runBrChainForced mlkemV5KyberEnc_l1 (fun _ => none) (fun _ => none) 2 189 sargs189 [sb0] with
  | some (191, sargs191, bufs191) =>
    strictSymValList sargs191.reverse fun senv191 =>
      stepMlKemOpsFast (fun _ => none) (fun _ => none) (blkOps 191) senv191 bufs191
  | _ => none

set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
private theorem b189_to_b191_step_core (polyBase prfPtrVal rHatPtrVal : BitVec 64) (f : Nat → BitVec 128)
    (d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d21 d22 d23 d24 d25 d26 d27 : Val)
    (idxNext : BitVec 64) :
    ∃ e191 sb0',
      b189To191Step polyBase prfPtrVal rHatPtrVal f
        (.val d2) (.val d3) (.val d4) (.val d5) (.val d6) (.val d7) (.val d8) (.val d9)
        (.val d10) (.val d11) (.val d12) (.val d13) (.val d14) (.val d15) (.val d16) (.val d17)
        (.val d21) (.val d22) (.val d23) (.val d24) (.val d25) (.val d26) (.val d27) idxNext =
        some (e191, [sb0']) ∧
      sb0'.base = polyBase ∧ sb0'.dq = .full ∧ sb0'.len = 512 ∧ sb0'.chunk16 = some f ∧
      copyOut32 sb0' 0 =
        ((List.finRange 32).map fun k =>
          some ((Decaps768InvNttPure.hwStage8Barrett (Decaps768InvNttPure.Vec32.ofFn (fun j : Fin 32 => f j.val))).get k)) ∧
      symEnvGet e191 0 = .val (.bool (!(idxNext - 4#64 == 0#64))) ∧
      ([102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 90, 86, 85,
        69, 68, 67, 66, 1, 64, 62, 61, 60, 59, 58, 57, 56].map (symEnvGet e191)) =
        [.val (.int .w64 (prfPtrVal + 128#64)), .val (.int .w64 (rHatPtrVal + 512#64)),
         .val d2, .val d3, .val d4, .val d5, .val d6, .val d7, .val d8, .val d9,
         .val d10, .val d11, .val d12, .val d13, .val d14, .val d15, .val d16, .val d17,
         .val (.int .w64 (0#64 ||| idxNext)), .val (.int .w64 20159#64),
         .val d21, .val d22, .val d23, .val d24, .val d25, .val d26, .val d27] ∧
      ([97, 92].map (symEnvGet e191)) = [.val d5, .val d10] := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  conv_rhs =>
    dsimp only [List.finRange, List.range, List.range.loop, List.map,
      Decaps768InvNttPure.hwStage8Barrett, Decaps768InvNttPure.hwBarrett8h,
      Decaps768InvNttPure.Vec32.ofFn, Decaps768InvNttPure.Vec32.get]
    simp only [dup8x16_0400, dup8x16_f2ff]
  rfl

set_option maxRecDepth 4096 in
/-- `b187` (7 ops): loads `off3e0` from `ab 0 + 1696` and enters `b188`. -/
private theorem b187_step_core (base : BitVec 64) (f : Nat → BitVec 128)
    (rHatPtrVal : BitVec 64)
    (d0 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 : SymVal) :
    let sb0 : SymBuf := { base := base, len := 24768, chunk16 := some (chunkWithOv f cbd2CstChunk) }
    let sargs187 : List SymVal :=
      [d0, .val (.int .w64 rHatPtrVal),
       d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
       d20, d21, d22, d23, d24, d25, d26, d27, d28, d29]
    MlKemV5BufSim.runBrChain mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 1 187 sargs187 [sb0] =
      some (188,
        [.val (.int .w64 (0#64 ||| rHatPtrVal)), d0, .val (.int .w64 rHatPtrVal), .val (.int .w64 0#64),
         d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12,
         .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0)),
         d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29],
        [sb0]) := rfl

private theorem bufFuncMReaches_pure_add_w64
    {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {m : BufMem} {v0 v1 : VarId} {rest : List PromotedOp}
    {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    {Q : α → BufMem → Prop} {x y : BitVec 64}
    (h0 : envGet env v0 = .int .w64 x)
    (h1 : envGet env v1 = .int .w64 y)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (.int .w64 (x + y) :: env) regs k)
      Q arm64BufRawSem) :
    BufFuncMReaches m
      (evalPromotedOps symAddr ab tls (.orig (.pure (.bin .add .w64) [v0, v1]) :: rest) env regs k)
      Q arm64BufRawSem := by
  have hEval : evalCorePureOp symAddr ab tls (.bin .add .w64) (envGetList env [v0, v1]) =
      .int .w64 (x + y) := by
    simp only [envGetList, List.map, h0, h1]
    rfl
  simpa only [evalPromotedOps, hEval] using hCont

/-- Two-piece symbolic runner for `b173..b185` (FwdNTT stages 1..5), splitting at `b178[30]`
    (`allocaAddr 0 24576 + 192 + (iVal <<< 9)` → `.ptr 1 0`) so the entire 13-block NTT core
    is 100% independent of `i : Fin 4`! -/
private def fwd1To5Step (base polyBase rHatPtrVal iVal : BitVec 64) (f : Nat → BitVec 128)
    (d0 d5 d10 d19 d20 : SymVal) :
    Option (List SymVal × List SymBuf × List SymVal × List SymBuf) :=
  let sb0 : SymBuf := { base := base, len := 24768, chunk16 := some (chunkWithOv f cbd2CstChunk) }
  let sb1 : SymBuf := { base := polyBase, len := 512 }
  let sargs173 : List SymVal :=
    [d0, .val (.int .w64 rHatPtrVal),
     .val (.int .w64 411#64), .val (.int .w64 8859#64),
     .ptr 0 12880, d5,
     .val (.int .w64 18426#64), .val (.int .w64 37463#64),
     .val (.int .w64 1017#64), .val (.int .w64 24313#64),
     d10, .val (.int .w64 55004#64),
     .val (.int .w64 732#64), .val (.int .w64 608#64),
     .val (.int .w64 26675#64), .val (.int .w64 63965#64),
     .val (.int .w64 49373#64), .val (.int .w64 62209#64),
     .val (.int .w64 iVal), d19, d20,
     .val (.int .w64 8800#64), .val (.int .w64 64434#64),
     .val (.int .w64 63934#64), .val (.int .w64 21438#64),
     .val (.int .w64 39294#64), .val (.int .w64 64855#64),
     .val (.int .w64 63994#64)]
  match runBrChainForced mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 5 173 sargs173 [sb0, sb1] with
  | some (178, sargs178, bufs178) =>
    strictSymValList sargs178.reverse fun senv178 =>
    match stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 178).take 30) senv178 bufs178 with
    | some (e178a, bufs178a) =>
      match stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 178).drop 31) (.ptr 1 0 :: e178a) bufs178a with
      | some (e178b, bufs178b) =>
        let sargs179 :=
          [136, 135, 134, 5, 132, 131, 130, 129, 128, 127, 126, 125, 124, 122, 7,
           119, 118, 117, 44, 35, 64, 113, 36, 16, 109, 108, 75, 107, 106, 105,
           1, 50, 12, 17, 100, 99, 98, 97, 9, 2, 8, 0, 18, 19, 89, 88, 87, 86,
           47, 84, 83, 82, 81, 80, 79, 78, 77, 76].map (symEnvGet e178b)
        match runBrChainForced mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 7 179 sargs179 bufs178b with
        | some (186, sargs186, bufs186) => some (e178a, bufs178a, sargs186, bufs186)
        | _ => none
      | none => none
    | none => none
  | _ => none

set_option maxHeartbeats 800000 in
set_option maxRecDepth 8192 in
private theorem fwd1To5_step_core (base polyBase rHatPtrVal iVal : BitVec 64) (f : Nat → BitVec 128)
    (d0 d5 d10 d19 d20 : Val) :
    ∃ e178a bufs178a sb0f sb1f,
      fwd1To5Step base polyBase rHatPtrVal iVal f (.val d0) (.val d5) (.val d10) (.val d19) (.val d20) =
        some (e178a, bufs178a,
          [.val (.int .w64 0#64), .val d0, .val (.int .w64 rHatPtrVal), .val (.int .w64 (0#64 ||| rHatPtrVal)),
           .val (.int .w64 411#64), .val (.int .w64 8859#64),
           .ptr 0 12880, .val d5,
           .val (.int .w64 18426#64), .val (.int .w64 37463#64),
           .val (.int .w64 1017#64), .val (.int .w64 24313#64),
           .val d10, .val (.int .w64 55004#64),
           .val (.int .w64 732#64), .val (.int .w64 608#64),
           .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)),
           .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
           .val (.int .w64 26675#64), .val (.int .w64 63965#64),
           .val (.int .w64 49373#64), .val (.int .w64 62209#64),
           .ptr 1 0, .val d19, .val d20,
           .val (.int .w64 8800#64), .val (.int .w64 64434#64),
           .val (.int .w64 63934#64), .val (.int .w64 21438#64),
           .val (.int .w64 39294#64), .val (.int .w64 64855#64),
           .val (.int .w64 63994#64)],
          [sb0f, sb1f]) ∧
      symEnvGet e178a 4 = .ptr 0 24768 ∧
      symEnvGet e178a 0 = .val (.int .w64 (iVal <<< (9#64).toNat)) ∧
      sb0f.base = base ∧ sb0f.dq = .full ∧ sb0f.len = 24768 ∧
      sb0f.chunk16 = some (chunkWithOv f cbd2CstChunk) ∧
      sb0f.cache16.all (fun p => 1728 ≤ p.1 && p.1 < 2128) = true ∧
      sb1f.base = polyBase ∧ sb1f.dq = .full ∧ sb1f.len = 512 ∧
      copyOut32 sb1f 0 =
        ((List.finRange 32).map fun k =>
          some (Decaps768ReencNoiseNttPure.hwFwdStages1To5Vecs (fun j : Fin 32 => f (805 + j.val)) k)) := by
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  conv_rhs =>
    dsimp +decide only [List.finRange, List.range, List.range.loop, List.map,
      Decaps768ReencNoiseNttPure.hwFwdStages1To5Vecs,
      Decaps768ReencNoiseNttPure.hwFwdStage1, Decaps768ReencNoiseNttPure.hwFwdStage2,
      Decaps768ReencNoiseNttPure.hwFwdStage3, Decaps768ReencNoiseNttPure.hwFwdStage4,
      Decaps768ReencNoiseNttPure.hwFwdStage5, Decaps768InvNttPure.hwMontMulTwisted8h,
      Decaps768InvNttPure.hwMontZeta, Decaps768InvNttPure.hwMontZetaTw,
      Decaps768InvNttPure.Vec32.ofFn, Decaps768InvNttPure.Vec32.get]
    simp only [dup8x16_ff55, dup8x16_00ca, dup8x16_00b6, dup8x16_ff33, dup8x16_ff7e]
  rfl

private theorem symVal_eval_val (bases : Nat → BitVec 64) (v : Val) :
    (SymVal.val v).eval bases = v := rfl

private theorem symVal_eval_ptr (bases : Nat → BitVec 64) (i off : Nat) :
    (SymVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  cases off <;> simp [SymVal.eval]

private theorem symVal_eval_ptr0 (bases : Nat → BitVec 64) (i : Nat) :
    (SymVal.ptr i 0).eval bases = .int .w64 (bases i) := rfl

private theorem symVal_eval_ptrPage0 (bases : Nat → BitVec 64) (i : Nat) :
    (SymVal.ptrPage i 0).eval bases = .int .w64 (bases i &&& 0xfffffffffffff000#64) := by
  simp [SymVal.eval]

private theorem bases_pair (sb0 sb1 : SymBuf) (b0 b1 : BitVec 64)
    (h0 : sb0.base = b0) (h1 : sb1.base = b1) :
    ∀ (i : Nat) (sb : SymBuf), ([sb0, sb1] : List SymBuf)[i]? = some sb →
      sb.base = (fun j => if j = 0 then b0 else b1) i := by
  intro i sb h
  cases i with
  | zero => simp only [List.getElem?_cons_zero] at h; cases h; exact h0
  | succ i' =>
    cases i' with
    | zero => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at h; cases h; exact h1
    | succ _ => simp at h

private theorem interpBufMem_cons_eq (a : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8))
    (rest : BufMem) :
    interpBufMem arm64V4Arch.logic (.init a dq bs :: rest) =
      (ptsTo a dq bs ∗ interpBufMem arm64V4Arch.logic rest) := rfl

private theorem interpBufMem_nil_eq :
    interpBufMem arm64V4Arch.logic [] = AtomSep.emp := rfl

private theorem symBuf_matches_const (base : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8))
    (hLen : bs.length ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, dq := dq, len := bs.length, constBytes := some bs }
      (.init base dq bs) := by
  refine ⟨bs, rfl, rfl, hLen, ?_, ?_, ?_, ?_⟩
  · intro cb h; cases h; rfl
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h

private theorem symBuf_matches_empty (base : BitVec 64) (dq : AtomSep.Dfrac) (bs : List (BitVec 8))
    (hLen : bs.length ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, dq := dq, len := bs.length } (.init base dq bs) := by
  refine ⟨bs, rfl, rfl, hLen, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h

set_option maxRecDepth 4096 in
private theorem zetaAtom_bytes_le :
    lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length ≤ 2 ^ 64 := by decide

private theorem ptsTo_split_32976_8_8_nb {base : BitVec 64} {bs : List (BitVec 8)}
    (hLen : bs.length = 32992) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take 32976) ∗
        (ptsTo (base + 32976#64) .full ((bs.drop 32976).take 8) ∗
         ptsTo (base + 32984#64) .full (bs.drop 32984))) := by
  have h1 : bs = bs.take 32976 ++ bs.drop 32976 := (List.take_append_drop 32976 bs).symm
  have h2 : bs.drop 32976 = (bs.drop 32976).take 8 ++ bs.drop 32984 := by
    have := (List.take_append_drop 8 (bs.drop 32976)).symm
    rwa [List.drop_drop] at this
  have hL1 : (bs.take 32976).length = 32976 := by simp [hLen]
  have hL2 : ((bs.drop 32976).take 8).length = 8 := by simp [hLen]
  have hL3 : (bs.drop 32984).length = 8 := by simp [hLen]
  have hL23 : (bs.drop 32976).length = 16 := by simp [hLen]
  conv_lhs => rw [h1]
  rw [ptsTo_append (by rw [hL1, hL23]; decide), hL1]
  conv_lhs => rw [h2]
  rw [ptsTo_append (by rw [hL2, hL3]; decide), hL2, BitVec.add_assoc]
  rfl

private theorem ptsTo_split_4slice {base : BitVec 64} {bs : List (BitVec 8)}
    (off : Nat) (hLen : bs.length = 32992) (hOff : 24768 ≤ off ∧ off + 512 ≤ 32992) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take 24768) ∗
        ptsTo (base + 24768#64) .full ((bs.drop 24768).take (off - 24768)) ∗
        ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take 512) ∗
        ptsTo (base + BitVec.ofNat 64 (off + 512)) .full (bs.drop (off + 512))) := by
  have hA : bs = bs.take 24768 ++ bs.drop 24768 := (List.take_append_drop 24768 bs).symm
  have hB : bs.drop 24768 = (bs.drop 24768).take (off - 24768) ++ bs.drop off := by
    have := (List.take_append_drop (off - 24768) (bs.drop 24768)).symm
    rw [List.drop_drop, show 24768 + (off - 24768) = off by omega] at this
    exact this
  have hC : bs.drop off = (bs.drop off).take 512 ++ bs.drop (off + 512) := by
    have := (List.take_append_drop 512 (bs.drop off)).symm
    rwa [List.drop_drop] at this
  have hLA : (bs.take 24768).length = 24768 := by simp [hLen]
  have hLB : ((bs.drop 24768).take (off - 24768)).length = off - 24768 := by simp [hLen]; omega
  have hLC : ((bs.drop off).take 512).length = 512 := by simp [hLen]; omega
  have hAdd1 : base + 24768#64 + BitVec.ofNat 64 (off - 24768) = base + BitVec.ofNat 64 off := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24768 + (off - 24768) = off by omega]
  have hAdd2 : base + BitVec.ofNat 64 off + 512#64 = base + BitVec.ofNat 64 (off + 512) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  conv_lhs => rw [hA]
  rw [ptsTo_append (by simp [hLen]), hLA]
  conv_lhs => rw [hB]
  rw [ptsTo_append (by simp [hLen]; omega), hLB, hAdd1]
  conv_lhs => rw [hC]
  rw [ptsTo_append (by simp [hLen]; omega), hLC, hAdd2]

/-- `b186` 16-iteration loop (`c = 0..15`): applies `hwFwdLayer4Pair` to each pair of 16B chunks
    of the 512B polynomial buffer at `polyBase` and exits to `b187`. -/
private theorem b186_loop_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls polyBase zetaBase : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 : Val}
    (rem : Nat) (hRem : 1 ≤ rem ∧ rem ≤ 16)
    {poly : List (BitVec 8)} (hPolyLen : poly.length = 512)
    (inVecs : Fin 32 → BitVec 128)
    (hDone : ∀ (c : Nat) (_hc : c < 16 - rem),
      let p := Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
        (inVecs ⟨2 * c, by omega⟩) (inVecs ⟨2 * c + 1, by omega⟩)
        (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c)
      (poly.drop (32 * c)).take 16 = Val.encodeLE .w128 (.v128 p.1) ∧
      (poly.drop (32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 p.2))
    (hTodo : ∀ (c : Nat) (_hc1 : 16 - rem ≤ c) (_hc2 : c < 16),
      (poly.drop (32 * c)).take 16 = Val.encodeLE .w128 (.v128 (inVecs ⟨2 * c, by omega⟩)) ∧
      (poly.drop (32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 (inVecs ⟨2 * c + 1, by omega⟩)))
    (hNext : ∀ polyOut : List (BitVec 8),
      polyOut.length = 512 →
      (∀ (c : Nat) (hc : c < 16),
        let p := Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
          (inVecs ⟨2 * c, by omega⟩) (inVecs ⟨2 * c + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c)
        (polyOut.drop (32 * c)).take 16 = Val.encodeLE .w128 (.v128 p.1) ∧
        (polyOut.drop (32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 p.2)) →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 187
        [v0, v1, v2, v3, v4, .int .w64 zetaBase, v5, v6, v7, v8, v9, v10,
         .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
         v11, v12,
         .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
         v13, v14, v15, .int .w64 62209#64, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25]
        rs [.init polyBase .full polyOut,
            .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes]
        arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 186
      [.int .w64 (BitVec.ofNat 64 (4 * (16 - rem))), v0, v1,
       .int .w64 (polyBase + BitVec.ofNat 64 (16 + 32 * (16 - rem))),
       v2, v3, v4, .int .w64 zetaBase, v5, v6, v7, v8, v9, v10, v11, v12,
       .v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0),
       .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
       v13, v14, v15, .int .w64 62209#64, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25]
      rs [.init polyBase .full poly,
          .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes]
      arm64BufRawSem := by
  induction rem generalizing poly with
  | zero => omega
  | succ rem' ih =>
    let c : Fin 16 := ⟨16 - (rem' + 1), by omega⟩
    have hcVal : c.val = 16 - (rem' + 1) := rfl
    let f : Nat → BitVec 128 := fun k => word128OfBytesLE poly (16 * k)
    let bases : Nat → BitVec 64 := fun i => if i = 0 then polyBase else zetaBase
    let sb0 : SymBuf := { base := polyBase, len := 512, chunk16 := some f }
    let sb1 : SymBuf :=
      { base := zetaBase, dq := .discarded, len := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length,
        constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }
    have hMatch0 : SymBufsMatch [sb0, sb1]
        [.init polyBase .full poly,
         .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] := by
      refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil)
      · have hInit := symBuf_matches_init_chunk16 (base := polyBase) (bs := poly) (f := f)
          (by omega) (fun k hk => by
            simpa [Val.encodeLE, f] using (leBytes128_word128_slice (bs := poly) (off := 16 * k) hk).symm)
        simpa [sb0, hPolyLen] using hInit
      · exact symBuf_matches_const zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes zetaAtom_bytes_le
    rcases b186_step_core polyBase zetaBase f
      (.val v0) (.val v1) (.val v2) (.val v3) (.val v4) (.val v5) (.val v6) (.val v7)
      (.val v8) (.val v9) (.val v10) (.val v11) (.val v12) (.val v13) (.val v14) (.val v15)
      (.val v16) (.val v17) (.val v18) (.val v19) (.val v20) (.val v21) (.val v22) (.val v23)
      (.val v24) (.val v25) c with
      ⟨e186, sb0', vLo', vHi', hStep, hB0, hD0, hL0, hCh0, hC0, hVLo, hVHi, hCond, hArgs⟩
    have hBlk : mlkemV5KyberEnc_l1.blocks[186]? = some (mlkemV5KyberEnc_l1.blocks[186]!) := rfl
    have hTerm : (mlkemV5KyberEnc_l1.blocks[186]!).term =
        .condBr 0 186 [29, 73, 72, 1, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59,
          58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43]
          187 [73, 72, 70, 69, 68, 67, 66, 65, 64, 63, 62, 61, 35, 60, 59,
          57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43] := rfl
    have hBases : ∀ (i : Nat) (sb : SymBuf), ([sb0, sb1] : List SymBuf)[i]? = some sb → sb.base = bases i :=
      bases_pair sb0 sb1 polyBase zetaBase rfl rfl
    have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
        sv.eval bases = .int .w64 (symAddr s) := by intro _ _ h; cases h
    have hAlloca : ∀ slot sv, (fun _ : AllocaId => (none : Option SymVal)) slot = some sv →
        sv.eval bases = .int .w64 (ab slot) := by intro _ _ h; cases h
    have hArgsIn :
        ([.val (.int .w64 (BitVec.ofNat 64 (4 * c.val))), .val v0, .val v1, .ptr 0 (16 + 32 * c.val),
          .val v2, .val v3, .val v4, .ptr 1 0, .val v5, .val v6, .val v7, .val v8,
          .val v9, .val v10, .val v11, .val v12,
          .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)),
          .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
          .val v13, .val v14, .val v15, .val (.int .w64 62209#64),
          .val v16, .val v17, .val v18, .val v19, .val v20, .val v21, .val v22, .val v23, .val v24, .val v25] :
          List SymVal).map (SymVal.eval bases) =
        [.int .w64 (BitVec.ofNat 64 (4 * (16 - (rem' + 1)))), v0, v1,
         .int .w64 (polyBase + BitVec.ofNat 64 (16 + 32 * (16 - (rem' + 1)))),
         v2, v3, v4, .int .w64 zetaBase, v5, v6, v7, v8, v9, v10, v11, v12,
         .v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0),
         .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
         v13, v14, v15, .int .w64 62209#64, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25] := by
      simp [SymVal.eval, bases, c]
    rw [← hArgsIn]
    have hCondEval : (symEnvGet e186 0).eval bases = .bool (c.val < 15) := by rw [hCond]; rfl
    refine bufReaches_condBr_of_stepMlKemOpsFast hBlk hTerm hBases hSym hAlloca hStep
      hCondEval hMatch0 ?_
    intro m1 hMatch1
    rcases symBufsMatch_cons_elim hMatch1 with ⟨c0, rest1, rfl, hM0, hRest1⟩
    rcases symBufsMatch_cons_elim hRest1 with ⟨c1, rest2, rfl, hM1, hNil⟩
    have hRest2 : rest2 = [] := symBufsMatch_nil_elim hNil
    subst hRest2
    rcases hM0 with ⟨poly1, hCell0, hPoly1Len, hLenLe0, hConst0, hC16_0, hC8_0, hCh16_0⟩
    have hM0' : sb0'.Matches (.init polyBase .full poly1) :=
      ⟨poly1, by rw [hB0, hD0], hPoly1Len, hLenLe0, hConst0, hC16_0, hC8_0, hCh16_0⟩
    have hZetaCell : c1 = .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes := by
      rcases hM1 with ⟨zbs, hCz, _, _, hCzConst, _, _, _⟩
      have hEqZ := hCzConst _ rfl
      subst hEqZ; exact hCz
    rw [hCell0, hB0, hD0, hZetaCell]
    have hPoly1Len' : poly1.length = 512 := by rw [hPoly1Len, hL0]
    have hInPair := hTodo c.val (by simp only [c]; omega) c.isLt
    have hf0 : f (2 * c.val) = inVecs ⟨2 * c.val, by omega⟩ := by
      have h1 : Val.encodeLE .w128 (.v128 (f (2 * c.val))) = (poly.drop (32 * c.val)).take 16 := by
        have hEq : 16 * (2 * c.val) = 32 * c.val := by omega
        rw [← hEq]; simpa [Val.encodeLE, f] using leBytes128_word128_slice (bs := poly) (off := 16 * (2 * c.val)) (by omega)
      have hEnc := h1.trans hInPair.1
      simp only [Val.encodeLE] at hEnc
      have hW := congrArg (fun l => word128OfBytesLE l 0) hEnc
      simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hW
    have hf1 : f (2 * c.val + 1) = inVecs ⟨2 * c.val + 1, by omega⟩ := by
      have h1 : Val.encodeLE .w128 (.v128 (f (2 * c.val + 1))) = (poly.drop (32 * c.val + 16)).take 16 := by
        have hEq : 16 * (2 * c.val + 1) = 32 * c.val + 16 := by omega
        rw [← hEq]; simpa [Val.encodeLE, f] using leBytes128_word128_slice (bs := poly) (off := 16 * (2 * c.val + 1)) (by omega)
      have hEnc := h1.trans hInPair.2
      simp only [Val.encodeLE] at hEnc
      have hW := congrArg (fun l => word128OfBytesLE l 0) hEnc
      simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hW
    have hCurLo : (poly1.drop (32 * c.val)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
          (inVecs ⟨2 * c.val, by omega⟩) (inVecs ⟨2 * c.val + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c.val)).1) := by
      have hLk : lookupNat sb0'.cache16 (32 * c.val) = some vLo' := by
        rw [hC0]; simp [lookupNat]
      rw [(hM0'.get_cache16 hLk).2.2, hVLo, hf0, hf1]
    have hCurHi : (poly1.drop (32 * c.val + 16)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
          (inVecs ⟨2 * c.val, by omega⟩) (inVecs ⟨2 * c.val + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c.val)).2) := by
      have hLk : lookupNat sb0'.cache16 (32 * c.val + 16) = some vHi' := by
        rw [hC0]; simp [lookupNat]
      rw [(hM0'.get_cache16 hLk).2.2, hVHi, hf0, hf1]
    have hOther : ∀ c' : Nat, c' < 16 → c' ≠ c.val →
        (poly1.drop (32 * c')).take 16 = (poly.drop (32 * c')).take 16 ∧
        (poly1.drop (32 * c' + 16)).take 16 = (poly.drop (32 * c' + 16)).take 16 := by
      intro c' hc' hNe
      constructor
      · refine list_slice_eq_of_getElem? fun j ha hb => ?_
        have hMiss : lookupNat sb0'.cache16 (16 * (j / 16)) = none := by
          rw [hC0]
          simp only [lookupNat, Nat.beq_eq,
            show ¬(32 * c.val + 16 = 16 * (j / 16)) by omega,
            show ¬(32 * c.val = 16 * (j / 16)) by omega, ↓reduceIte]
        exact symBuf_matches_chunk16_byte hM0' hCh0 (by omega) (by rw [hL0]) (fun k _ => rfl)
          (by rw [hL0]; omega) hMiss
      · refine list_slice_eq_of_getElem? fun j ha hb => ?_
        have hMiss : lookupNat sb0'.cache16 (16 * (j / 16)) = none := by
          rw [hC0]
          simp only [lookupNat, Nat.beq_eq,
            show ¬(32 * c.val + 16 = 16 * (j / 16)) by omega,
            show ¬(32 * c.val = 16 * (j / 16)) by omega, ↓reduceIte]
        exact symBuf_matches_chunk16_byte hM0' hCh0 (by omega) (by rw [hL0]) (fun k _ => rfl)
          (by rw [hL0]; omega) hMiss
    have hDoneNext : ∀ (c' : Nat) (_hc' : c' < 16 - rem'),
        let p := Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
          (inVecs ⟨2 * c', by omega⟩) (inVecs ⟨2 * c' + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c')
        (poly1.drop (32 * c')).take 16 = Val.encodeLE .w128 (.v128 p.1) ∧
        (poly1.drop (32 * c' + 16)).take 16 = Val.encodeLE .w128 (.v128 p.2) := by
      intro c' hc'
      by_cases hEq : c' = c.val
      · subst hEq; exact ⟨hCurLo, hCurHi⟩
      · have hO := hOther c' (by omega) hEq
        rw [hO.1, hO.2]; exact hDone c' (by omega)
    by_cases hLt15 : c.val < 15
    · simp only [hLt15, decide_true, ↓reduceIte] at hArgs ⊢
      rw [hArgs]
      have hEqRem : c.val + 1 = 16 - rem' := by omega
      have hNextArgs :
          ([.val (.int .w64 (BitVec.ofNat 64 (4 * (c.val + 1)))), .val v0, .val v1,
            .ptr 0 (16 + 32 * (c.val + 1)), .val v2, .val v3, .val v4, .ptr 1 0,
            .val v5, .val v6, .val v7, .val v8, .val v9, .val v10, .val v11, .val v12,
            .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)),
            .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
            .val v13, .val v14, .val v15, .val (.int .w64 62209#64),
            .val v16, .val v17, .val v18, .val v19, .val v20, .val v21, .val v22, .val v23, .val v24, .val v25] :
            List SymVal).map (SymVal.eval bases) =
          [.int .w64 (BitVec.ofNat 64 (4 * (16 - rem'))), v0, v1,
           .int .w64 (polyBase + BitVec.ofNat 64 (16 + 32 * (16 - rem'))),
           v2, v3, v4, .int .w64 zetaBase, v5, v6, v7, v8, v9, v10, v11, v12,
           .v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0),
           .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
           v13, v14, v15, .int .w64 62209#64, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25] := by
        simp [SymVal.eval, bases, hEqRem]
      rw [hNextArgs]
      refine ih (by omega) hPoly1Len' hDoneNext ?_ hNext
      intro c' hc1 hc2
      have hO := hOther c' hc2 (by omega)
      rw [hO.1, hO.2]; exact hTodo c' (by omega) hc2
    · simp only [hLt15, decide_false, ↓reduceIte] at hArgs ⊢
      rw [hArgs]
      have hRem0 : rem' = 0 := by omega
      have hDoneAll : ∀ (c' : Nat) (_ : c' < 16),
          let p := Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
            (inVecs ⟨2 * c', by omega⟩) (inVecs ⟨2 * c' + 1, by omega⟩)
            (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c')
          (poly1.drop (32 * c')).take 16 = Val.encodeLE .w128 (.v128 p.1) ∧
          (poly1.drop (32 * c' + 16)).take 16 = Val.encodeLE .w128 (.v128 p.2) :=
        fun c' hc' => hDoneNext c' (by omega)
      have hExitArgs :
          ([.val v0, .val v1, .val v2, .val v3, .val v4, .ptr 1 0,
            .val v5, .val v6, .val v7, .val v8, .val v9, .val v10,
            .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
            .val v11, .val v12,
            .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
            .val v13, .val v14, .val v15, .val (.int .w64 62209#64),
            .val v16, .val v17, .val v18, .val v19, .val v20, .val v21, .val v22, .val v23, .val v24, .val v25] :
            List SymVal).map (SymVal.eval bases) =
          [v0, v1, v2, v3, v4, .int .w64 zetaBase, v5, v6, v7, v8, v9, v10,
           .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
           v11, v12,
           .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
           v13, v14, v15, .int .w64 62209#64, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25] := by
        simp [symVal_eval_val, symVal_eval_ptr0, bases]
      rw [hExitArgs]
      exact hNext poly1 hPoly1Len' hDoneAll

/-- `b188` 16-iteration loop (`c = 0..15`): applies `hwFwdLayer2Pair` to each pair of 16B chunks
    of the 512B polynomial buffer at `polyBase` and exits to `b189`. -/
private theorem b188_loop_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls polyBase zetaBase : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 : Val}
    (rem : Nat) (hRem : 1 ≤ rem ∧ rem ≤ 16)
    {poly : List (BitVec 8)} (hPolyLen : poly.length = 512)
    (inVecs : Fin 32 → BitVec 128)
    (hDone : ∀ (c : Nat) (_hc : c < 16 - rem),
      let p := Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
        (inVecs ⟨2 * c, by omega⟩) (inVecs ⟨2 * c + 1, by omega⟩)
        (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c)
      (poly.drop (32 * c)).take 16 = Val.encodeLE .w128 (.v128 p.1) ∧
      (poly.drop (32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 p.2))
    (hTodo : ∀ (c : Nat) (_hc1 : 16 - rem ≤ c) (_hc2 : c < 16),
      (poly.drop (32 * c)).take 16 = Val.encodeLE .w128 (.v128 (inVecs ⟨2 * c, by omega⟩)) ∧
      (poly.drop (32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 (inVecs ⟨2 * c + 1, by omega⟩)))
    (hNext : ∀ polyOut : List (BitVec 8),
      polyOut.length = 512 →
      (∀ (c : Nat) (hc : c < 16),
        let p := Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
          (inVecs ⟨2 * c, by omega⟩) (inVecs ⟨2 * c + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c)
        (polyOut.drop (32 * c)).take 16 = Val.encodeLE .w128 (.v128 p.1) ∧
        (polyOut.drop (32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 p.2)) →
      BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 189
        [v0, v1, v2, v3, v4, .int .w64 zetaBase, v5, v6, v7, v8, v9, v10, v11, v12,
         v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26]
        rs [.init polyBase .full polyOut,
            .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes]
        arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 188
      [.int .w64 (polyBase + BitVec.ofNat 64 (16 + 32 * (16 - rem))), v0, v1,
       .int .w64 (BitVec.ofNat 64 (8 * (16 - rem))),
       v2, v3, v4, .int .w64 zetaBase, v5, v6, v7, v8, v9, v10,
       .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
       .v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0),
       v11, v12,
       .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
       v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26]
      rs [.init polyBase .full poly,
          .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes]
      arm64BufRawSem := by
  induction rem generalizing poly with
  | zero => omega
  | succ rem' ih =>
    let c : Fin 16 := ⟨16 - (rem' + 1), by omega⟩
    have hcVal : c.val = 16 - (rem' + 1) := rfl
    let f : Nat → BitVec 128 := fun k => word128OfBytesLE poly (16 * k)
    let bases : Nat → BitVec 64 := fun i => if i = 0 then polyBase else zetaBase
    let sb0 : SymBuf := { base := polyBase, len := 512, chunk16 := some f }
    let sb1 : SymBuf :=
      { base := zetaBase, dq := .discarded, len := lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes.length,
        constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }
    have hMatch0 : SymBufsMatch [sb0, sb1]
        [.init polyBase .full poly,
         .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] := by
      refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil)
      · have hInit := symBuf_matches_init_chunk16 (base := polyBase) (bs := poly) (f := f)
          (by omega) (fun k hk => by
            simpa [Val.encodeLE, f] using (leBytes128_word128_slice (bs := poly) (off := 16 * k) hk).symm)
        simpa [sb0, hPolyLen] using hInit
      · exact symBuf_matches_const zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes zetaAtom_bytes_le
    rcases b188_step_core polyBase zetaBase f
      (.val v0) (.val v1) (.val v2) (.val v3) (.val v4) (.val v5) (.val v6) (.val v7)
      (.val v8) (.val v9) (.val v10) (.val v11) (.val v12) (.val v13) (.val v14) (.val v15)
      (.val v16) (.val v17) (.val v18) (.val v19) (.val v20) (.val v21) (.val v22) (.val v23)
      (.val v24) (.val v25) (.val v26) c with
      ⟨e188, sb0', hStep, hB0, hD0, hL0, hCh0, hC0, hCond, hArgs⟩
    have hBlk : mlkemV5KyberEnc_l1.blocks[188]? = some (mlkemV5KyberEnc_l1.blocks[188]!) := rfl
    have hTerm : (mlkemV5KyberEnc_l1.blocks[188]!).term =
        .condBr 0 188 [1, 72, 71, 28, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57,
          56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41]
          189 [72, 71, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 57, 56, 54,
          53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41] := rfl
    have hBases : ∀ (i : Nat) (sb : SymBuf), ([sb0, sb1] : List SymBuf)[i]? = some sb → sb.base = bases i :=
      bases_pair sb0 sb1 polyBase zetaBase rfl rfl
    have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
        sv.eval bases = .int .w64 (symAddr s) := by intro _ _ h; cases h
    have hAlloca : ∀ slot sv, (fun _ : AllocaId => (none : Option SymVal)) slot = some sv →
        sv.eval bases = .int .w64 (ab slot) := by intro _ _ h; cases h
    have hArgsIn :
        ([.ptr 0 (16 + 32 * c.val), .val v0, .val v1, .val (.int .w64 (BitVec.ofNat 64 (8 * c.val))),
          .val v2, .val v3, .val v4, .ptr 1 0, .val v5, .val v6, .val v7, .val v8, .val v9, .val v10,
          .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
          .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0)),
          .val v11, .val v12,
          .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
          .val v13, .val v14, .val v15, .val v16, .val v17, .val v18, .val v19, .val v20,
          .val v21, .val v22, .val v23, .val v24, .val v25, .val v26] :
          List SymVal).map (SymVal.eval bases) =
        [.int .w64 (polyBase + BitVec.ofNat 64 (16 + 32 * (16 - (rem' + 1)))), v0, v1,
         .int .w64 (BitVec.ofNat 64 (8 * (16 - (rem' + 1)))),
         v2, v3, v4, .int .w64 zetaBase, v5, v6, v7, v8, v9, v10,
         .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
         .v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0),
         v11, v12,
         .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
         v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26] := by
      simp [SymVal.eval, bases, c]
    rw [← hArgsIn]
    have hCondEval : (symEnvGet e188 0).eval bases = .bool (c.val < 15) := by rw [hCond]; rfl
    refine bufReaches_condBr_of_stepMlKemOpsFast hBlk hTerm hBases hSym hAlloca hStep
      hCondEval hMatch0 ?_
    intro m1 hMatch1
    rcases symBufsMatch_cons_elim hMatch1 with ⟨c0, rest1, rfl, hM0, hRest1⟩
    rcases symBufsMatch_cons_elim hRest1 with ⟨c1, rest2, rfl, hM1, hNil⟩
    have hRest2 : rest2 = [] := symBufsMatch_nil_elim hNil
    subst hRest2
    rcases hM0 with ⟨poly1, hCell0, hPoly1Len, hLenLe0, hConst0, hC16_0, hC8_0, hCh16_0⟩
    have hM0' : sb0'.Matches (.init polyBase .full poly1) :=
      ⟨poly1, by rw [hB0, hD0], hPoly1Len, hLenLe0, hConst0, hC16_0, hC8_0, hCh16_0⟩
    have hZetaCell : c1 = .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes := by
      rcases hM1 with ⟨zbs, hCz, _, _, hCzConst, _, _, _⟩
      have hEqZ := hCzConst _ rfl
      subst hEqZ; exact hCz
    rw [hCell0, hB0, hD0, hZetaCell]
    have hPoly1Len' : poly1.length = 512 := by rw [hPoly1Len, hL0]
    have hInPair := hTodo c.val (by simp only [c]; omega) c.isLt
    have hf0 : f (2 * c.val) = inVecs ⟨2 * c.val, by omega⟩ := by
      have h1 : Val.encodeLE .w128 (.v128 (f (2 * c.val))) = (poly.drop (32 * c.val)).take 16 := by
        have hEq : 16 * (2 * c.val) = 32 * c.val := by omega
        rw [← hEq]; simpa [Val.encodeLE, f] using leBytes128_word128_slice (bs := poly) (off := 16 * (2 * c.val)) (by omega)
      have hEnc := h1.trans hInPair.1
      simp only [Val.encodeLE] at hEnc
      have hW := congrArg (fun l => word128OfBytesLE l 0) hEnc
      simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hW
    have hf1 : f (2 * c.val + 1) = inVecs ⟨2 * c.val + 1, by omega⟩ := by
      have h1 : Val.encodeLE .w128 (.v128 (f (2 * c.val + 1))) = (poly.drop (32 * c.val + 16)).take 16 := by
        have hEq : 16 * (2 * c.val + 1) = 32 * c.val + 16 := by omega
        rw [← hEq]; simpa [Val.encodeLE, f] using leBytes128_word128_slice (bs := poly) (off := 16 * (2 * c.val + 1)) (by omega)
      have hEnc := h1.trans hInPair.2
      simp only [Val.encodeLE] at hEnc
      have hW := congrArg (fun l => word128OfBytesLE l 0) hEnc
      simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hW
    have hCurLo : (poly1.drop (32 * c.val)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
          (inVecs ⟨2 * c.val, by omega⟩) (inVecs ⟨2 * c.val + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c.val)).1) := by
      have hLk : lookupNat sb0'.cache16 (32 * c.val) =
          some (Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f (2 * c.val)) (f (2 * c.val + 1))
            (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c.val)).1 := by
        rw [hC0]; simp [lookupNat]
      rw [(hM0'.get_cache16 hLk).2.2, hf0, hf1]
    have hCurHi : (poly1.drop (32 * c.val + 16)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
          (inVecs ⟨2 * c.val, by omega⟩) (inVecs ⟨2 * c.val + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c.val)).2) := by
      have hLk : lookupNat sb0'.cache16 (32 * c.val + 16) =
          some (Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f (2 * c.val)) (f (2 * c.val + 1))
            (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c.val)).2 := by
        rw [hC0]; simp [lookupNat]
      rw [(hM0'.get_cache16 hLk).2.2, hf0, hf1]
    have hOther : ∀ c' : Nat, c' < 16 → c' ≠ c.val →
        (poly1.drop (32 * c')).take 16 = (poly.drop (32 * c')).take 16 ∧
        (poly1.drop (32 * c' + 16)).take 16 = (poly.drop (32 * c' + 16)).take 16 := by
      intro c' hc' hNe
      constructor
      · refine list_slice_eq_of_getElem? fun j ha hb => ?_
        have hMiss : lookupNat sb0'.cache16 (16 * (j / 16)) = none := by
          rw [hC0]
          simp only [lookupNat, Nat.beq_eq,
            show ¬(32 * c.val + 16 = 16 * (j / 16)) by omega,
            show ¬(32 * c.val = 16 * (j / 16)) by omega, ↓reduceIte]
        exact symBuf_matches_chunk16_byte hM0' hCh0 (by omega) (by rw [hL0]) (fun k _ => rfl)
          (by rw [hL0]; omega) hMiss
      · refine list_slice_eq_of_getElem? fun j ha hb => ?_
        have hMiss : lookupNat sb0'.cache16 (16 * (j / 16)) = none := by
          rw [hC0]
          simp only [lookupNat, Nat.beq_eq,
            show ¬(32 * c.val + 16 = 16 * (j / 16)) by omega,
            show ¬(32 * c.val = 16 * (j / 16)) by omega, ↓reduceIte]
        exact symBuf_matches_chunk16_byte hM0' hCh0 (by omega) (by rw [hL0]) (fun k _ => rfl)
          (by rw [hL0]; omega) hMiss
    have hDoneNext : ∀ (c' : Nat) (_hc' : c' < 16 - rem'),
        let p := Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
          (inVecs ⟨2 * c', by omega⟩) (inVecs ⟨2 * c' + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c')
        (poly1.drop (32 * c')).take 16 = Val.encodeLE .w128 (.v128 p.1) ∧
        (poly1.drop (32 * c' + 16)).take 16 = Val.encodeLE .w128 (.v128 p.2) := by
      intro c' hc'
      by_cases hEq : c' = c.val
      · subst hEq; exact ⟨hCurLo, hCurHi⟩
      · have hO := hOther c' (by omega) hEq
        rw [hO.1, hO.2]; exact hDone c' (by omega)
    by_cases hLt15 : c.val < 15
    · simp only [hLt15, decide_true, ↓reduceIte] at hArgs ⊢
      rw [hArgs]
      have hEqRem : c.val + 1 = 16 - rem' := by omega
      have hNextArgs :
          ([.ptr 0 (16 + 32 * (c.val + 1)), .val v0, .val v1,
            .val (.int .w64 (BitVec.ofNat 64 (8 * (c.val + 1)))),
            .val v2, .val v3, .val v4, .ptr 1 0, .val v5, .val v6, .val v7, .val v8, .val v9, .val v10,
            .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
            .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0)),
            .val v11, .val v12,
            .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
            .val v13, .val v14, .val v15, .val v16, .val v17, .val v18, .val v19, .val v20,
            .val v21, .val v22, .val v23, .val v24, .val v25, .val v26] :
            List SymVal).map (SymVal.eval bases) =
          [.int .w64 (polyBase + BitVec.ofNat 64 (16 + 32 * (16 - rem'))), v0, v1,
           .int .w64 (BitVec.ofNat 64 (8 * (16 - rem'))),
           v2, v3, v4, .int .w64 zetaBase, v5, v6, v7, v8, v9, v10,
           .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
           .v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0),
           v11, v12,
           .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
           v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26] := by
        simp [SymVal.eval, bases, hEqRem]
      rw [hNextArgs]
      refine ih (by omega) hPoly1Len' hDoneNext ?_ hNext
      intro c' hc1 hc2
      have hO := hOther c' hc2 (by omega)
      rw [hO.1, hO.2]; exact hTodo c' (by omega) hc2
    · simp only [hLt15, decide_false, ↓reduceIte] at hArgs ⊢
      rw [hArgs]
      have hDoneAll : ∀ (c' : Nat) (_ : c' < 16),
          let p := Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
            (inVecs ⟨2 * c', by omega⟩) (inVecs ⟨2 * c' + 1, by omega⟩)
            (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c')
          (poly1.drop (32 * c')).take 16 = Val.encodeLE .w128 (.v128 p.1) ∧
          (poly1.drop (32 * c' + 16)).take 16 = Val.encodeLE .w128 (.v128 p.2) :=
        fun c' hc' => hDoneNext c' (by omega)
      have hExitArgs :
          ([.val v0, .val v1, .val v2, .val v3, .val v4, .ptr 1 0,
            .val v5, .val v6, .val v7, .val v8, .val v9, .val v10, .val v11, .val v12,
            .val v13, .val v14, .val v15, .val v16, .val v17, .val v18, .val v19, .val v20,
            .val v21, .val v22, .val v23, .val v24, .val v25, .val v26] :
            List SymVal).map (SymVal.eval bases) =
          [v0, v1, v2, v3, v4, .int .w64 zetaBase, v5, v6, v7, v8, v9, v10, v11, v12,
           v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26] := by
        simp [symVal_eval_val, symVal_eval_ptr0, bases]
      rw [hExitArgs]
      exact hNext poly1 hPoly1Len' hDoneAll

set_option maxRecDepth 2048 in
private theorem blocks_len_kyberEnc : mlkemV5KyberEnc_l1.blocks.length = 310 := rfl

private theorem blocks_getElem?_eq (i : Nat) (hi : i < 310) :
    mlkemV5KyberEnc_l1.blocks[i]? = some (mlkemV5KyberEnc_l1.blocks[i]!) := by
  have hlt : i < mlkemV5KyberEnc_l1.blocks.length := by rw [blocks_len_kyberEnc]; exact hi
  simp [List.getElem?_eq_getElem hlt, List.getElem!_eq_getElem?_getD]

private theorem blk167_eq : mlkemV5KyberEnc_l1.blocks[167]? = some (mlkemV5KyberEnc_l1.blocks[167]!) :=
  blocks_getElem?_eq 167 (by decide)
private theorem term167_eq : (mlkemV5KyberEnc_l1.blocks[167]!).term =
    .br 168 [113, 112, 67, 56, 68, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 3,
      99, 98, 7, 8, 5, 12, 6, 2, 0, 10, 4, 1,
      97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84] := rfl
private theorem blk172_eq : mlkemV5KyberEnc_l1.blocks[172]? = some (mlkemV5KyberEnc_l1.blocks[172]!) :=
  blocks_getElem?_eq 172 (by decide)
private theorem term172_eq : (mlkemV5KyberEnc_l1.blocks[172]!).term =
    .condBr 0 167 [87, 86, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 69, 68,
      55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42]
      173 [86, 84, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 69, 68,
      55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42] := rfl

private theorem stepMlKemOpsFast_concat_eq
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops ops1 ops2 : List Op} {e0 e0' e1 e1' : List SymVal} {b0 b0' b1 b1' : List SymBuf}
    {res res' : Option (List SymVal × List SymBuf)}
    (hOps : ops = ops1 ++ ops2) (hE0 : e0 = e0') (hB0 : b0 = b0')
    (h1 : stepMlKemOpsFast symMap allocaMap ops1 e0' b0' = some (e1, b1))
    (hE1 : e1 = e1') (hB1 : b1 = b1')
    (h2 : stepMlKemOpsFast symMap allocaMap ops2 e1' b1' = res')
    (hRes : res' = res) :
    stepMlKemOpsFast symMap allocaMap ops e0 b0 = res := by
  subst hOps hE0 hB0 hE1 hB1 hRes
  rw [MlKemV5BufSim.stepMlKemOpsFast_append, h1]
  exact h2

private theorem rHalf_full167_eq (base spillBase rHatPtr : BitVec 64) (f0 : Nat → BitVec 128)
    (idx : Fin 4) (half : Fin 2) (bs64 : List (BitVec 8))
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 : Val)
    (hChunkEq : chunkWithOv f0 cbd2CstChunk = f0)
    (hW0 : f0 (1806 + 8 * idx.val + 4 * half.val) = word128OfBytesLE bs64 0)
    (hW1 : f0 (1806 + 8 * idx.val + 4 * half.val + 1) = word128OfBytesLE bs64 16)
    (hW2 : f0 (1806 + 8 * idx.val + 4 * half.val + 2) = word128OfBytesLE bs64 32)
    (hW3 : f0 (1806 + 8 * idx.val + 4 * half.val + 3) = word128OfBytesLE bs64 48) :
    let inOff := 28896 + 128 * idx.val + 64 * half.val
    let sb0 : SymBuf := { base := base, len := 32976, chunk16 := some f0 }
    let sb1 : SymBuf := { base := spillBase, len := 8 }
    let sargs167 : List SymVal :=
      [.val (.int .w64 (BitVec.ofNat 64 (256 * half.val))),
       .ptr 0 (28896 + 128 * idx.val), .val (.int .w64 rHatPtr), .ptr 0 inOff,
       .val v0, .val v1, .ptr 0 12880, .val v2, .val v3, .val v4, .val v5, .val v6, .ptr 1 72,
       .val v7, .val v8, .val v9, .val v10, .val v11, .val v12, .val v13, .val v14, .val v15,
       .val v16, .val v17, .val v18, .val v19, .val v20, .val v21, .val v22, .val v23]
    ∃ e167 sb1' w0 w1 w2 w3 w4 w5 w6 w7 w8 w9,
      stepMlKemOpsFast (fun _ => none) byteAllocaMap (blkOps 167) sargs167.reverse [sb0, sb1] =
        some (e167, [sb0, sb1']) ∧
      sb1' = { base := spillBase, len := 8, cache8 := [(0, rHatPtr)] } ∧
      ([113, 112, 67, 56, 68, 109, 108, 107, 106, 105, 104, 103, 102, 101, 100, 3,
        99, 98, 7, 8, 5, 12, 6, 2, 0, 10, 4, 1,
        97, 96, 95, 94, 93, 92, 91, 90, 89, 88, 87, 86, 85, 84].map (symEnvGet e167)) =
        [.val (.int .w64 (BitVec.ofNat 64 (256 * half.val))), .ptr 0 (28896 + 128 * idx.val),
         .ptr 0 2032, .ptr 0 2000, .ptr 0 (inOff + 64),
         .val v0, .val v1, .ptr 0 12880, .val v2, .val v3, .val v4, .val v5, .val v6, .ptr 1 72,
         .val v7, .val (.v128 w0), .val v8, .val v9,
         .val (.v128 w1), .val (.v128 w2), .val (.v128 w3), .val (.v128 w4),
         .val (.v128 w5), .val (.v128 w6), .val (.v128 w7), .val (.v128 w8),
         .val (.v128 15577128263718858478524816087515139#128), .val (.v128 w9),
         .val v10, .val v11, .val v12, .val v13, .val v14, .val v15, .val v16, .val v17,
         .val v18, .val v19, .val v20, .val v21, .val v22, .val v23] ∧
      rCbd2PartAFromB167 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 =
        Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64 := by
  intro inOff sb0 sb1 sargs167
  have hPre := rHalf_pre14 base spillBase f0
    (.val (.int .w64 (BitVec.ofNat 64 (256 * half.val))))
    (.ptr 0 (28896 + 128 * idx.val)) (.val (.int .w64 rHatPtr))
    (.val v0) (.val v1) (.val v2) (.val v3) (.val v4) (.val v5) (.val v6) (.val v7)
    (.val v8) (.val v9) (.val v10) (.val v11) (.val v12) (.val v13) (.val v14) (.val v15)
    (.val v16) (.val v17) (.val v18) (.val v19) (.val v20) (.val v21) (.val v22) (.val v23) idx half
  rcases rHalf_b167_post base spillBase f0
    (.val (.int .w64 (BitVec.ofNat 64 (256 * half.val))))
    (.ptr 0 (28896 + 128 * idx.val)) rHatPtr inOff
    (.val v0) (.val v1) (.val v2) (.val v3) (.val v4) (.val v5) (.val v6) (.val v7)
    (.val v8) (.val v9) (.val v10) (.val v11) (.val v12) (.val v13) (.val v14) (.val v15)
    (.val v16) (.val v17) (.val v18) (.val v19) (.val v20) (.val v21) (.val v22) (.val v23)
    bs64 (.val (.v128 (word128OfBytesLE bs64 0))) (.val (.int .w64 16#64)) (.ptr 0 (inOff + 16))
    (.val (.v128 (word128OfBytesLE bs64 16))) (.val (.int .w64 32#64)) (.ptr 0 (inOff + 32))
    (.val (.v128 (word128OfBytesLE bs64 32))) (.val (.int .w64 48#64)) (.ptr 0 (inOff + 48))
    (.val (.v128 (word128OfBytesLE bs64 48))) with
    ⟨e167, sb1', w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, hPost, hSb1', hArgs168, hPartA⟩
  refine ⟨e167, sb1', w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, ?_, hSb1', hArgs168, hPartA⟩
  refine stepMlKemOpsFast_concat_eq (List.take_append_drop 14 _).symm rfl rfl hPre ?_ ?_ hPost ?_
  · dsimp only [sargs167, inOff]
    simp only [hW0, hW1, hW2, hW3,
      simdDeinterleave4_16b_bytes_eq_0, simdDeinterleave4_16b_bytes_eq_1,
      simdDeinterleave4_16b_bytes_eq_2, simdDeinterleave4_16b_bytes_eq_3]
  · simp only [hChunkEq]
  · simp only [sb0, hChunkEq]

private theorem rHalf_partB_both (base spillBase rHatPtr : BitVec 64) (f0 : Nat → BitVec 128)
    (idx : Fin 4) (half : Fin 2) (inOff : Nat)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 : Val)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : BitVec 128) :
    ∃ e172 sbOut sb1Out,
      rHalfPartBStep base spillBase f0 (.ptr 0 (28896 + 128 * idx.val)) rHatPtr (.ptr 0 (inOff + 64))
        (.val v0) (.val v1) (.val v2) (.val v3) (.val v4) (.val v5) (.val v6) (.val v7)
        (.val v8) (.val v9) (.val v10) (.val v11) (.val v12) (.val v13) (.val v14) (.val v15)
        (.val v16) (.val v17) (.val v18) (.val v19) (.val v20) (.val v21) (.val v22) (.val v23)
        w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 half = some (e172, [sbOut, sb1Out]) ∧
      sbOut.base = base ∧ sbOut.dq = .full ∧ sbOut.len = 32976 ∧
      sbOut.chunk16 = some (chunkWithOv f0 cbd2CstChunk) ∧
      sb1Out.base = spillBase ∧ sb1Out.dq = .full ∧ sb1Out.len = 8 ∧
      e2CacheKeysOk half.val sbOut = true ∧
      cbd2Out16 sbOut (12880 + 256 * half.val) =
        ((List.finRange 16).map fun m =>
          let (lo0, hi0, ah0, lo1, hi1, ah1) := rCbd2PartAFromB167 w0 w1 w2 w3 w4 w5 w6 w7 w8 w9
          some (Decaps768ReencNoiseCbdPure.hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m)) ∧
      symEnvGet e172 0 = .val (.bool (half.val == 0)) ∧
      (if half.val = 0 then
        ([87, 86, 84, 83, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 69, 68,
          55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42].map (symEnvGet e172)) =
          [.val (.int .w64 256#64), .ptr 0 (28896 + 128 * idx.val), .val (.int .w64 rHatPtr), .ptr 0 (inOff + 64),
           .val v0, .val v1, .ptr 0 12880, .val v2, .val v3, .val v4, .val v5, .val v6, .ptr 1 72,
           .val v7, .val v8, .val v9, .val v10, .val v11, .val v12, .val v13, .val v14, .val v15,
           .val v16, .val v17, .val v18, .val v19, .val v20, .val v21, .val v22, .val v23]
      else
        ([86, 84, 82, 81, 80, 79, 78, 77, 76, 75, 74, 73, 69, 68,
          55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42].map (symEnvGet e172)) =
          [.ptr 0 (28896 + 128 * idx.val), .val (.int .w64 rHatPtr),
           .val v0, .val v1, .ptr 0 12880, .val v2, .val v3, .val v4, .val v5, .val v6, .ptr 1 72,
           .val v7, .val v8, .val v9, .val v10, .val v11, .val v12, .val v13, .val v14, .val v15,
           .val v16, .val v17, .val v18, .val v19, .val v20, .val v21, .val v22, .val v23]) := by
  cases half using Fin.cases with
  | zero =>
    rcases rHalf_partB_0 base spillBase f0 (28896 + 128 * idx.val) rHatPtr (inOff + 64)
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 with ⟨e172, sbOut, sb1Out, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨e172, sbOut, sb1Out, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by simpa using h12⟩
  | succ h' =>
    have hFin1 : (Fin.succ h' : Fin 2) = 1 := by ext; simp
    rw [hFin1]
    rcases rHalf_partB_1 base spillBase f0 (28896 + 128 * idx.val) rHatPtr (inOff + 64)
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
      w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 with ⟨e172, sbOut, sb1Out, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨e172, sbOut, sb1Out, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, by simpa using h12⟩

private theorem rHalfPartBStep_elim {base spillBase : BitVec 64} {f : Nat → BitVec 128}
    {prfPtrVal nextInPtrVal : SymVal} {rHatPtrVal : BitVec 64}
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23 : SymVal}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : BitVec 128} {half : Fin 2}
    {e172 : List SymVal} {sbsOut : List SymBuf}
    (h : rHalfPartBStep base spillBase f prfPtrVal rHatPtrVal nextInPtrVal
      c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20 c21 c22 c23
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 half = some (e172, sbsOut)) :
    ∃ sargs172 bufs172,
      MlKemV5BufSim.runBrChain mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 4 168
        [.val (.int .w64 (BitVec.ofNat 64 (256 * half.val))), prfPtrVal,
         .ptr 0 2032, .ptr 0 2000, nextInPtrVal,
         c0, c1, .ptr 0 12880, c2, c3, c4, c5, c6, .ptr 1 72, c7, .val (.v128 v0),
         c8, c9, .val (.v128 v1), .val (.v128 v2), .val (.v128 v3), .val (.v128 v4),
         .val (.v128 v5), .val (.v128 v6), .val (.v128 v7), .val (.v128 v8),
         .val (.v128 15577128263718858478524816087515139#128), .val (.v128 v9),
         c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23]
        [{ base := base, len := 32976, chunk16 := some (chunkWithOv f cbd2CstChunk) },
         { base := spillBase, len := 8, cache8 := [(0, rHatPtrVal)] }] = some (172, sargs172, bufs172) ∧
      stepMlKemOpsFast (fun _ => none) byteAllocaMap (blkOps 172) sargs172.reverse bufs172 = some (e172, sbsOut) := by
  dsimp only [rHalfPartBStep] at h
  rw [runBrChainForced_eq] at h
  split at h
  · rename_i sargs172 bufs172 hC
    rw [strictSymValList_eq] at h
    exact ⟨sargs172, bufs172, hC, h⟩
  · cases h

set_option maxHeartbeats 400000 in
/-- Single `b167..b172` CBD2 half-iteration for `r[idx]` (`idx : Fin 4`, `half : Fin 2`). -/
private theorem rHalf_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {bs0 spill0 bs64 : List (BitVec 8)} (idx : Fin 4) (half : Fin 2)
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 : Val}
    (hLen : bs0.length = 32976) (hSpillLen : spill0.length = 8)
    (hCst : stackHasCbd2Csts bs0)
    (hBs64 : (bs0.drop (28896 + 128 * idx.val + 64 * half.val)).take 64 = bs64)
    (hBs64Len : bs64.length = 64)
    (hNext : ∀ (bs1 spill1 : List (BitVec 8)),
      bs1.length = 32976 → spill1.length = 8 →
      (∀ m : Fin 16,
        (bs1.drop (12880 + 256 * half.val + 16 * m.val)).take 16 =
          Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 m))) →
      (∀ j < 32976,
        ¬(1728 ≤ j ∧ j < 2128) →
        ¬(12880 + 256 * half.val ≤ j ∧ j < 12880 + 256 * half.val + 256) →
        bs1[j]? = bs0[j]?) →
      if half.val = 0 then
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 167
          [.int .w64 256#64, .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (24784 + 512 * idx.val)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val + 64)),
           v0, v1, .int .w64 (ab 0 + 12880#64), v2, v3, v4, v5, v6, .int .w64 (ab 0 + 33056#64),
           v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23]
          rs [.init (ab 0) .full bs1, .init (ab 0 + 32984#64) .full spill1] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 173
          [.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
           .int .w64 (ab 0 + BitVec.ofNat 64 (24784 + 512 * idx.val)),
           v0, v1, .int .w64 (ab 0 + 12880#64), v2, v3, v4, v5, v6, .int .w64 (ab 0 + 33056#64),
           v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23]
          rs [.init (ab 0) .full bs1, .init (ab 0 + 32984#64) .full spill1] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty) symAddr ab tls Stop 167
      [.int .w64 (BitVec.ofNat 64 (256 * half.val)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (24784 + 512 * idx.val)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val + 64 * half.val)),
       v0, v1, .int .w64 (ab 0 + 12880#64), v2, v3, v4, v5, v6, .int .w64 (ab 0 + 33056#64),
       v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23]
      rs [.init (ab 0) .full bs0, .init (ab 0 + 32984#64) .full spill0] arm64BufRawSem := by
  let f0 : Nat → BitVec 128 := fun k => word128OfBytesLE bs0 (16 * k)
  let inOff := 28896 + 128 * idx.val + 64 * half.val
  let inCh := 1806 + 8 * idx.val + 4 * half.val
  let spillBase := ab 0 + 32984#64
  let rHatPtr := ab 0 + BitVec.ofNat 64 (24784 + 512 * idx.val)
  let bases : Nat → BitVec 64 := fun i => if i = 0 then ab 0 else spillBase
  let sb0 : SymBuf := { base := ab 0, len := 32976, chunk16 := some f0 }
  let sb1 : SymBuf := { base := spillBase, len := 8 }
  have hChunkEq : chunkWithOv f0 cbd2CstChunk = f0 := chunkWithOv_cbd2Cst_eq hLen hCst
  have hMatch0 : SymBufsMatch [sb0, sb1] [.init (ab 0) .full bs0, .init spillBase .full spill0] := by
    refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil)
    · have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bs0) (f := f0)
        (by omega) (fun k hk => by
          simpa [Val.encodeLE, f0] using (leBytes128_word128_slice (bs := bs0) (off := 16 * k) hk).symm)
      simpa [sb0, hLen] using hInit
    · simpa [sb1, hSpillLen] using symBuf_matches_empty spillBase .full spill0 (by omega)
  have hBases : ∀ (i : Nat) (sb : SymBuf), ([sb0, sb1] : List SymBuf)[i]? = some sb → sb.base = bases i :=
    bases_pair sb0 sb1 (ab 0) spillBase rfl rfl
  have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval bases = .int .w64 (symAddr s) := by intro _ _ h; cases h
  have hAlloca : ∀ slot sv, byteAllocaMap slot = some sv →
      sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; rfl | succ n => cases h
  let sargs167 : List SymVal :=
    [.val (.int .w64 (BitVec.ofNat 64 (256 * half.val))),
     .ptr 0 (28896 + 128 * idx.val), .val (.int .w64 rHatPtr), .ptr 0 inOff,
     .val v0, .val v1, .ptr 0 12880, .val v2, .val v3, .val v4, .val v5, .val v6, .ptr 1 72,
     .val v7, .val v8, .val v9, .val v10, .val v11, .val v12, .val v13, .val v14, .val v15,
     .val v16, .val v17, .val v18, .val v19, .val v20, .val v21, .val v22, .val v23]
  have hX29 : spillBase + BitVec.ofNat 64 72 = ab 0 + 33056#64 := by
    dsimp only [spillBase]; rw [BitVec.add_assoc]; rfl
  have hArgs167 : sargs167.map (SymVal.eval bases) =
      [.int .w64 (BitVec.ofNat 64 (256 * half.val)),
       .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)), .int .w64 rHatPtr,
       .int .w64 (ab 0 + BitVec.ofNat 64 inOff),
       v0, v1, .int .w64 (ab 0 + 12880#64), v2, v3, v4, v5, v6, .int .w64 (ab 0 + 33056#64),
       v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23] := by
    simp only [sargs167, List.map, symVal_eval_val, symVal_eval_ptr, bases, one_ne_zero, ↓reduceIte, hX29]
  have hW : ∀ j : Fin 4, f0 (inCh + j.val) = word128OfBytesLE bs64 (16 * j.val) := by
    intro j
    have hOff : 16 * (inCh + j.val) = inOff + 16 * j.val := by omega
    have hSlice : (bs0.drop (inOff + 16 * j.val)).take 16 = (bs64.drop (16 * j.val)).take 16 := by
      have hDrop := congrArg (fun l => (l.drop (16 * j.val)).take 16) hBs64
      rw [List.drop_take, List.drop_drop, List.take_take] at hDrop
      simpa [Nat.min_eq_left (show 16 ≤ 64 - 16 * j.val by omega)] using hDrop
    have h1 := leBytes128_word128_slice (bs := bs0) (off := inOff + 16 * j.val) (by omega)
    have h2 := leBytes128_word128_slice (bs := bs64) (off := 16 * j.val) (by omega)
    have hEq := h1.trans (hSlice.trans h2.symm)
    have hW' := congrArg (fun l => word128OfBytesLE l 0) hEq
    simpa [f0, hOff, AtomSep.Pure.word128OfBytesLE_leBytes128] using hW'
  have hW0 : f0 (1806 + 8 * idx.val + 4 * half.val) = word128OfBytesLE bs64 0 := by
    simpa [inCh] using hW 0
  have hW1 : f0 (1806 + 8 * idx.val + 4 * half.val + 1) = word128OfBytesLE bs64 16 := by
    simpa [inCh] using hW 1
  have hW2 : f0 (1806 + 8 * idx.val + 4 * half.val + 2) = word128OfBytesLE bs64 32 := by
    simpa [inCh] using hW 2
  have hW3 : f0 (1806 + 8 * idx.val + 4 * half.val + 3) = word128OfBytesLE bs64 48 := by
    simpa [inCh] using hW 3
  rcases rHalf_full167_eq (ab 0) spillBase rHatPtr f0 idx half bs64
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
    hChunkEq hW0 hW1 hW2 hW3 with
    ⟨e167, sb1', w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, hFull167, hSb1', hArgs168, hPartA⟩
  rw [← hArgs167]
  refine bufReaches_br_of_stepMlKemOpsFast blk167_eq term167_eq hBases hSym hAlloca hFull167 hMatch0 ?_
  intro m168 hMatch168
  rw [hSb1'] at hMatch168
  rw [hArgs168]
  have hMatch168' : SymBufsMatch [{ base := ab 0, len := 32976, chunk16 := some (chunkWithOv f0 cbd2CstChunk) },
      { base := spillBase, len := 8, cache8 := [(0, rHatPtr)] }] m168 := by
    simpa [sb0, hChunkEq] using hMatch168
  have hBases168 : ∀ (i : Nat) (sb : SymBuf),
      ([{ base := ab 0, len := 32976, chunk16 := some (chunkWithOv f0 cbd2CstChunk) },
        { base := spillBase, len := 8, cache8 := [(0, rHatPtr)] }] : List SymBuf)[i]? = some sb →
      sb.base = bases i :=
    bases_pair _ _ (ab 0) spillBase rfl rfl
  rcases rHalf_partB_both (ab 0) spillBase rHatPtr f0 idx half inOff
    v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23
    w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 with
    ⟨e172, sbOut, sb1Out, hPartB, hBOut, hDOut, hLOut, hChOut, hB1Out, hD1Out, hL1Out, hKeys, hCbd, hCond, hExitArgs⟩
  rcases rHalfPartBStep_elim hPartB with ⟨sargs172, bufs172, hCh4, hPartB2⟩
  have hBases172 := runBrChain_preserves_bases hCh4 hBases168
  refine MlKemV5BufSim.bufReaches_runBrChain 4 hBases168 hSym hAlloca hCh4 hMatch168' ?_
  intro m172 hMatch172
  have hCondEval : (symEnvGet e172 0).eval bases = .bool (half.val == 0) := by rw [hCond]; rfl
  refine bufReaches_condBr_of_stepMlKemOpsFast blk172_eq term172_eq hBases172 hSym hAlloca hPartB2
    hCondEval hMatch172 ?_
  intro mOut hMatchOut
  rcases symBufsMatch_cons_elim hMatchOut with ⟨cOut, restOut, rfl, hMOut, hRestOut⟩
  rcases symBufsMatch_cons_elim hRestOut with ⟨cSpill, rest2, rfl, hMSpill, hNil⟩
  have hRest2 : rest2 = [] := symBufsMatch_nil_elim hNil
  subst hRest2
  rcases hMOut with ⟨bs1, hCellOut, hBs1Len, hLenLeOut, hConstOut, hC16Out, hC8Out, hCh16Out⟩
  have hMOut' : sbOut.Matches (.init (ab 0) .full bs1) :=
    ⟨bs1, by rw [hBOut, hDOut], hBs1Len, hLenLeOut, hConstOut, hC16Out, hC8Out, hCh16Out⟩
  rcases hMSpill with ⟨spill1, hCellSpill, hSpill1Len, _, _, _, _, _⟩
  rw [hB1Out, hD1Out] at hCellSpill
  rw [hL1Out] at hSpill1Len
  rw [hCellOut, hBOut, hDOut, hCellSpill]
  have hBs1Len' : bs1.length = 32976 := by rw [hBs1Len, hLOut]
  have hOut16 : ∀ m : Fin 16,
      (bs1.drop (12880 + 256 * half.val + 16 * m.val)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 m)) := by
    intro m
    rcases hPA : Decaps768ReencNoiseCbdPure.hwCbd2PartA bs64 with ⟨lo0, hi0, ah0, lo1, hi1, ah1⟩
    rw [hPartA, hPA] at hCbd
    have hLk := cbd2Out16_lookup hCbd m
    simpa [Decaps768ReencNoiseCbdPure.hwCbd2OutVec, hPA] using (hMOut'.get_cache16 hLk).2.2
  have hPres : ∀ j < 32976,
      ¬(1728 ≤ j ∧ j < 2128) →
      ¬(12880 + 256 * half.val ≤ j ∧ j < 12880 + 256 * half.val + 256) →
      bs1[j]? = bs0[j]? := by
    intro j hIdx hNot1 hNot2
    have hMiss : lookupNat sbOut.cache16 (16 * (j / 16)) = none := by
      refine lookupNat_none_of_all
        (P := fun k => (1728 ≤ k && k < 2128) ||
          (12880 + 256 * half.val ≤ k && k < 12880 + 256 * half.val + 256)) hKeys ?_
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
    exact symBuf_matches_chunk16_byte hMOut' (by rw [hChOut, hChunkEq]) (by omega) (by rw [hLOut])
      (fun k _ => rfl) (by rw [hLOut]; exact hIdx) hMiss
  have hCall := hNext bs1 spill1 hBs1Len' hSpill1Len hOut16 hPres
  by_cases hH0 : half.val = 0
  · simp only [hH0, beq_self_eq_true, ↓reduceIte] at hCall hExitArgs ⊢
    rw [hExitArgs]
    have hInOffEq : inOff + 64 = 28896 + 128 * idx.val + 64 := by omega
    have hEqEval :
        ([.val (.int .w64 256#64), .ptr 0 (28896 + 128 * idx.val), .val (.int .w64 rHatPtr),
          .ptr 0 (inOff + 64), .val v0, .val v1, .ptr 0 12880, .val v2, .val v3, .val v4,
          .val v5, .val v6, .ptr 1 72, .val v7, .val v8, .val v9, .val v10, .val v11,
          .val v12, .val v13, .val v14, .val v15, .val v16, .val v17, .val v18, .val v19,
          .val v20, .val v21, .val v22, .val v23] : List SymVal).map (SymVal.eval bases) =
        [.int .w64 256#64, .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
         .int .w64 rHatPtr, .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val + 64)),
         v0, v1, .int .w64 (ab 0 + 12880#64), v2, v3, v4, v5, v6, .int .w64 (ab 0 + 33056#64),
         v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23] := by
      simp only [List.map, symVal_eval_val, symVal_eval_ptr, bases, one_ne_zero, ↓reduceIte, hInOffEq, hX29]
    rw [hEqEval]; exact hCall
  · have hBeqF : (half.val == 0) = false := beq_false_of_ne hH0
    simp only [hH0, hBeqF, Bool.false_eq_true, ↓reduceIte] at hCall hExitArgs ⊢
    rw [hExitArgs]
    have hEqEval :
        ([.ptr 0 (28896 + 128 * idx.val), .val (.int .w64 rHatPtr),
          .val v0, .val v1, .ptr 0 12880, .val v2, .val v3, .val v4, .val v5, .val v6, .ptr 1 72,
          .val v7, .val v8, .val v9, .val v10, .val v11, .val v12, .val v13, .val v14, .val v15,
          .val v16, .val v17, .val v18, .val v19, .val v20, .val v21, .val v22, .val v23] :
          List SymVal).map (SymVal.eval bases) =
          [.int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)), .int .w64 rHatPtr,
           v0, v1, .int .w64 (ab 0 + 12880#64), v2, v3, v4, v5, v6, .int .w64 (ab 0 + 33056#64),
           v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23] := by
        simp only [List.map, symVal_eval_val, symVal_eval_ptr, bases, one_ne_zero, ↓reduceIte, hX29]
    rw [hEqEval]; exact hCall

/-- Exact 27 entry arguments to `b166` at outer iteration `idx : Fin 4`. -/
private def rB166Args (stackBase zetaBase : BitVec 64) (idx : Fin 4) : List Val :=
  [.int .w64 (stackBase + BitVec.ofNat 64 (28896 + 128 * idx.val)),
   .int .w64 (stackBase + BitVec.ofNat 64 (24784 + 512 * idx.val)),
   .int .w64 411#64, .int .w64 8859#64,
   .int .w64 (stackBase + 12880#64), .int .w64 zetaBase,
   .int .w64 18426#64, .int .w64 37463#64,
   .int .w64 1017#64, .int .w64 24313#64,
   .int .w64 (stackBase + 33056#64), .int .w64 55004#64,
   .int .w64 732#64, .int .w64 608#64,
   .int .w64 26675#64, .int .w64 63965#64,
   .int .w64 49373#64, .int .w64 62209#64,
   .int .w64 (BitVec.ofNat 64 idx.val), .int .w64 20159#64,
   .int .w64 8800#64, .int .w64 64434#64,
   .int .w64 63934#64, .int .w64 21438#64,
   .int .w64 39294#64, .int .w64 64855#64,
   .int .w64 63994#64]

/-- Exact 28 entry arguments to `b173` at outer iteration `idx : Fin 4`. -/
private def rB173Args (stackBase zetaBase : BitVec 64) (idx : Fin 4) : List Val :=
  [.int .w64 (stackBase + BitVec.ofNat 64 (28896 + 128 * idx.val)),
   .int .w64 (stackBase + BitVec.ofNat 64 (24784 + 512 * idx.val)),
   .int .w64 411#64, .int .w64 8859#64,
   .int .w64 (stackBase + 12880#64), .int .w64 zetaBase,
   .int .w64 18426#64, .int .w64 37463#64,
   .int .w64 1017#64, .int .w64 24313#64,
   .int .w64 (stackBase + 33056#64), .int .w64 55004#64,
   .int .w64 732#64, .int .w64 608#64,
   .int .w64 26675#64, .int .w64 63965#64,
   .int .w64 49373#64, .int .w64 62209#64,
   .int .w64 (BitVec.ofNat 64 idx.val), .int .w64 20159#64,
   .int .w64 (BitVec.ofNat 64 (idx.val + 1)),
   .int .w64 8800#64, .int .w64 64434#64,
   .int .w64 63934#64, .int .w64 21438#64,
   .int .w64 39294#64, .int .w64 64855#64,
   .int .w64 63994#64]

set_option maxHeartbeats 400000 in
/-- `b166..b172 -> b173`: zeroes `[12880..13392)` and computes `neonCbd2Poly16 prfI` into `[12880..13392)`. -/
private theorem rCbd2_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {stack prfI : List (BitVec 8)} (idx : Fin 4)
    (hStackLen : stack.length = 32992) (hCst : stackHasCbd2Csts stack)
    (hPrfLen : prfI.length = 128)
    (hPrf : (stack.drop (28896 + 128 * idx.val)).take 128 = prfI)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      (∀ k : Fin 32,
        (stack'.drop (12880 + 16 * k.val)).take 16 =
          Val.encodeLE .w128 (.v128
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
              (neonCbd2Poly16 prfI) k))) →
      (∀ j < 32992,
        ¬(1728 ≤ j ∧ j < 2128) →
        ¬(12880 ≤ j ∧ j < 13392) →
        ¬(32984 ≤ j ∧ j < 32992) →
        stack'[j]? = stack[j]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 173 (rB173Args (ab 0) (envCtx.symAddr 36) idx) (initRegs (keptAllocaPlan 32992))) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 166 (rB166Args (ab 0) (envCtx.symAddr 36) idx) (initRegs (keptAllocaPlan 32992)) := by
  let bs0 := stack.take 32976
  let mid8 := (stack.drop 32976).take 8
  let spill0 := stack.drop 32984
  have hBs0Len : bs0.length = 32976 := by simp [bs0, hStackLen]
  have hMid8Len : mid8.length = 8 := by simp [mid8, hStackLen]
  have hSpill0Len : spill0.length = 8 := by simp [spill0, hStackLen]
  have hCst0 : stackHasCbd2Csts bs0 := by
    intro k v hK
    have hkLt : 16 * k + 16 ≤ 32976 := by
      have := cbd2CstChunk_bounds hK; omega
    rw [list_slice_eq_of_getElem? (ys := stack) (fun j ha hb => by simp [bs0, List.getElem?_take_of_lt (by omega : j < 32976)])]
    exact hCst k v hK
  have hPrf0 : (bs0.drop (28896 + 128 * idx.val)).take 128 = prfI := by
    rw [list_slice_eq_of_getElem? (ys := stack) (fun j ha hb => by simp [bs0, List.getElem?_take_of_lt (by omega : j < 32976)])]
    exact hPrf
  -- Step 1: b166 -> b167 on [bs0] framing mid8 ∗ spill0 ∗ F
  let Stop167 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ bs1 : List (BitVec 8),
      out = .jump 167
        ([.int .w64 0#64, .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (24784 + 512 * idx.val)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
          .int .w64 411#64, .int .w64 8859#64,
          .int .w64 (ab 0 + 12880#64), .int .w64 (envCtx.symAddr 36),
          .int .w64 18426#64, .int .w64 37463#64,
          .int .w64 1017#64, .int .w64 24313#64,
          .int .w64 (ab 0 + 33056#64), .int .w64 55004#64,
          .int .w64 732#64, .int .w64 608#64,
          .int .w64 26675#64, .int .w64 63965#64,
          .int .w64 49373#64, .int .w64 62209#64,
          .int .w64 (BitVec.ofNat 64 idx.val), .int .w64 20159#64,
          .int .w64 (BitVec.ofNat 64 (idx.val + 1)),
          .int .w64 8800#64, .int .w64 64434#64,
          .int .w64 63934#64, .int .w64 21438#64,
          .int .w64 39294#64, .int .w64 64855#64,
          .int .w64 63994#64]) (initRegs (keptAllocaPlan 32992)) ∧
      m' = [.init (ab 0) .full bs1] ∧
      bs1.length = 32976 ∧
      (∀ j < 32976, ¬(12880 ≤ j ∧ j < 13392) → bs1[j]? = bs0[j]?)
  have hReach166 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase Stop167 166 (rB166Args (ab 0) (envCtx.symAddr 36) idx)
      (initRegs (keptAllocaPlan 32992)) [.init (ab 0) .full bs0] arm64BufRawSem := by
    let f0 : Nat → BitVec 128 := fun k => word128OfBytesLE bs0 (16 * k)
    let sb0 : SymBuf := { base := ab 0, len := 32976, chunk16 := some f0 }
    have hMatch0 : SymBufsMatch [sb0] [.init (ab 0) .full bs0] := by
      refine symBufsMatch_cons ?_ symBufsMatch_nil
      have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bs0) (f := f0)
        (by omega) (fun k hk => by
          simpa [Val.encodeLE, f0] using (leBytes128_word128_slice (bs := bs0) (off := 16 * k) hk).symm)
      simpa [sb0, hBs0Len] using hInit
    let prfOff := 28896 + 128 * idx.val
    let rHatPtr := ab 0 + BitVec.ofNat 64 (24784 + 512 * idx.val)
    let iVal := BitVec.ofNat 64 idx.val
    rcases b166_step_split (ab 0) (envCtx.symAddr 36) f0 prfOff rHatPtr iVal with
      ⟨h166pre, e166, sb1, h166post, hB1, hD1, hL1, hCh1, hK1, hA1⟩
    have hBlk166 : mlkemV5KyberEnc_l1.blocks[166]? = some (mlkemV5KyberEnc_l1.blocks[166]!) := rfl
    have hTerm166 : (mlkemV5KyberEnc_l1.blocks[166]!).term =
        .br 167 [36, 66, 65, 32, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54,
          53, 52, 51, 50, 49, 48, 47, 34, 46, 45, 44, 43, 42, 41, 40] := rfl
    have hOps166 : (promoteBlock Mem2RegPlan.empty 166 (mlkemV5KyberEnc_l1.blocks[166]!)).ops =
        ((blkOps 166).take 7).map .orig ++
          (.orig (.pure (.bin .or .w64) [0, 33]) :: (((blkOps 166).drop 8).map .orig ++ [])) := rfl
    have hBases0 : ∀ (i : Nat) (sb : SymBuf), ([sb0] : List SymBuf)[i]? = some sb → sb.base = (fun _ => ab 0) i := by
      intro i sb h; cases i with | zero => cases h; rfl | succ n => cases h
    have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
        sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
    have hAlloca : ∀ slot sv, byteAllocaMap slot = some sv →
        sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => cases h; rfl | succ n => cases h
    let sargs166 : List SymVal :=
      [.ptr 0 prfOff, .val (.int .w64 rHatPtr),
       .val (.int .w64 411#64), .val (.int .w64 8859#64),
       .ptr 0 12880, .val (.int .w64 (envCtx.symAddr 36)),
       .val (.int .w64 18426#64), .val (.int .w64 37463#64),
       .val (.int .w64 1017#64), .val (.int .w64 24313#64),
       .ptr 0 33056, .val (.int .w64 55004#64),
       .val (.int .w64 732#64), .val (.int .w64 608#64),
       .val (.int .w64 26675#64), .val (.int .w64 63965#64),
       .val (.int .w64 49373#64), .val (.int .w64 62209#64),
       .val (.int .w64 iVal), .val (.int .w64 20159#64),
       .val (.int .w64 8800#64), .val (.int .w64 64434#64),
       .val (.int .w64 63934#64), .val (.int .w64 21438#64),
       .val (.int .w64 39294#64), .val (.int .w64 64855#64),
       .val (.int .w64 63994#64)]
    have hArgs166 : sargs166.map (SymVal.eval (fun _ => ab 0)) = rB166Args (ab 0) (envCtx.symAddr 36) idx := by
      simp only [sargs166, rB166Args, List.map, symVal_eval_val, symVal_eval_ptr, prfOff, rHatPtr, iVal]
    rw [← hArgs166]
    refine BufReaches.step_blk_eq hBlk166 hOps166 ?_
    rw [← List.map_reverse]
    refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast hBases0 hSym hAlloca h166pre hMatch0 ?_
    intro m7 hMatch7
    let e7 : List SymVal :=
      [.val (.int .w64 0#64), .val (.int .w64 (iVal + 1#64)),
       .val (.int .w64 1#64), .val (.int .w64 0#64), .val (.int .w64 0#64),
       .val (.int .w64 0#64), .val (.v128 0#128)] ++ sargs166.reverse
    have hOr0 : envGet (e7.map (SymVal.eval (fun _ => ab 0))) 0 = .int .w64 0#64 := rfl
    have hOr1 : envGet (e7.map (SymVal.eval (fun _ => ab 0))) 33 =
        .int .w64 (ab 0 + BitVec.ofNat 64 prfOff) := by
      simp [e7, sargs166, envGet, SymVal.eval, prfOff]
    refine bufFuncMReaches_pure_or_zero_l hOr0 hOr1 ?_
    have hPre8Eq : (.int .w64 (ab 0 + BitVec.ofNat 64 prfOff) ::
        (e7.map (SymVal.eval (fun _ => ab 0)))) =
        ((SymVal.ptr 0 prfOff :: e7).map (SymVal.eval (fun _ => ab 0))) := by
      simp [SymVal.eval, prfOff]
    rw [hPre8Eq]
    refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast hBases0 hSym hAlloca h166post hMatch7 ?_
    intro m1 hMatch1
    simp only [evalPromotedOps, hTerm166, evalPromotedTerm]
    refine BufFuncMReaches.ret ?_
    have hListEval : envGetList (e166.map (SymVal.eval (fun _ => ab 0)))
        [36, 66, 65, 32, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54,
         53, 52, 51, 50, 49, 48, 47, 34, 46, 45, 44, 43, 42, 41, 40] =
        ([36, 66, 65, 32, 64, 63, 62, 61, 60, 59, 58, 57, 56, 55, 54,
          53, 52, 51, 50, 49, 48, 47, 34, 46, 45, 44, 43, 42, 41, 40].map (symEnvGet e166)).map
          (SymVal.eval (fun _ => ab 0)) := by
      simp only [envGetList, List.map_map]
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases e166[v]? <;> rfl
    rw [hListEval, hA1]
    rcases symBufsMatch_cons_elim hMatch1 with ⟨c1, rest1, rfl, hM1, hNil1⟩
    have hRest1 : rest1 = [] := symBufsMatch_nil_elim hNil1
    subst hRest1
    rcases hM1 with ⟨bs1, hCell1, hBs1Len, hLenLe1, hConst1, hC16_1, hC8_1, hCh16_1⟩
    have hM1' : sb1.Matches (.init (ab 0) .full bs1) :=
      ⟨bs1, by rw [hB1, hD1], hBs1Len, hLenLe1, hConst1, hC16_1, hC8_1, hCh16_1⟩
    rw [hCell1, hB1, hD1]
    have hBs1Len' : bs1.length = 32976 := by rw [hBs1Len, hL1]
    have hI1Eq : iVal + 1#64 = BitVec.ofNat 64 (idx.val + 1) := by
      dsimp only [iVal]; rw [← BitVec.ofNat_add]
    refine BufReaches.done _ _ _ _ ⟨bs1, ?_, rfl, hBs1Len', ?_⟩
    · simp only [List.map, symVal_eval_val, symVal_eval_ptr, hI1Eq, prfOff, rHatPtr, iVal]
    · intro j hIdx hNot
      have hMiss : lookupNat sb1.cache16 (16 * (j / 16)) = none := by
        refine lookupNat_none_of_all (P := fun k => 12880 ≤ k && k < 13392) hK1 ?_
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      exact symBuf_matches_chunk16_byte hM1' hCh1 (by omega) (by rw [hL1]) (fun k _ => rfl)
        (by rw [hL1]; exact hIdx) hMiss
  have hReach166K := MlKemV5BufSim.bufReaches_keptAllocaPlan (sz := 32992) hReach166
  have hSplitPre : ptsTo (ab 0) .full stack ∗ F =
      interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs0] ∗
        (ptsTo (ab 0 + 32976#64) .full mid8 ∗ ptsTo (ab 0 + 32984#64) .full spill0 ∗ F) := by
    have h3 := ptsTo_split_32976_8_8_nb (base := ab 0) hStackLen
    simp only [interpBufMem, interpBufCell]
    change ptsTo (ab 0) .full stack ∗ F =
      (ptsTo (ab 0) .full bs0 ∗ AtomSep.emp) ∗
        (ptsTo (ab 0 + 32976#64) .full mid8 ∗ ptsTo (ab 0 + 32984#64) .full spill0 ∗ F)
    rw [AtomSep.sepConj_emp, h3, AtomSep.sepConj_assoc, AtomSep.sepConj_assoc]
  rw [hSplitPre]
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach166K ?_ ?_
  · intro nb nvs nrs m1 hStop1
    rcases hStop1 with ⟨bs1, hOut1, rfl, hBs1Len, hPres1⟩
    cases hOut1
    have hCst1 : stackHasCbd2Csts bs1 := by
      intro k v hK
      have hkLt : 16 * k + 16 ≤ 32976 ∧ 16 * k + 16 ≤ 12880 := by
        have := cbd2CstChunk_bounds hK; omega
      rw [list_slice_eq_of_getElem? (ys := bs0) (fun j ha hb => hPres1 j (by omega) (by omega))]
      exact hCst0 k v hK
    have hPrf1 : (bs1.drop (28896 + 128 * idx.val)).take 128 = prfI := by
      rw [list_slice_eq_of_getElem? (ys := bs0) (fun j ha hb => hPres1 j (by omega) (by omega))]
      exact hPrf0
    -- Step 2: b167..b172 (half 0 + half 1) -> b173 on [bs1, spill0] framing mid8 ∗ F
    let Stop173 : StepOutcome → BufMem → Prop := fun out m' =>
      ∃ bs3 spill3 : List (BitVec 8),
        out = .jump 173 (rB173Args (ab 0) (envCtx.symAddr 36) idx) (initRegs (keptAllocaPlan 32992)) ∧
        m' = [.init (ab 0) .full bs3, .init (ab 0 + 32984#64) .full spill3] ∧
        bs3.length = 32976 ∧ spill3.length = 8 ∧
        (∀ k : Fin 32,
          (bs3.drop (12880 + 16 * k.val)).take 16 =
            Val.encodeLE .w128 (.v128
              (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
                (neonCbd2Poly16 prfI) k))) ∧
        (∀ j < 32976, ¬(1728 ≤ j ∧ j < 2128) → ¬(12880 ≤ j ∧ j < 13392) → bs3[j]? = bs1[j]?)
    have hReach167 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
        envCtx.symAddr ab cfg.tlsBase Stop173 167
        ([.int .w64 0#64, .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (24784 + 512 * idx.val)),
          .int .w64 (ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)),
          .int .w64 411#64, .int .w64 8859#64,
          .int .w64 (ab 0 + 12880#64), .int .w64 (envCtx.symAddr 36),
          .int .w64 18426#64, .int .w64 37463#64,
          .int .w64 1017#64, .int .w64 24313#64,
          .int .w64 (ab 0 + 33056#64), .int .w64 55004#64,
          .int .w64 732#64, .int .w64 608#64,
          .int .w64 26675#64, .int .w64 63965#64,
          .int .w64 49373#64, .int .w64 62209#64,
          .int .w64 (BitVec.ofNat 64 idx.val), .int .w64 20159#64,
          .int .w64 (BitVec.ofNat 64 (idx.val + 1)),
          .int .w64 8800#64, .int .w64 64434#64,
          .int .w64 63934#64, .int .w64 21438#64,
          .int .w64 39294#64, .int .w64 64855#64,
          .int .w64 63994#64])
        (initRegs (keptAllocaPlan 32992))
        [.init (ab 0) .full bs1, .init (ab 0 + 32984#64) .full spill0] arm64BufRawSem := by
      have hHalf0In : (bs1.drop (28896 + 128 * idx.val + 64 * (0 : Fin 2).val)).take 64 = prfI.take 64 := by
        have hT : ((bs1.drop (28896 + 128 * idx.val)).take 128).take 64 =
            (bs1.drop (28896 + 128 * idx.val)).take 64 := by rw [List.take_take]; rfl
        rw [← hPrf1, hT]; rfl
      refine rHalf_bufReaches idx 0 hBs1Len hSpill0Len hCst1 hHalf0In (by simp [hPrfLen]) ?_
      intro bs2 spill2 hBs2Len hSpill2Len hOut0 hPres2
      simp only [Fin.val_zero, ↓reduceIte]
      have hCst2 : stackHasCbd2Csts bs2 := by
        intro k v hK
        have hkBnd : 16 * k + 16 ≤ 32976 ∧ ¬(1728 ≤ 16 * k ∧ 16 * k < 2128) ∧ 16 * k + 16 ≤ 12880 := by
          have := cbd2CstChunk_bounds hK; omega
        rw [list_slice_eq_of_getElem? (ys := bs1) (fun j ha hb => hPres2 j (by omega) (by omega) (by omega))]
        exact hCst1 k v hK
      have hPrf2 : (bs2.drop (28896 + 128 * idx.val)).take 128 = prfI := by
        rw [list_slice_eq_of_getElem? (ys := bs1) (fun j ha hb => hPres2 j (by omega) (by omega) (by omega))]
        exact hPrf1
      have hHalf1In : (bs2.drop (28896 + 128 * idx.val + 64 * (1 : Fin 2).val)).take 64 = prfI.drop 64 := by
        have hD : ((bs2.drop (28896 + 128 * idx.val)).take 128).drop 64 =
            (bs2.drop (28896 + 128 * idx.val + 64)).take 64 := by rw [List.drop_take, List.drop_drop]
        rw [← hPrf2, hD]; rfl
      refine rHalf_bufReaches idx 1 hBs2Len hSpill2Len hCst2 hHalf1In (by simp [hPrfLen]) ?_
      intro bs3 spill3 hBs3Len hSpill3Len hOut1 hPres3
      simp only [Fin.val_one, one_ne_zero, ↓reduceIte]
      refine BufReaches.done _ _ _ _ ⟨bs3, spill3, rfl, rfl, hBs3Len, hSpill3Len, ?_, ?_⟩
      · intro k
        rw [← Decaps768ReencNoiseCbdPure.hwCbd2Full_eq_polyVec128 prfI k]
        split_ifs with hk
        · have hKeep : (bs3.drop (12880 + 16 * k.val)).take 16 = (bs2.drop (12880 + 16 * k.val)).take 16 :=
            list_slice_eq_of_getElem? (fun j ha hb => hPres3 j (by omega) (by omega) (by omega))
          rw [hKeep]
          simpa using hOut0 ⟨k.val, hk⟩
        · have hEq2 : 12880 + 16 * k.val = 12880 + 256 * 1 + 16 * (k.val - 16) := by omega
          rw [hEq2]
          exact hOut1 ⟨k.val - 16, by omega⟩
      · intro j hIdx hN1 hN2
        rw [hPres3 j hIdx hN1 (by omega), hPres2 j hIdx hN1 (by omega)]
    have hReach167K := MlKemV5BufSim.bufReaches_keptAllocaPlan (sz := 32992) hReach167
    have hReassoc : interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs1] ∗
        (ptsTo (ab 0 + 32976#64) .full mid8 ∗ ptsTo (ab 0 + 32984#64) .full spill0 ∗ F) =
        interpBufMem arm64V4Arch.logic [.init (ab 0) .full bs1, .init (ab 0 + 32984#64) .full spill0] ∗
          (ptsTo (ab 0 + 32976#64) .full mid8 ∗ F) := by
      simp only [interpBufMem, interpBufCell]
      change (ptsTo (ab 0) .full bs1 ∗ AtomSep.emp) ∗
          (ptsTo (ab 0 + 32976#64) .full mid8 ∗ ptsTo (ab 0 + 32984#64) .full spill0 ∗ F) =
        (ptsTo (ab 0) .full bs1 ∗ (ptsTo (ab 0 + 32984#64) .full spill0 ∗ AtomSep.emp)) ∗
          (ptsTo (ab 0 + 32976#64) .full mid8 ∗ F)
      simp only [AtomSep.sepConj_emp]
      sep_perm
    rw [hReassoc]
    refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach167K ?_ ?_
    · intro nb2 nvs2 nrs2 m2 hStop2
      rcases hStop2 with ⟨bs3, spill3, hOut2, rfl, hBs3Len, hSpill3Len, hPoly3, hPres3⟩
      cases hOut2
      let stack' := bs3 ++ mid8 ++ spill3
      have hStack'Len : stack'.length = 32992 := by simp [stack', hBs3Len, hMid8Len, hSpill3Len]
      have hJoin : interpBufMem arm64V4Arch.logic
            [.init (ab 0) .full bs3, .init (ab 0 + 32984#64) .full spill3] ∗
            (ptsTo (ab 0 + 32976#64) .full mid8 ∗ F) = ptsTo (ab 0) .full stack' ∗ F := by
        have h3 := ptsTo_split_32976_8_8_nb (base := ab 0) hStack'Len
        have hT1 : stack'.take 32976 = bs3 := by
          simp [stack', List.append_assoc, hBs3Len]
        have hT2 : (stack'.drop 32976).take 8 = mid8 := by
          simp [stack', List.append_assoc, hBs3Len, hMid8Len]
        have hT3 : stack'.drop 32984 = spill3 := by
          simp only [stack']
          rw [List.drop_append_of_le_length (by simp [hBs3Len, hMid8Len]),
            List.drop_of_length_le (by simp [hBs3Len, hMid8Len]), List.nil_append]
        rw [hT1, hT2, hT3] at h3
        simp only [interpBufMem, interpBufCell]
        change (ptsTo (ab 0) .full bs3 ∗ (ptsTo (ab 0 + 32984#64) .full spill3 ∗ AtomSep.emp)) ∗
            (ptsTo (ab 0 + 32976#64) .full mid8 ∗ F) = ptsTo (ab 0) .full stack' ∗ F
        rw [AtomSep.sepConj_emp, h3]
        sep_perm
      rw [hJoin]
      refine hCont stack' hStack'Len ?_ ?_
      · intro k
        rw [show (stack'.drop (12880 + 16 * k.val)).take 16 = (bs3.drop (12880 + 16 * k.val)).take 16 by
          simp only [stack', List.append_assoc]
          rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hBs3Len]; omega)]]
        exact hPoly3 k
      · intro j hIdx hN1 hN2 hN3
        by_cases hLt : j < 32976
        · rw [show stack'[j]? = bs3[j]? by simp [stack', List.append_assoc, List.getElem?_append_left, hBs3Len, hLt]]
          rw [hPres3 j hLt hN1 hN2, hPres1 j hLt hN2]
          simp [bs0, List.getElem?_take_of_lt hLt]
        · have hMid : 32976 ≤ j ∧ j < 32984 := by omega
          have hEqM : stack'[j]? = mid8[j - 32976]? := by
            simp only [stack', List.append_assoc]
            rw [List.getElem?_append_right (by omega), hBs3Len, List.getElem?_append_left (by omega)]
          rw [hEqM]
          simp [mid8, List.getElem?_take_of_lt (show j - 32976 < 8 by omega),
            List.getElem?_drop, show 32976 + (j - 32976) = j by omega]
    · intro _ _ _ hStop2; rcases hStop2 with ⟨_, _, hOut2, _⟩; cases hOut2
  · intro _ _ _ hStop1; rcases hStop1 with ⟨_, hOut1, _⟩; cases hOut1

private theorem chunkWithOv_cbd2Cst_eq_24768 {bs : List (BitVec 8)}
    (hLen : bs.length = 24768) (hCst : stackHasCbd2Csts bs) :
    chunkWithOv (fun k => word128OfBytesLE bs (16 * k)) cbd2CstChunk =
      (fun k => word128OfBytesLE bs (16 * k)) := by
  funext k
  unfold chunkWithOv
  cases hK : cbd2CstChunk k with
  | none => rfl
  | some v =>
    have hkLt : 16 * k + 16 ≤ 24768 := by
      have := cbd2CstChunk_bounds hK; omega
    have hSl := hCst k v hK
    have h1 := leBytes128_word128_slice (bs := bs) (off := 16 * k) (by omega)
    have hEq := h1.trans hSl
    change leBytes128 (word128OfBytesLE bs (16 * k)) = leBytes128 v at hEq
    have hW := congrArg (fun l => word128OfBytesLE l 0) hEq
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128] using hW.symm

set_option maxHeartbeats 600000 in
private theorem blk178_eq : mlkemV5KyberEnc_l1.blocks[178]? = some (mlkemV5KyberEnc_l1.blocks[178]!) :=
  blocks_getElem?_eq 178 (by decide)

private theorem ops178_eq : (promoteBlock Mem2RegPlan.empty 178 (mlkemV5KyberEnc_l1.blocks[178]!)).ops =
    ((blkOps 178).take 30).map .orig ++
      (.orig (.pure (.bin .add .w64) [4, 0]) :: (((blkOps 178).drop 31).map .orig ++ [])) := rfl

private theorem term178_eq : (mlkemV5KyberEnc_l1.blocks[178]!).term =
    .br 179 [136, 135, 134, 5, 132, 131, 130, 129, 128, 127, 126, 125, 124, 122, 7,
      119, 118, 117, 44, 35, 64, 113, 36, 16, 109, 108, 75, 107, 106, 105,
      1, 50, 12, 17, 100, 99, 98, 97, 9, 2, 8, 0, 18, 19, 89, 88, 87, 86,
      47, 84, 83, 82, 81, 80, 79, 78, 77, 76] := rfl

private theorem term191_eq : (mlkemV5KyberEnc_l1.blocks[191]!).term =
    .condBr 0 166 [102, 101, 100, 99, 98, 97, 96, 95, 94, 93, 92, 90, 86, 85,
      69, 68, 67, 66, 1, 64, 62, 61, 60, 59, 58, 57, 56] 192 [97, 92] := rfl

private theorem fwd1To5Step_elim {base polyBase rHatPtrVal iVal : BitVec 64} {f : Nat → BitVec 128}
    {d0 d5 d10 d19 d20 : SymVal}
    {e178a : List SymVal} {bufs178a : List SymBuf} {sargs186 : List SymVal} {bufs186 : List SymBuf}
    (h : fwd1To5Step base polyBase rHatPtrVal iVal f d0 d5 d10 d19 d20 =
      some (e178a, bufs178a, sargs186, bufs186)) :
    ∃ sargs178 bufs178 e178b bufs178b,
      MlKemV5BufSim.runBrChain mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 5 173
        [d0, .val (.int .w64 rHatPtrVal),
         .val (.int .w64 411#64), .val (.int .w64 8859#64),
         .ptr 0 12880, d5,
         .val (.int .w64 18426#64), .val (.int .w64 37463#64),
         .val (.int .w64 1017#64), .val (.int .w64 24313#64),
         d10, .val (.int .w64 55004#64),
         .val (.int .w64 732#64), .val (.int .w64 608#64),
         .val (.int .w64 26675#64), .val (.int .w64 63965#64),
         .val (.int .w64 49373#64), .val (.int .w64 62209#64),
         .val (.int .w64 iVal), d19, d20,
         .val (.int .w64 8800#64), .val (.int .w64 64434#64),
         .val (.int .w64 63934#64), .val (.int .w64 21438#64),
         .val (.int .w64 39294#64), .val (.int .w64 64855#64),
         .val (.int .w64 63994#64)]
        [{ base := base, len := 24768, chunk16 := some (chunkWithOv f cbd2CstChunk) },
         { base := polyBase, len := 512 }] = some (178, sargs178, bufs178) ∧
      stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 178).take 30) sargs178.reverse bufs178 =
        some (e178a, bufs178a) ∧
      stepMlKemOpsFast (fun _ => none) byteAllocaMap ((blkOps 178).drop 31) (.ptr 1 0 :: e178a) bufs178a =
        some (e178b, bufs178b) ∧
      MlKemV5BufSim.runBrChain mlkemV5KyberEnc_l1 (fun _ => none) byteAllocaMap 7 179
        ([136, 135, 134, 5, 132, 131, 130, 129, 128, 127, 126, 125, 124, 122, 7,
          119, 118, 117, 44, 35, 64, 113, 36, 16, 109, 108, 75, 107, 106, 105,
          1, 50, 12, 17, 100, 99, 98, 97, 9, 2, 8, 0, 18, 19, 89, 88, 87, 86,
          47, 84, 83, 82, 81, 80, 79, 78, 77, 76].map (symEnvGet e178b)) bufs178b =
        some (186, sargs186, bufs186) := by
  dsimp only [fwd1To5Step] at h
  rw [runBrChainForced_eq] at h
  split at h
  · rename_i sargs178 bufs178 hC1
    rw [strictSymValList_eq] at h
    split at h
    · rename_i e178a' bufs178a' hC2
      split at h
      · rename_i e178b bufs178b hC3
        rw [runBrChainForced_eq] at h
        split at h
        · rename_i sargs186' bufs186' hC4
          cases h
          exact ⟨sargs178, bufs178, e178b, bufs178b, hC1, hC2, hC3, hC4⟩
        · cases h
      · cases h
    · cases h
  · cases h

private theorem b189To191Step_elim {polyBase prfPtrVal rHatPtrVal : BitVec 64} {f : Nat → BitVec 128}
    {d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d21 d22 d23 d24 d25 d26 d27 : SymVal}
    {idxNext : BitVec 64} {e191 : List SymVal} {sbsOut : List SymBuf}
    (h : b189To191Step polyBase prfPtrVal rHatPtrVal f
      d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d21 d22 d23 d24 d25 d26 d27 idxNext =
      some (e191, sbsOut)) :
    ∃ sargs191 bufs191,
      MlKemV5BufSim.runBrChain mlkemV5KyberEnc_l1 (fun _ => none) (fun _ => none) 2 189
        [.val (.int .w64 prfPtrVal), .val (.int .w64 rHatPtrVal),
         d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17,
         .ptr 0 0, .val (.int .w64 20159#64), .val (.int .w64 idxNext),
         d21, d22, d23, d24, d25, d26, d27]
        [{ base := polyBase, len := 512, chunk16 := some f }] = some (191, sargs191, bufs191) ∧
      stepMlKemOpsFast (fun _ => none) (fun _ => none) (blkOps 191) sargs191.reverse bufs191 =
        some (e191, sbsOut) := by
  dsimp only [b189To191Step] at h
  rw [runBrChainForced_eq] at h
  split at h
  · rename_i sargs191 bufs191 hC
    rw [strictSymValList_eq] at h
    exact ⟨sargs191, bufs191, hC, h⟩
  · cases h

private theorem rFwd_sep_split0 (A B C D Z F : SepProp) :
    ((A ∗ B ∗ C ∗ D) ∗ Z ∗ F) = ((A ∗ C) ∗ (B ∗ D ∗ Z ∗ F)) := by
  sep_perm

private theorem rFwd_sep_re186 (A B C D Z F : SepProp) :
    ((A ∗ C) ∗ (B ∗ D ∗ Z ∗ F)) = ((C ∗ Z) ∗ (A ∗ B ∗ D ∗ F)) := by
  sep_perm

private theorem rFwd_sep_re187 (A B C D Z F : SepProp) :
    ((C ∗ Z) ∗ (A ∗ B ∗ D ∗ F)) = (A ∗ (C ∗ Z ∗ B ∗ D ∗ F)) := by
  sep_perm

private theorem rFwd_sep_re188 (A B C D Z F : SepProp) :
    (A ∗ (C ∗ Z ∗ B ∗ D ∗ F)) = ((C ∗ Z) ∗ (A ∗ B ∗ D ∗ F)) := by
  sep_perm

private theorem rFwd_sep_re189 (A B C D Z F : SepProp) :
    ((C ∗ Z) ∗ (A ∗ B ∗ D ∗ F)) = (C ∗ (A ∗ B ∗ D ∗ Z ∗ F)) := by
  sep_perm

private theorem rFwd_sep_join5 (A B C D Z F : SepProp) :
    (C ∗ (A ∗ B ∗ D ∗ Z ∗ F)) = ((A ∗ B ∗ C ∗ D) ∗ Z ∗ F) := by
  sep_perm

/-- `b173..b191 -> b166/b192`: full 7-layer FwdNTT + Barrett reduction of `p0` from `[12880..13392)`
    into `[24768 + 512 * idx .. +512)`, framing all other stack slices outside `[1728..2128)`. -/
private theorem rFwdNtt_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {stack : List (BitVec 8)} {p0 : Poly16} (idx : Fin 4)
    (hStackLen : stack.length = 32992) (hCst : stackHasCbd2Csts stack)
    (hp0 : p0.size = 256)
    (hIn : ∀ k : Fin 32,
      (stack.drop (12880 + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 k)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      (stack'.drop (24768 + 512 * idx.val)).take 512 =
        Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 p0) →
      (∀ j < 32992,
        ¬(1728 ≤ j ∧ j < 2128) →
        ¬(24768 + 512 * idx.val ≤ j ∧ j < 24768 + 512 * idx.val + 512) →
        stack'[j]? = stack[j]?) →
      (ptsTo (ab 0) .full stack' ∗
        ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
        if hLt : idx.val < 3 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
            post tailPost 166 (rB166Args (ab 0) (envCtx.symAddr 36) ⟨idx.val + 1, by omega⟩)
            (initRegs (keptAllocaPlan 32992))
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
            post tailPost 192 [.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)]
            (initRegs (keptAllocaPlan 32992))) :
    (ptsTo (ab 0) .full stack ∗
      ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 173 (rB173Args (ab 0) (envCtx.symAddr 36) idx)
        (initRegs (keptAllocaPlan 32992)) := by
  let polyOff := 24768 + 512 * idx.val
  let polyBase := ab 0 + BitVec.ofNat 64 polyOff
  let prfPtr := ab 0 + BitVec.ofNat 64 (28896 + 128 * idx.val)
  let rHatPtr := ab 0 + BitVec.ofNat 64 (24784 + 512 * idx.val)
  let zetaBase := envCtx.symAddr 36
  let bsLow0 := stack.take 24768
  let prePoly := (stack.drop 24768).take (polyOff - 24768)
  let poly0 := (stack.drop polyOff).take 512
  let postPoly := stack.drop (polyOff + 512)
  have hBsLow0Len : bsLow0.length = 24768 := by simp [bsLow0, hStackLen]
  have hPreLen : prePoly.length = polyOff - 24768 := by simp [prePoly, hStackLen]; omega
  have hPoly0Len : poly0.length = 512 := by simp [poly0, hStackLen]; omega
  have hPostLen : postPoly.length = 32992 - (polyOff + 512) := by simp [postPoly, hStackLen]
  have hCstLow0 : stackHasCbd2Csts bsLow0 := by
    intro k v hK
    have hkLt : 16 * k + 16 ≤ 24768 := by
      have := cbd2CstChunk_bounds hK; omega
    rw [list_slice_eq_of_getElem? (ys := stack)
      (fun j ha hb => by simp [bsLow0, List.getElem?_take_of_lt (by omega : j < 24768)])]
    exact hCst k v hK
  have hRHatPtrEq : polyBase + 16#64 = rHatPtr := by
    dsimp only [polyBase, rHatPtr, polyOff]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24768 + 512 * idx.val + 16 = 24784 + 512 * idx.val by omega]
  let Fmid : SepProp :=
    ptsTo (ab 0 + 24768#64) .full prePoly ∗
    ptsTo (ab 0 + BitVec.ofNat 64 (polyOff + 512)) .full postPoly ∗
    ptsTo zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F
  have hSplit0 :
      (ptsTo (ab 0) .full stack ∗
        ptsTo zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) =
      interpBufMem arm64V4Arch.logic [.init (ab 0) .full bsLow0, .init polyBase .full poly0] ∗ Fmid := by
    have h4 := ptsTo_split_4slice (base := ab 0) polyOff hStackLen (by omega)
    simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, AtomSep.sepConj_emp, Fmid]
    rw [h4]
    exact rFwd_sep_split0 _ _ _ _ _ _
  -- Hop 1: b173..b185 -> b186 on [bsLow0, poly0]
  let v15 : Fin 32 → BitVec 128 :=
    Decaps768ReencNoiseNttPure.hwFwdStages1To5Vecs
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0)
  let b186Args : List Val :=
    [.int .w64 0#64, .int .w64 prfPtr, .int .w64 rHatPtr, .int .w64 (polyBase + 16#64),
     .int .w64 411#64, .int .w64 8859#64, .int .w64 (ab 0 + 12880#64), .int .w64 zetaBase,
     .int .w64 18426#64, .int .w64 37463#64, .int .w64 1017#64, .int .w64 24313#64,
     .int .w64 (ab 0 + 33056#64), .int .w64 55004#64, .int .w64 732#64, .int .w64 608#64,
     .v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0),
     .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
     .int .w64 26675#64, .int .w64 63965#64, .int .w64 49373#64, .int .w64 62209#64,
     .int .w64 polyBase, .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (idx.val + 1)),
     .int .w64 8800#64, .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64,
     .int .w64 39294#64, .int .w64 64855#64, .int .w64 63994#64]
  let Stop186 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ bsLow1 poly1 : List (BitVec 8),
      out = .jump 186 b186Args (initRegs (keptAllocaPlan 32992)) ∧
      m' = [.init (ab 0) .full bsLow1, .init polyBase .full poly1] ∧
      bsLow1.length = 24768 ∧ poly1.length = 512 ∧
      (∀ j < 24768, ¬(1728 ≤ j ∧ j < 2128) → bsLow1[j]? = bsLow0[j]?) ∧
      (∀ k : Fin 32, (poly1.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v15 k)))
  have hReach173 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase Stop186 173 (rB173Args (ab 0) zetaBase idx)
      (initRegs (keptAllocaPlan 32992))
      [.init (ab 0) .full bsLow0, .init polyBase .full poly0] arm64BufRawSem := by
    let f0 : Nat → BitVec 128 := fun k => word128OfBytesLE bsLow0 (16 * k)
    let bases : Nat → BitVec 64 := fun i => if i = 0 then ab 0 else polyBase
    let sb0 : SymBuf := { base := ab 0, len := 24768, chunk16 := some (chunkWithOv f0 cbd2CstChunk) }
    let sb1 : SymBuf := { base := polyBase, len := 512 }
    have hChunkEq : chunkWithOv f0 cbd2CstChunk = f0 := chunkWithOv_cbd2Cst_eq_24768 hBsLow0Len hCstLow0
    have hMatch0 : SymBufsMatch [sb0, sb1] [.init (ab 0) .full bsLow0, .init polyBase .full poly0] := by
      refine symBufsMatch_cons ?_ (symBufsMatch_cons ?_ symBufsMatch_nil)
      · have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bsLow0) (f := f0)
          (by omega) (fun k hk => by
            simpa [Val.encodeLE, f0] using (leBytes128_word128_slice (bs := bsLow0) (off := 16 * k) hk).symm)
        simpa [sb0, hChunkEq, hBsLow0Len] using hInit
      · simpa [sb1, hPoly0Len] using symBuf_matches_empty polyBase .full poly0 (by omega)
    have hBases : ∀ (i : Nat) (sb : SymBuf), ([sb0, sb1] : List SymBuf)[i]? = some sb → sb.base = bases i :=
      bases_pair sb0 sb1 (ab 0) polyBase rfl rfl
    have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
        sv.eval bases = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
    have hAlloca : ∀ slot sv, byteAllocaMap slot = some sv →
        sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => cases h; rfl | succ n => cases h
    rcases fwd1To5_step_core (ab 0) polyBase rHatPtr (BitVec.ofNat 64 idx.val) f0
      (.int .w64 prfPtr) (.int .w64 zetaBase) (.int .w64 (ab 0 + 33056#64))
      (.int .w64 20159#64) (.int .w64 (BitVec.ofNat 64 (idx.val + 1))) with
      ⟨e178a, bufs178a, sb0f, sb1f, hFwd, hE4, hE0, hB0f, hD0f, hL0f, hCh0f, hK0f, hB1f, hD1f, hL1f, hCopy1f⟩
    rcases fwd1To5Step_elim hFwd with ⟨sargs178, bufs178, e178b, bufs178b, hC1, hC2, hC3, hC4⟩
    have hArgs173 :
        ([.val (.int .w64 prfPtr), .val (.int .w64 rHatPtr),
          .val (.int .w64 411#64), .val (.int .w64 8859#64),
          .ptr 0 12880, .val (.int .w64 zetaBase),
          .val (.int .w64 18426#64), .val (.int .w64 37463#64),
          .val (.int .w64 1017#64), .val (.int .w64 24313#64),
          .val (.int .w64 (ab 0 + 33056#64)), .val (.int .w64 55004#64),
          .val (.int .w64 732#64), .val (.int .w64 608#64),
          .val (.int .w64 26675#64), .val (.int .w64 63965#64),
          .val (.int .w64 49373#64), .val (.int .w64 62209#64),
          .val (.int .w64 (BitVec.ofNat 64 idx.val)), .val (.int .w64 20159#64),
          .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))),
          .val (.int .w64 8800#64), .val (.int .w64 64434#64),
          .val (.int .w64 63934#64), .val (.int .w64 21438#64),
          .val (.int .w64 39294#64), .val (.int .w64 64855#64),
          .val (.int .w64 63994#64)] : List SymVal).map (SymVal.eval bases) =
        rB173Args (ab 0) zetaBase idx := by
      simp only [rB173Args, List.map, symVal_eval_val, symVal_eval_ptr, bases, ↓reduceIte, prfPtr, rHatPtr]
    rw [← hArgs173]
    have hBases178 := runBrChain_preserves_bases hC1 hBases
    refine MlKemV5BufSim.bufReaches_runBrChain 5 hBases hSym hAlloca hC1 hMatch0 ?_
    intro m178 hMatch178
    refine BufReaches.step_blk_eq blk178_eq ops178_eq ?_
    rw [← List.map_reverse]
    refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast hBases178 hSym hAlloca hC2 hMatch178 ?_
    intro m178a hMatch178a
    have hAdd4 : envGet (e178a.map (SymVal.eval bases)) 4 = .int .w64 (ab 0 + 24768#64) := by
      rw [MlKemV5BufSim.envGet_map_symVal, hE4]; simp [SymVal.eval, bases]
    have hAdd0 : envGet (e178a.map (SymVal.eval bases)) 0 =
        .int .w64 ((BitVec.ofNat 64 idx.val) <<< (9#64).toNat) := by
      rw [MlKemV5BufSim.envGet_map_symVal, hE0]; rfl
    refine bufFuncMReaches_pure_add_w64 hAdd4 hAdd0 ?_
    have hPtrSum : (ab 0 + 24768#64) + ((BitVec.ofNat 64 idx.val) <<< (9#64).toNat) = polyBase := by
      dsimp only [polyBase, polyOff]
      rw [BitVec.add_assoc]
      exact congrArg (ab 0 + ·) (by fin_cases idx <;> decide)
    rw [hPtrSum]
    have hPushPtr : (.int .w64 polyBase :: e178a.map (SymVal.eval bases)) =
        ((.ptr 1 0 :: e178a).map (SymVal.eval bases)) := by
      simp [symVal_eval_ptr0, bases]
    rw [hPushPtr]
    have hBases178a : ∀ (i : Nat) (sb : SymBuf), bufs178a[i]? = some sb → sb.base = bases i :=
      MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hC2 hBases178
    refine MlKemV5BufSim.bufFuncMReaches_of_stepMlKemOpsFast hBases178a hSym hAlloca hC3 hMatch178a ?_
    intro m178b hMatch178b
    simp only [evalPromotedOps, term178_eq, evalPromotedTerm]
    refine BufFuncMReaches.ret ?_
    have hListEval178 : envGetList (e178b.map (SymVal.eval bases))
        [136, 135, 134, 5, 132, 131, 130, 129, 128, 127, 126, 125, 124, 122, 7,
         119, 118, 117, 44, 35, 64, 113, 36, 16, 109, 108, 75, 107, 106, 105,
         1, 50, 12, 17, 100, 99, 98, 97, 9, 2, 8, 0, 18, 19, 89, 88, 87, 86,
         47, 84, 83, 82, 81, 80, 79, 78, 77, 76] =
        ([136, 135, 134, 5, 132, 131, 130, 129, 128, 127, 126, 125, 124, 122, 7,
          119, 118, 117, 44, 35, 64, 113, 36, 16, 109, 108, 75, 107, 106, 105,
          1, 50, 12, 17, 100, 99, 98, 97, 9, 2, 8, 0, 18, 19, 89, 88, 87, 86,
          47, 84, 83, 82, 81, 80, 79, 78, 77, 76].map (symEnvGet e178b)).map (SymVal.eval bases) := by
      simp only [envGetList, List.map_map]
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp, envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
      cases e178b[v]? <;> rfl
    rw [hListEval178]
    have hBases178b : ∀ (i : Nat) (sb : SymBuf), bufs178b[i]? = some sb → sb.base = bases i :=
      MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hC3 hBases178a
    refine MlKemV5BufSim.bufReaches_runBrChain 7 hBases178b hSym hAlloca hC4 hMatch178b ?_
    intro m186 hMatch186
    rcases symBufsMatch_cons_elim hMatch186 with ⟨c0, rest0, rfl, hM0, hRest0⟩
    rcases symBufsMatch_cons_elim hRest0 with ⟨c1, rest1, rfl, hM1, hNil⟩
    have hRest1 : rest1 = [] := symBufsMatch_nil_elim hNil
    subst hRest1
    rcases hM0 with ⟨bsLow1, hCell0, hL0', hLe0, hCo0, hC16_0, hC8_0, hCh16_0⟩
    have hM0' : sb0f.Matches (.init (ab 0) .full bsLow1) :=
      ⟨bsLow1, by rw [hB0f, hD0f], hL0', hLe0, hCo0, hC16_0, hC8_0, hCh16_0⟩
    rcases hM1 with ⟨poly1, hCell1, hL1', hLe1, hCo1, hC16_1, hC8_1, hCh16_1⟩
    have hM1' : sb1f.Matches (.init polyBase .full poly1) :=
      ⟨poly1, by rw [hB1f, hD1f], hL1', hLe1, hCo1, hC16_1, hC8_1, hCh16_1⟩
    rw [hCell0, hB0f, hD0f, hCell1, hB1f, hD1f]
    have hLow1Len : bsLow1.length = 24768 := by rw [hL0', hL0f]
    have hPoly1Len : poly1.length = 512 := by rw [hL1', hL1f]
    have hArgs186Eq :
        ([.val (.int .w64 0#64), .val (.int .w64 prfPtr), .val (.int .w64 rHatPtr),
          .val (.int .w64 (0#64 ||| rHatPtr)),
          .val (.int .w64 411#64), .val (.int .w64 8859#64),
          .ptr 0 12880, .val (.int .w64 zetaBase),
          .val (.int .w64 18426#64), .val (.int .w64 37463#64),
          .val (.int .w64 1017#64), .val (.int .w64 24313#64),
          .val (.int .w64 (ab 0 + 33056#64)), .val (.int .w64 55004#64),
          .val (.int .w64 732#64), .val (.int .w64 608#64),
          .val (.v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0)),
          .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
          .val (.int .w64 26675#64), .val (.int .w64 63965#64),
          .val (.int .w64 49373#64), .val (.int .w64 62209#64),
          .ptr 1 0, .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))),
          .val (.int .w64 8800#64), .val (.int .w64 64434#64),
          .val (.int .w64 63934#64), .val (.int .w64 21438#64),
          .val (.int .w64 39294#64), .val (.int .w64 64855#64),
          .val (.int .w64 63994#64)] : List SymVal).map (SymVal.eval bases) = b186Args := by
      simp only [b186Args, List.map, symVal_eval_val, symVal_eval_ptr,
        bases, show (1 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.zero_or, BitVec.add_zero, hRHatPtrEq]
    rw [hArgs186Eq]
    have hF0Poly : (fun j : Fin 32 => f0 (805 + j.val)) =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 := by
      funext j
      have hEqOff : 16 * (805 + j.val) = 12880 + 16 * j.val := by omega
      have hSlLow : (bsLow0.drop (12880 + 16 * j.val)).take 16 =
          (stack.drop (12880 + 16 * j.val)).take 16 :=
        list_slice_eq_of_getElem? fun t ha hb => by simp [bsLow0, List.getElem?_take_of_lt (by omega : t < 24768)]
      have h1 := leBytes128_word128_slice (bs := bsLow0) (off := 16 * (805 + j.val)) (by omega)
      rw [hEqOff, hSlLow, hIn j] at h1
      simp only [Val.encodeLE] at h1
      have hW := congrArg (fun l => word128OfBytesLE l 0) h1
      simp only [AtomSep.Pure.word128OfBytesLE_leBytes128] at hW
      rw [← hEqOff] at hW
      exact hW
    refine BufReaches.done _ _ _ _ ⟨bsLow1, poly1, rfl, rfl, hLow1Len, hPoly1Len, ?_, ?_⟩
    · intro j hIdx hNot
      have hMiss : lookupNat sb0f.cache16 (16 * (j / 16)) = none := by
        refine lookupNat_none_of_all (P := fun k => 1728 ≤ k && k < 2128) hK0f ?_
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
      exact symBuf_matches_chunk16_byte hM0' (by rw [hCh0f, hChunkEq]) (by omega) (by rw [hL0f])
        (fun k _ => rfl) (by rw [hL0f]; exact hIdx) hMiss
    · intro k
      have hLk := copyOut32_lookup hCopy1f k
      have hSl := (hM1'.get_cache16 hLk).2.2
      simp only [Nat.zero_add] at hSl
      rw [hSl, hF0Poly]
  have hReach173K := MlKemV5BufSim.bufReaches_keptAllocaPlan (sz := 32992) hReach173
  rw [hSplit0]
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach173K ?_ ?_
  · intro nb1 nvs1 nrs1 m1 hStop1
    rcases hStop1 with ⟨bsLow1, poly1, hOut1, rfl, hLow1Len, hPoly1Len, hPresLow1, hPoly1⟩
    cases hOut1
    -- Hop 2: b186 (16 iters) -> b187 on [poly1, zetaAtom]
    let v6 : Fin 32 → BitVec 128 := fun k =>
      let c := k.val / 2
      let pair := Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
        (v15 ⟨2 * c, by omega⟩) (v15 ⟨2 * c + 1, by omega⟩)
        (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c)
      if k.val % 2 = 0 then pair.1 else pair.2
    let b187Args : List Val :=
      [.int .w64 prfPtr, .int .w64 rHatPtr,
       .int .w64 411#64, .int .w64 8859#64, .int .w64 (ab 0 + 12880#64), .int .w64 zetaBase,
       .int .w64 18426#64, .int .w64 37463#64, .int .w64 1017#64, .int .w64 24313#64,
       .int .w64 (ab 0 + 33056#64), .int .w64 55004#64,
       .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
       .int .w64 732#64, .int .w64 608#64,
       .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
       .int .w64 26675#64, .int .w64 63965#64, .int .w64 49373#64, .int .w64 62209#64,
       .int .w64 polyBase, .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (idx.val + 1)),
       .int .w64 8800#64, .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64,
       .int .w64 39294#64, .int .w64 64855#64, .int .w64 63994#64]
    let Stop187 : StepOutcome → BufMem → Prop := fun out m' =>
      ∃ poly2 : List (BitVec 8),
        out = .jump 187 b187Args (initRegs (keptAllocaPlan 32992)) ∧
        m' = [.init polyBase .full poly2,
              .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∧
        poly2.length = 512 ∧
        (∀ (c : Nat) (hc : c < 16),
          (poly2.drop (32 * c)).take 16 = Val.encodeLE .w128 (.v128 (v6 ⟨2 * c, by omega⟩)) ∧
          (poly2.drop (32 * c + 16)).take 16 = Val.encodeLE .w128 (.v128 (v6 ⟨2 * c + 1, by omega⟩)))
    have hReach186 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
        envCtx.symAddr ab cfg.tlsBase Stop187 186 b186Args
        (initRegs (keptAllocaPlan 32992))
        [.init polyBase .full poly1,
         .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] arm64BufRawSem := by
      refine b186_loop_bufReaches 16 (by omega) hPoly1Len v15 (fun _ hc => by omega) ?_ ?_
      · intro c _ hc
        constructor
        · simpa [show 16 * (2 * c) = 32 * c by omega] using hPoly1 ⟨2 * c, by omega⟩
        · simpa [show 16 * (2 * c + 1) = 32 * c + 16 by omega] using hPoly1 ⟨2 * c + 1, by omega⟩
      · intro poly2 hPoly2Len hDone186
        refine BufReaches.done _ _ _ _ ⟨poly2, rfl, rfl, hPoly2Len, ?_⟩
        intro c hc
        have hP := hDone186 c hc
        have hEven : (2 * c) / 2 = c ∧ (2 * c) % 2 = 0 := by omega
        have hOdd : (2 * c + 1) / 2 = c ∧ (2 * c + 1) % 2 = 1 := by omega
        simpa [v6, hEven.1, hEven.2, hOdd.1, hOdd.2] using hP
    have hReach186K := MlKemV5BufSim.bufReaches_keptAllocaPlan (sz := 32992) hReach186
    have hRe186 :
        (interpBufMem arm64V4Arch.logic [.init (ab 0) .full bsLow1, .init polyBase .full poly1] ∗ Fmid) =
        interpBufMem arm64V4Arch.logic
          [.init polyBase .full poly1,
           .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∗
          (ptsTo (ab 0) .full bsLow1 ∗ ptsTo (ab 0 + 24768#64) .full prePoly ∗
           ptsTo (ab 0 + BitVec.ofNat 64 (polyOff + 512)) .full postPoly ∗ F) := by
      simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, AtomSep.sepConj_emp, Fmid]
      exact rFwd_sep_re186 _ _ _ _ _ _
    rw [hRe186]
    refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach186K ?_ ?_
    · intro nb2 nvs2 nrs2 m2 hStop2
      rcases hStop2 with ⟨poly2, hOut2, rfl, hPoly2Len, hPoly2⟩
      cases hOut2
      -- Hop 3: b187 -> b188 on [bsLow1]
      have hCstLow1 : stackHasCbd2Csts bsLow1 := by
        intro k v hK
        have hkBnd : 16 * k + 16 ≤ 24768 ∧ ¬(1728 ≤ 16 * k ∧ 16 * k < 2128) := by
          have := cbd2CstChunk_bounds hK; omega
        rw [list_slice_eq_of_getElem? (ys := bsLow0) (fun j ha hb => hPresLow1 j (by omega) (by omega))]
        exact hCstLow0 k v hK
      let b188Args : List Val :=
        [.int .w64 (polyBase + 16#64), .int .w64 prfPtr, .int .w64 rHatPtr, .int .w64 0#64,
         .int .w64 411#64, .int .w64 8859#64, .int .w64 (ab 0 + 12880#64), .int .w64 zetaBase,
         .int .w64 18426#64, .int .w64 37463#64, .int .w64 1017#64, .int .w64 24313#64,
         .int .w64 (ab 0 + 33056#64), .int .w64 55004#64,
         .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16),
         .v128 (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0),
         .int .w64 732#64, .int .w64 608#64,
         .v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16),
         .int .w64 26675#64, .int .w64 63965#64, .int .w64 49373#64, .int .w64 62209#64,
         .int .w64 polyBase, .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (idx.val + 1)),
         .int .w64 8800#64, .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64,
         .int .w64 39294#64, .int .w64 64855#64, .int .w64 63994#64]
      let Stop188 : StepOutcome → BufMem → Prop := fun out m' =>
        out = .jump 188 b188Args (initRegs (keptAllocaPlan 32992)) ∧
        m' = [.init (ab 0) .full bsLow1]
      have hReach187 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
          envCtx.symAddr ab cfg.tlsBase Stop188 187 b187Args
          (initRegs (keptAllocaPlan 32992)) [.init (ab 0) .full bsLow1] arm64BufRawSem := by
        let f1 : Nat → BitVec 128 := fun k => word128OfBytesLE bsLow1 (16 * k)
        let sb0 : SymBuf := { base := ab 0, len := 24768, chunk16 := some (chunkWithOv f1 cbd2CstChunk) }
        have hChEq1 : chunkWithOv f1 cbd2CstChunk = f1 := chunkWithOv_cbd2Cst_eq_24768 hLow1Len hCstLow1
        have hM187 : SymBufsMatch [sb0] [.init (ab 0) .full bsLow1] := by
          refine symBufsMatch_cons ?_ symBufsMatch_nil
          have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bsLow1) (f := f1)
            (by omega) (fun k hk => by
              simpa [Val.encodeLE, f1] using (leBytes128_word128_slice (bs := bsLow1) (off := 16 * k) hk).symm)
          simpa [sb0, hChEq1, hLow1Len] using hInit
        have hBases187 : ∀ (i : Nat) (sb : SymBuf), ([sb0] : List SymBuf)[i]? = some sb → sb.base = (fun _ => ab 0) i := by
          intro i sb h; cases i with | zero => cases h; rfl | succ n => cases h
        have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
            sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
        have hAlloca : ∀ slot sv, byteAllocaMap slot = some sv →
            sv.eval (fun _ => ab 0) = .int .w64 (ab slot) := by
          intro slot sv h; cases slot with | zero => cases h; rfl | succ n => cases h
        have hStep187 := b187_step_core (ab 0) f1 rHatPtr
          (.val (.int .w64 prfPtr)) (.val (.int .w64 411#64)) (.val (.int .w64 8859#64))
          (.val (.int .w64 (ab 0 + 12880#64))) (.val (.int .w64 zetaBase))
          (.val (.int .w64 18426#64)) (.val (.int .w64 37463#64))
          (.val (.int .w64 1017#64)) (.val (.int .w64 24313#64))
          (.val (.int .w64 (ab 0 + 33056#64))) (.val (.int .w64 55004#64))
          (.val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)))
          (.val (.int .w64 732#64)) (.val (.int .w64 608#64))
          (.val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)))
          (.val (.int .w64 26675#64)) (.val (.int .w64 63965#64))
          (.val (.int .w64 49373#64)) (.val (.int .w64 62209#64))
          (.val (.int .w64 polyBase)) (.val (.int .w64 20159#64))
          (.val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))))
          (.val (.int .w64 8800#64)) (.val (.int .w64 64434#64))
          (.val (.int .w64 63934#64)) (.val (.int .w64 21438#64))
          (.val (.int .w64 39294#64)) (.val (.int .w64 64855#64))
          (.val (.int .w64 63994#64))
        have hArgs187In :
            ([.val (.int .w64 prfPtr), .val (.int .w64 rHatPtr),
              .val (.int .w64 411#64), .val (.int .w64 8859#64),
              .val (.int .w64 (ab 0 + 12880#64)), .val (.int .w64 zetaBase),
              .val (.int .w64 18426#64), .val (.int .w64 37463#64),
              .val (.int .w64 1017#64), .val (.int .w64 24313#64),
              .val (.int .w64 (ab 0 + 33056#64)), .val (.int .w64 55004#64),
              .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)),
              .val (.int .w64 732#64), .val (.int .w64 608#64),
              .val (.v128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)),
              .val (.int .w64 26675#64), .val (.int .w64 63965#64),
              .val (.int .w64 49373#64), .val (.int .w64 62209#64),
              .val (.int .w64 polyBase), .val (.int .w64 20159#64),
              .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))),
              .val (.int .w64 8800#64), .val (.int .w64 64434#64),
              .val (.int .w64 63934#64), .val (.int .w64 21438#64),
              .val (.int .w64 39294#64), .val (.int .w64 64855#64),
              .val (.int .w64 63994#64)] : List SymVal).map (SymVal.eval (fun _ => ab 0)) = b187Args := rfl
        rw [← hArgs187In]
        refine MlKemV5BufSim.bufReaches_runBrChain 1 hBases187 hSym hAlloca hStep187 hM187 ?_
        intro m188 hM188
        -- b187 didn't modify sb0, so m188 matches [sb0] = [.init (ab 0) .full bsLow1]
        rcases symBufsMatch_cons_elim hM188 with ⟨c0, rest0, rfl, hM0, hNil⟩
        have hRest0 : rest0 = [] := symBufsMatch_nil_elim hNil
        subst hRest0
        rcases hM0 with ⟨bs187, hCell0, hL0', hLe0, hCo0, hC16_0, hC8_0, hCh16_0⟩
        have hM0' : sb0.Matches (.init (ab 0) .full bs187) :=
          ⟨bs187, rfl, hL0', hLe0, hCo0, hC16_0, hC8_0, hCh16_0⟩
        have hBsEq : bs187 = bsLow1 := by
          apply List.ext_getElem?
          intro j
          by_cases hj : j < 24768
          · exact symBuf_matches_chunk16_byte hM0' (by dsimp only [sb0]; rw [hChEq1]) (by dsimp only [sb0]; omega)
              (by dsimp only [sb0]) (fun k _ => rfl) (by dsimp only [sb0]; exact hj) (by simp [sb0, lookupNat])
          · rw [List.getElem?_eq_none (by simp at hL0'; omega),
                List.getElem?_eq_none (by omega)]
        subst hBsEq
        rw [hCell0]
        refine BufReaches.done _ _ _ _ ⟨?_, rfl⟩
        simp [b188Args, SymVal.eval, BitVec.zero_or, hRHatPtrEq]
      have hReach187K := MlKemV5BufSim.bufReaches_keptAllocaPlan (sz := 32992) hReach187
      have hRe187 :
          (interpBufMem arm64V4Arch.logic
            [.init polyBase .full poly2,
             .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∗
           (ptsTo (ab 0) .full bsLow1 ∗ ptsTo (ab 0 + 24768#64) .full prePoly ∗
            ptsTo (ab 0 + BitVec.ofNat 64 (polyOff + 512)) .full postPoly ∗ F)) =
          interpBufMem arm64V4Arch.logic [.init (ab 0) .full bsLow1] ∗
            (ptsTo polyBase .full poly2 ∗
             ptsTo zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
             ptsTo (ab 0 + 24768#64) .full prePoly ∗
             ptsTo (ab 0 + BitVec.ofNat 64 (polyOff + 512)) .full postPoly ∗ F) := by
        simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, AtomSep.sepConj_emp]
        exact rFwd_sep_re187 _ _ _ _ _ _
      rw [hRe187]
      refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach187K ?_ ?_
      · intro nb3 nvs3 nrs3 m3 hStop3
        rcases hStop3 with ⟨hOut3, rfl⟩
        cases hOut3
        -- Hop 4: b188 (16 iters) -> b189 on [poly2, zetaAtom]
        let v7 : Fin 32 → BitVec 128 := fun k =>
          let c := k.val / 2
          let pair := Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
            (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩)
            (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c)
          if k.val % 2 = 0 then pair.1 else pair.2
        let b189Args : List Val :=
          [.int .w64 prfPtr, .int .w64 rHatPtr,
           .int .w64 411#64, .int .w64 8859#64, .int .w64 (ab 0 + 12880#64), .int .w64 zetaBase,
           .int .w64 18426#64, .int .w64 37463#64, .int .w64 1017#64, .int .w64 24313#64,
           .int .w64 (ab 0 + 33056#64), .int .w64 55004#64, .int .w64 732#64, .int .w64 608#64,
           .int .w64 26675#64, .int .w64 63965#64, .int .w64 49373#64, .int .w64 62209#64,
           .int .w64 polyBase, .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 (idx.val + 1)),
           .int .w64 8800#64, .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64,
           .int .w64 39294#64, .int .w64 64855#64, .int .w64 63994#64]
        let Stop189 : StepOutcome → BufMem → Prop := fun out m' =>
          ∃ poly3 : List (BitVec 8),
            out = .jump 189 b189Args (initRegs (keptAllocaPlan 32992)) ∧
            m' = [.init polyBase .full poly3,
                  .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∧
            poly3.length = 512 ∧
            (∀ k : Fin 32, (poly3.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v7 k)))
        have hReach188 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
            envCtx.symAddr ab cfg.tlsBase Stop189 188 b188Args
            (initRegs (keptAllocaPlan 32992))
            [.init polyBase .full poly2,
             .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] arm64BufRawSem := by
          refine b188_loop_bufReaches 16 (by omega) hPoly2Len v6 (fun _ hc => by omega)
            (fun c _ hc => hPoly2 c hc) ?_
          intro poly3 hPoly3Len hDone188
          refine BufReaches.done _ _ _ _ ⟨poly3, rfl, rfl, hPoly3Len, ?_⟩
          intro k
          have hP := hDone188 (k.val / 2) (by omega)
          by_cases hEv : k.val % 2 = 0
          · have hEq : 16 * k.val = 32 * (k.val / 2) := by omega
            simpa [v7, hEv, hEq] using hP.1
          · have hEq : 16 * k.val = 32 * (k.val / 2) + 16 := by omega
            simpa [v7, hEv, hEq] using hP.2
        have hReach188K := MlKemV5BufSim.bufReaches_keptAllocaPlan (sz := 32992) hReach188
        have hRe188 :
            (interpBufMem arm64V4Arch.logic [.init (ab 0) .full bsLow1] ∗
              (ptsTo polyBase .full poly2 ∗
               ptsTo zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
               ptsTo (ab 0 + 24768#64) .full prePoly ∗
               ptsTo (ab 0 + BitVec.ofNat 64 (polyOff + 512)) .full postPoly ∗ F)) =
            interpBufMem arm64V4Arch.logic
              [.init polyBase .full poly2,
               .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∗
              (ptsTo (ab 0) .full bsLow1 ∗ ptsTo (ab 0 + 24768#64) .full prePoly ∗
               ptsTo (ab 0 + BitVec.ofNat 64 (polyOff + 512)) .full postPoly ∗ F) := by
          simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, AtomSep.sepConj_emp]
          exact rFwd_sep_re188 _ _ _ _ _ _
        rw [hRe188]
        refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach188K ?_ ?_
        · intro nb4 nvs4 nrs4 m4 hStop4
          rcases hStop4 with ⟨poly3, hOut4, rfl, hPoly3Len, hPoly3⟩
          cases hOut4
          -- Hop 5: b189..b191 -> b166 / b192 on [poly3]
          let StopEnd : StepOutcome → BufMem → Prop := fun out m' =>
            ∃ poly4 : List (BitVec 8),
              (if hLt : idx.val < 3 then
                out = .jump 166 (rB166Args (ab 0) zetaBase ⟨idx.val + 1, by omega⟩) (initRegs (keptAllocaPlan 32992))
              else
                out = .jump 192 [.int .w64 zetaBase, .int .w64 (ab 0 + 33056#64)] (initRegs (keptAllocaPlan 32992))) ∧
              m' = [.init polyBase .full poly4] ∧
              poly4.length = 512 ∧
              poly4 = Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 p0)
          have hReach189 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
              envCtx.symAddr ab cfg.tlsBase StopEnd 189 b189Args
              (initRegs (keptAllocaPlan 32992)) [.init polyBase .full poly3] arm64BufRawSem := by
            let f3 : Nat → BitVec 128 := fun k => word128OfBytesLE poly3 (16 * k)
            let sb0 : SymBuf := { base := polyBase, len := 512, chunk16 := some f3 }
            have hM3 : SymBufsMatch [sb0] [.init polyBase .full poly3] := by
              refine symBufsMatch_cons ?_ symBufsMatch_nil
              have hInit := symBuf_matches_init_chunk16 (base := polyBase) (bs := poly3) (f := f3)
                (by omega) (fun k hk => by
                  simpa [Val.encodeLE, f3] using (leBytes128_word128_slice (bs := poly3) (off := 16 * k) hk).symm)
              simpa [sb0, hPoly3Len] using hInit
            have hBases3 : ∀ (i : Nat) (sb : SymBuf), ([sb0] : List SymBuf)[i]? = some sb → sb.base = (fun _ => polyBase) i := by
              intro i sb h; cases i with | zero => cases h; rfl | succ n => cases h
            have hSym : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
                sv.eval (fun _ => polyBase) = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
            have hAlloca : ∀ slot sv, (fun _ : AllocaId => (none : Option SymVal)) slot = some sv →
                sv.eval (fun _ => polyBase) = .int .w64 (ab slot) := by intro _ _ h; cases h
            rcases b189_to_b191_step_core polyBase prfPtr rHatPtr f3
              (.int .w64 411#64) (.int .w64 8859#64)
              (.int .w64 (ab 0 + 12880#64)) (.int .w64 zetaBase)
              (.int .w64 18426#64) (.int .w64 37463#64)
              (.int .w64 1017#64) (.int .w64 24313#64)
              (.int .w64 (ab 0 + 33056#64)) (.int .w64 55004#64)
              (.int .w64 732#64) (.int .w64 608#64)
              (.int .w64 26675#64) (.int .w64 63965#64)
              (.int .w64 49373#64) (.int .w64 62209#64)
              (.int .w64 8800#64) (.int .w64 64434#64)
              (.int .w64 63934#64) (.int .w64 21438#64)
              (.int .w64 39294#64) (.int .w64 64855#64)
              (.int .w64 63994#64) (BitVec.ofNat 64 (idx.val + 1)) with
              ⟨e191, sb0', hStep189, hB0', hD0', hL0', hCh0', hCopy4, hCond191, hArgs191T, hArgs191F⟩
            rcases b189To191Step_elim hStep189 with ⟨sargs191, bufs191, hC189, hStep191⟩
            have hArgs189In :
                ([.val (.int .w64 prfPtr), .val (.int .w64 rHatPtr),
                  .val (.int .w64 411#64), .val (.int .w64 8859#64),
                  .val (.int .w64 (ab 0 + 12880#64)), .val (.int .w64 zetaBase),
                  .val (.int .w64 18426#64), .val (.int .w64 37463#64),
                  .val (.int .w64 1017#64), .val (.int .w64 24313#64),
                  .val (.int .w64 (ab 0 + 33056#64)), .val (.int .w64 55004#64),
                  .val (.int .w64 732#64), .val (.int .w64 608#64),
                  .val (.int .w64 26675#64), .val (.int .w64 63965#64),
                  .val (.int .w64 49373#64), .val (.int .w64 62209#64),
                  .ptr 0 0, .val (.int .w64 20159#64), .val (.int .w64 (BitVec.ofNat 64 (idx.val + 1))),
                  .val (.int .w64 8800#64), .val (.int .w64 64434#64),
                  .val (.int .w64 63934#64), .val (.int .w64 21438#64),
                  .val (.int .w64 39294#64), .val (.int .w64 64855#64),
                  .val (.int .w64 63994#64)] : List SymVal).map (SymVal.eval (fun _ => polyBase)) = b189Args := by
              simp only [b189Args, List.map, symVal_eval_val, symVal_eval_ptr0]
            rw [← hArgs189In]
            have hBases191 := runBrChain_preserves_bases hC189 hBases3
            refine MlKemV5BufSim.bufReaches_runBrChain 2 hBases3 hSym hAlloca hC189 hM3 ?_
            intro m191 hM191
            have hBlk191 : mlkemV5KyberEnc_l1.blocks[191]? = some (mlkemV5KyberEnc_l1.blocks[191]!) :=
              blocks_getElem?_eq 191 (by decide)
            have hCondEq : (!(BitVec.ofNat 64 (idx.val + 1) - 4#64 == 0#64)) = decide (idx.val < 3) := by
              fin_cases idx <;> decide
            have hCondEval : (symEnvGet e191 0).eval (fun _ => polyBase) = .bool (decide (idx.val < 3)) := by
              rw [hCond191]; simp [SymVal.eval, hCondEq]
            refine bufReaches_condBr_of_stepMlKemOpsFast hBlk191 term191_eq hBases191 hSym hAlloca
              hStep191 hCondEval hM191 ?_
            intro mEnd hMEnd
            rcases symBufsMatch_cons_elim hMEnd with ⟨cEnd, restEnd, rfl, hMC, hNil⟩
            have hRestEnd : restEnd = [] := symBufsMatch_nil_elim hNil
            subst hRestEnd
            rcases hMC with ⟨poly4, hCell4, hPoly4Len, hLe4, hCo4, hC16_4, hC8_4, hCh16_4⟩
            have hM4' : sb0'.Matches (.init polyBase .full poly4) :=
              ⟨poly4, by rw [hB0', hD0'], hPoly4Len, hLe4, hCo4, hC16_4, hC8_4, hCh16_4⟩
            rw [hCell4, hB0', hD0']
            have hPoly4Len' : poly4.length = 512 := by rw [hPoly4Len, hL0']
            have hF3Eq : (fun j : Fin 32 => f3 j.val) = v7 := by
              funext j
              have h1 := leBytes128_word128_slice (bs := poly3) (off := 16 * j.val) (by omega)
              rw [hPoly3 j] at h1
              simp only [Val.encodeLE] at h1
              have hW := congrArg (fun l => word128OfBytesLE l 0) h1
              simp only [AtomSep.Pure.word128OfBytesLE_leBytes128] at hW
              exact hW
            have hNttEq :
                (Decaps768InvNttPure.hwStage8Barrett (Decaps768InvNttPure.Vec32.ofFn v7)).get =
                  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128
                    (neonPolyNttBinomial16 p0) := by
              refine Decaps768ReencNoiseNttPure.hwFwdNttBinomialFull_polyVec128 (v6 := v6) hp0 ?_ ?_
              · intro c hc
                have hEv : (2 * c) / 2 = c ∧ (2 * c) % 2 = 0 := by omega
                have hOd : (2 * c + 1) / 2 = c ∧ (2 * c + 1) % 2 = 1 := by omega
                simp [v6, v15, hEv.1, hEv.2, hOd.1, hOd.2]
              · intro c hc
                have hEv : (2 * c) / 2 = c ∧ (2 * c) % 2 = 0 := by omega
                have hOd : (2 * c + 1) / 2 = c ∧ (2 * c + 1) % 2 = 1 := by omega
                simp [v7, hEv.1, hEv.2, hOd.1, hOd.2]
            have hPoly4Eq : poly4 = Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 p0) := by
              have hSl := poly16ToBytes_eq_of_slices (bs := poly4) (baseOff := 0)
                (p := neonPolyNttBinomial16 p0) (by omega) (fun k => by
                  have hLk := copyOut32_lookup hCopy4 k
                  have hGet := (hM4'.get_cache16 hLk).2.2
                  rw [hF3Eq] at hGet
                  have hK := congrFun hNttEq k
                  simpa [hK] using hGet)
              rwa [List.drop_zero, List.take_of_length_le (by omega : poly4.length ≤ 512)] at hSl
            by_cases hLt3 : idx.val < 3
            · simp only [hLt3, decide_true]
              rw [hArgs191T]
              refine BufReaches.done _ _ _ _ ⟨poly4, ?_, rfl, hPoly4Len', hPoly4Eq⟩
              simp only [hLt3, ↓reduceDIte]
              have hPrfN : prfPtr + 128#64 = ab 0 + BitVec.ofNat 64 (28896 + 128 * (idx.val + 1)) := by
                dsimp only [prfPtr]
                rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 28896 + 128 * idx.val + 128 = 28896 + 128 * (idx.val + 1) by omega]
              have hRHatN : rHatPtr + 512#64 = ab 0 + BitVec.ofNat 64 (24784 + 512 * (idx.val + 1)) := by
                dsimp only [rHatPtr]
                rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 24784 + 512 * idx.val + 512 = 24784 + 512 * (idx.val + 1) by omega]
              dsimp only [List.map, rB166Args, SymVal.eval]
              simp only [hPrfN, hRHatN, BitVec.zero_or]
            · simp only [hLt3, decide_false]
              rw [hArgs191F]
              refine BufReaches.done _ _ _ _ ⟨poly4, ?_, rfl, hPoly4Len', hPoly4Eq⟩
              simp only [hLt3, ↓reduceDIte]
              rfl
          have hReach189K := MlKemV5BufSim.bufReaches_keptAllocaPlan (sz := 32992) hReach189
          have hRe189 :
              (interpBufMem arm64V4Arch.logic
                [.init polyBase .full poly3,
                 .init zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∗
               (ptsTo (ab 0) .full bsLow1 ∗ ptsTo (ab 0 + 24768#64) .full prePoly ∗
                ptsTo (ab 0 + BitVec.ofNat 64 (polyOff + 512)) .full postPoly ∗ F)) =
              interpBufMem arm64V4Arch.logic [.init polyBase .full poly3] ∗
                (ptsTo (ab 0) .full bsLow1 ∗ ptsTo (ab 0 + 24768#64) .full prePoly ∗
                 ptsTo (ab 0 + BitVec.ofNat 64 (polyOff + 512)) .full postPoly ∗
                 ptsTo zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) := by
            simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, AtomSep.sepConj_emp]
            exact rFwd_sep_re189 _ _ _ _ _ _
          rw [hRe189]
          refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach189K ?_ ?_
          · intro nb5 nvs5 nrs5 m5 hStop5
            rcases hStop5 with ⟨poly4, hOut5, rfl, hPoly4Len, hPoly4Eq⟩
            let stack' := bsLow1 ++ prePoly ++ poly4 ++ postPoly
            have hStack'Len : stack'.length = 32992 := by
              simp [stack', hLow1Len, hPreLen, hPoly4Len, hPostLen]; omega
            have hJoin5 :
                (interpBufMem arm64V4Arch.logic [.init polyBase .full poly4] ∗
                  (ptsTo (ab 0) .full bsLow1 ∗ ptsTo (ab 0 + 24768#64) .full prePoly ∗
                   ptsTo (ab 0 + BitVec.ofNat 64 (polyOff + 512)) .full postPoly ∗
                   ptsTo zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F)) =
                (ptsTo (ab 0) .full stack' ∗
                  ptsTo zetaBase .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) := by
              have h4 := ptsTo_split_4slice (base := ab 0) polyOff hStack'Len (by omega)
              have hT1 : stack'.take 24768 = bsLow1 := by
                simp only [stack', List.append_assoc]
                rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              have hT2 : (stack'.drop 24768).take (polyOff - 24768) = prePoly := by
                simp only [stack', List.append_assoc]
                rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
                  List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              have hT3 : (stack'.drop polyOff).take 512 = poly4 := by
                have hLen12 : (bsLow1 ++ prePoly).length = polyOff := by simp [hLow1Len, hPreLen]; omega
                simp only [stack', List.append_assoc]
                rw [← List.append_assoc bsLow1 prePoly, List.drop_append_of_le_length (by omega),
                  List.drop_of_length_le (by omega), List.nil_append,
                  List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              have hT4 : stack'.drop (polyOff + 512) = postPoly := by
                have hLen123 : (bsLow1 ++ prePoly ++ poly4).length = polyOff + 512 := by
                  simp [hLow1Len, hPreLen, hPoly4Len]; omega
                simp only [stack']
                rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
              rw [hT1, hT2, hT3, hT4] at h4
              simp only [interpBufMem_cons_eq, interpBufMem_nil_eq, AtomSep.sepConj_emp]
              rw [h4]
              exact rFwd_sep_join5 _ _ _ _ _ _
            have hOutSlice : (stack'.drop polyOff).take 512 =
                Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 p0) := by
              have hLen12 : (bsLow1 ++ prePoly).length = polyOff := by simp [hLow1Len, hPreLen]; omega
              simp only [stack', List.append_assoc]
              rw [← List.append_assoc bsLow1 prePoly, List.drop_append_of_le_length (by omega),
                List.drop_of_length_le (by omega), List.nil_append,
                List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
              exact hPoly4Eq
            have hPres5 : ∀ j < 32992,
                ¬(1728 ≤ j ∧ j < 2128) → ¬(polyOff ≤ j ∧ j < polyOff + 512) → stack'[j]? = stack[j]? := by
              intro j hIdx hN1 hN2
              by_cases hj1 : j < 24768
              · rw [show stack'[j]? = bsLow1[j]? by
                  simp only [stack', List.append_assoc]
                  rw [List.getElem?_append_left (by omega)]]
                rw [hPresLow1 j hj1 hN1]
                simp [bsLow0, List.getElem?_take_of_lt hj1]
              · by_cases hj2 : j < polyOff
                · have hEq : stack'[j]? = prePoly[j - 24768]? := by
                    simp only [stack', List.append_assoc]
                    rw [List.getElem?_append_right (by omega), hLow1Len, List.getElem?_append_left (by omega)]
                  rw [hEq]
                  simp [prePoly, List.getElem?_take_of_lt (show j - 24768 < polyOff - 24768 by omega),
                    List.getElem?_drop, show 24768 + (j - 24768) = j by omega]
                · have hj3 : polyOff + 512 ≤ j := by omega
                  have hLen123 : (bsLow1 ++ prePoly ++ poly4).length = polyOff + 512 := by
                    simp [hLow1Len, hPreLen, hPoly4Len]; omega
                  have hEq : stack'[j]? = postPoly[j - (polyOff + 512)]? := by
                    simp only [stack']
                    rw [List.getElem?_append_right (by omega), hLen123]
                  rw [hEq]
                  simp [postPoly, List.getElem?_drop, show polyOff + 512 + (j - (polyOff + 512)) = j by omega]
            have hC := hCont stack' hStack'Len hOutSlice hPres5
            rw [hJoin5]
            by_cases hLt3 : idx.val < 3
            · simp only [hLt3, ↓reduceDIte] at hOut5 hC
              cases hOut5; exact hC
            · simp only [hLt3, ↓reduceDIte] at hOut5 hC
              cases hOut5; exact hC
          · intro _ _ _ hStop5
            rcases hStop5 with ⟨_, hOut5, _⟩
            split at hOut5 <;> cases hOut5
        · intro _ _ _ hStop4; rcases hStop4 with ⟨_, hOut4, _⟩; cases hOut4
      · intro _ _ _ hStop3; rcases hStop3 with ⟨hOut3, _⟩; cases hOut3
    · intro _ _ _ hStop2; rcases hStop2 with ⟨_, hOut2, _⟩; cases hOut2
  · intro _ _ _ hStop1; rcases hStop1 with ⟨_, _, hOut1, _⟩; cases hOut1

/-- The 24 `.rodata` atoms (`sym 12..35`) as a list of 16-byte lists. -/
private def roAtomBytes : List (List (BitVec 8)) :=
  [cst16_off25e0Atom.bytes, cst16_off2630Atom.bytes, cst16_off2650Atom.bytes, cst16_off2660Atom.bytes,
   cst16_off2670Atom.bytes, cst16_off2680Atom.bytes, cst16_off2690Atom.bytes, cst16_off26a0Atom.bytes,
   cst16_off26b0Atom.bytes, cst16_off26c0Atom.bytes, cst16_off26d0Atom.bytes, cst16_off26e0Atom.bytes,
   cst16_off25a0Atom.bytes, cst16_off26f0Atom.bytes, cst16_off2700Atom.bytes, cst16_off25b0Atom.bytes,
   cst16_off25c0Atom.bytes, cst16_off25d0Atom.bytes, cst16_off25f0Atom.bytes, cst16_off2600Atom.bytes,
   cst16_off2610Atom.bytes, cst16_off2620Atom.bytes, cst16_off2640Atom.bytes, cst16_off2710Atom.bytes]

/-- The corresponding 24 `libcrux_ml_kem_cst16_off*Atom` `BitVec 128` constants for `sym 12..35`. -/
private def roCstVec (k : Nat) : BitVec 128 :=
  match k with
  | 0  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4a0Atom.bytes 0
  | 1  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4f0Atom.bytes 0
  | 2  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off510Atom.bytes 0
  | 3  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off520Atom.bytes 0
  | 4  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off530Atom.bytes 0
  | 5  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off540Atom.bytes 0
  | 6  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off550Atom.bytes 0
  | 7  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off560Atom.bytes 0
  | 8  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off570Atom.bytes 0
  | 9  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off580Atom.bytes 0
  | 10 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off590Atom.bytes 0
  | 11 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5a0Atom.bytes 0
  | 12 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0
  | 13 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5b0Atom.bytes 0
  | 14 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes 0
  | 15 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0
  | 16 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0
  | 17 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0
  | 18 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4b0Atom.bytes 0
  | 19 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4c0Atom.bytes 0
  | 20 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4d0Atom.bytes 0
  | 21 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4e0Atom.bytes 0
  | 22 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off500Atom.bytes 0
  | _  => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes 0

private theorem roAtom_matches (base : BitVec 64) (bs : List (BitVec 8)) (v : BitVec 128)
    (hLen : bs.length = 16) (hEq : word128OfBytesLE bs 0 = v) :
    SymBuf.Matches { base := base, dq := .discarded, len := 16, chunk16 := some (fun _ => v) }
      (.init base .discarded bs) := by
  refine ⟨bs, rfl, hLen, show (16 : Nat) ≤ 2 ^ 64 by decide, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro f k hCh _ hk
    cases hCh
    dsimp only at hk
    have hk0 : k = 0 := by omega
    subst hk0
    have h1 := leBytes128_word128_slice (bs := bs) (off := 0) (by omega)
    rw [hEq] at h1
    simpa [Val.encodeLE] using h1.symm

private theorem roAtom_len_16 : ∀ k < 24, (roAtomBytes.getD k []).length = 16 := by
  intro k hk
  interval_cases k <;> decide

private theorem roAtom_vec_eq : ∀ k < 24, word128OfBytesLE (roAtomBytes.getD k []) 0 = roCstVec k := by
  intro k hk
  interval_cases k
  · exact ro_eq_4a0
  · exact ro_eq_4f0
  · exact ro_eq_510
  · exact ro_eq_520
  · exact ro_eq_530
  · exact ro_eq_540
  · exact ro_eq_550
  · exact ro_eq_560
  · exact ro_eq_570
  · exact ro_eq_580
  · exact ro_eq_590
  · exact ro_eq_5a0
  · exact ro_eq_460
  · exact ro_eq_5b0
  · exact ro_eq_3d0
  · exact ro_eq_470
  · exact ro_eq_480
  · exact ro_eq_490
  · exact ro_eq_4b0
  · exact ro_eq_4c0
  · exact ro_eq_4d0
  · exact ro_eq_4e0
  · exact ro_eq_500
  · exact ro_eq_3e0

private theorem roCells_symBufsMatch (envCtx : Arm64EnvCtx) :
    SymBufsMatch
      ((List.range 24).map fun k =>
        { base := envCtx.symAddr (12 + k), dq := .discarded, len := 16, chunk16 := some (fun _ => roCstVec k) })
      ((List.range 24).map fun k =>
        BufCell.init (envCtx.symAddr (12 + k)) .discarded (roAtomBytes.getD k [])) := by
  suffices h : ∀ xs : List Nat, (∀ k ∈ xs, k < 24) →
      SymBufsMatch
        (xs.map fun k =>
          { base := envCtx.symAddr (12 + k), dq := .discarded, len := 16, chunk16 := some (fun _ => roCstVec k) })
        (xs.map fun k =>
          BufCell.init (envCtx.symAddr (12 + k)) .discarded (roAtomBytes.getD k [])) by
    exact h (List.range 24) (fun k hk => List.mem_range.mp hk)
  intro xs hxs
  induction xs with
  | nil => exact symBufsMatch_nil
  | cons k ks ih =>
    have hk : k < 24 := hxs k (by simp)
    refine symBufsMatch_cons (roAtom_matches _ _ _ (roAtom_len_16 k hk) (roAtom_vec_eq k hk)) ?_
    exact ih (fun j hj => hxs j (by simp [hj]))

private theorem roCells_matches_eq (envCtx : Arm64EnvCtx) :
    ∀ xs : List Nat, (∀ k ∈ xs, k < 24) → ∀ ms : BufMem,
      SymBufsMatch
        (xs.map fun k =>
          { base := envCtx.symAddr (12 + k), dq := .discarded, len := 16, chunk16 := some (fun _ => roCstVec k) })
        ms →
      ms = xs.map fun k =>
        BufCell.init (envCtx.symAddr (12 + k)) .discarded (roAtomBytes.getD k []) := by
  intro xs hxs ms hM
  induction xs generalizing ms with
  | nil => exact symBufsMatch_nil_elim hM
  | cons k ks ih =>
    rcases symBufsMatch_cons_elim hM with ⟨c, rest, rfl, hMc, hMr⟩
    have hk : k < 24 := hxs k (by simp)
    have hRestEq := ih (fun j hj => hxs j (by simp [hj])) rest hMr
    rcases hMc with ⟨bs, hCell, hBsLen, _, _, _, _, hCh⟩
    dsimp only at hBsLen
    have hSl := hCh (fun _ => roCstVec k) 0 rfl (by simp [lookupNat]) (show 16 * 0 + 16 ≤ 16 by decide)
    simp only [Nat.mul_zero, List.drop_zero, List.take_of_length_le (by omega : bs.length ≤ 16), Val.encodeLE] at hSl
    have hBsEq : bs = roAtomBytes.getD k [] := by
      have hLen' := roAtom_len_16 k hk
      have hEnc := leBytes128_word128_slice (bs := roAtomBytes.getD k []) (off := 0) (by omega)
      rw [roAtom_vec_eq k hk] at hEnc
      simp only [List.drop_zero, List.take_of_length_le (by omega : (roAtomBytes.getD k []).length ≤ 16)] at hEnc
      exact hSl.trans hEnc
    subst hBsEq hRestEq
    exact congrArg (· :: _) hCell

private theorem interpBufMem_roCells (envCtx : Arm64EnvCtx) (bs : List (BitVec 8)) (base : BitVec 64) :
    (interpBufMem arm64V4Arch.logic
      (.init base .full bs ::
        (List.range 24).map fun k =>
          BufCell.init (envCtx.symAddr (12 + k)) .discarded (roAtomBytes.getD k [])) ∗
      ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes) =
    (ptsTo base .full bs ∗ kyberEncNoiseRoSep envCtx) := by
  dsimp only [List.range, List.range.loop, List.map, roAtomBytes, List.getD, kyberEncNoiseRoSep]
  simp only [Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    interpBufMem_cons_eq, interpBufMem_nil_eq, AtomSep.sepConj_emp]
  sep_perm

set_option maxHeartbeats 600000 in
/-- `b163..b165 -> b166`: spills all 24 `.rodata` constants into stack slots (`stackHasCbd2Csts`)
    and finishes assembling `prf0 || prf1 || prf2 || prf3` at `[28896..29408)`. -/
private theorem b163_to_b166_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {stack prf0 prf1 prf2 prf3 : List (BitVec 8)}
    (hStackLen : stack.length = 32992)
    (hP0Len : prf0.length = 128) (hP1Len : prf1.length = 128)
    (hP2Len : prf2.length = 128) (hP3Len : prf3.length = 128)
    (h31984 : (stack.drop 31984).take 128 = prf0)
    (h32336 : (stack.drop 32336).take 128 = prf1)
    (h31456 : (stack.drop 31456).take 128 = prf2)
    (h12880 : (stack.drop 12880).take 128 = prf3)
    (h28912 : (stack.drop 28912).take 16 = (prf0.drop 16).take 16)
    (h28960 : (stack.drop 28960).take 16 = (prf0.drop 64).take 16)
    (h28992 : (stack.drop 28992).take 16 = (prf0.drop 96).take 16)
    (h29008 : (stack.drop 29008).take 16 = (prf0.drop 112).take 16)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      stackHasCbd2Csts stack' →
      (stack'.drop 28896).take 128 = prf0 →
      (stack'.drop 29024).take 128 = prf1 →
      (stack'.drop 29152).take 128 = prf2 →
      (stack'.drop 29280).take 128 = prf3 →
      (∀ j < 32992,
        ¬(1696 ≤ j ∧ j < 1728) →
        ¬(2128 ≤ j ∧ j < 2480) →
        ¬(28896 ≤ j ∧ j < 29408) →
        stack'[j]? = stack[j]?) →
      (ptsTo (ab 0) .full stack' ∗ kyberEncNoiseRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 166 (rB166Args (ab 0) (envCtx.symAddr 36) 0)
          (initRegs (keptAllocaPlan 32992))) :
    (ptsTo (ab 0) .full stack ∗ kyberEncNoiseRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 163
        [.int .w64 (envCtx.symAddr 13 &&& 0xfffffffffffff000#64),
         .int .w64 (ab 0 + 12880#64),
         .int .w64 (envCtx.symAddr 19 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 20 &&& 0xfffffffffffff000#64),
         .int .w64 (ab 0 + 24768#64),
         .int .w64 (ab 0 + 33056#64),
         .v128 (word128OfBytesLE prf0 48),
         .v128 (word128OfBytesLE prf0 80),
         .v128 (word128OfBytesLE prf1 0),
         .int .w64 (envCtx.symAddr 12 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 14 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 15 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 16 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 17 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 18 &&& 0xfffffffffffff000#64)]
        (initRegs (keptAllocaPlan 32992)) := by
  let bs0 := stack.take 32976
  let tail16 := stack.drop 32976
  have hBs0Len : bs0.length = 32976 := by simp [bs0, hStackLen]
  have hTailLen : tail16.length = 16 := by simp [tail16, hStackLen]
  let roCells : BufMem :=
    (List.range 24).map fun k => BufCell.init (envCtx.symAddr (12 + k)) .discarded (roAtomBytes.getD k [])
  let bases : Nat → BitVec 64 := fun i =>
    if i = 0 then ab 0 else envCtx.symAddr (11 + i)
  let f0 : Nat → BitVec 128 := fun k => word128OfBytesLE bs0 (16 * k)
  let sb0 : SymBuf := { base := ab 0, len := 32976, chunk16 := some f0 }
  let roBufs : List SymBuf :=
    (List.range 24).map fun k =>
      { base := envCtx.symAddr (12 + k), dq := .discarded, len := 16, chunk16 := some (fun _ => roCstVec k) }
  have hRoBufsEq :
      ((List.range 24).map fun k =>
        { base := bases (k + 1), dq := .discarded, len := 16, chunk16 := some (fun _ => roCstVec k) }) = roBufs := by
    refine List.map_congr_left fun k _ => ?_
    simp [bases, show 11 + (k + 1) = 12 + k by omega]
  let Stop166 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ bs1 : List (BitVec 8),
      out = .jump 166 (rB166Args (ab 0) (envCtx.symAddr 36) 0) (initRegs (keptAllocaPlan 32992)) ∧
      m' = .init (ab 0) .full bs1 :: roCells ∧
      bs1.length = 32976 ∧
      stackHasCbd2Csts bs1 ∧
      (bs1.drop 28896).take 128 = prf0 ∧
      (bs1.drop 29024).take 128 = prf1 ∧
      (bs1.drop 29152).take 128 = prf2 ∧
      (bs1.drop 29280).take 128 = prf3 ∧
      (∀ j < 32976, ¬(1696 ≤ j ∧ j < 1728) → ¬(2128 ≤ j ∧ j < 2480) →
        ¬(28896 ≤ j ∧ j < 29408) → bs1[j]? = bs0[j]?)
  have hReach163 : BufReaches (promoteFn mlkemV5KyberEnc_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase Stop166 163
      [.int .w64 (envCtx.symAddr 13 &&& 0xfffffffffffff000#64),
       .int .w64 (ab 0 + 12880#64),
       .int .w64 (envCtx.symAddr 19 &&& 0xfffffffffffff000#64),
       .int .w64 (envCtx.symAddr 20 &&& 0xfffffffffffff000#64),
       .int .w64 (ab 0 + 24768#64),
       .int .w64 (ab 0 + 33056#64),
       .v128 (word128OfBytesLE prf0 48),
       .v128 (word128OfBytesLE prf0 80),
       .v128 (word128OfBytesLE prf1 0),
       .int .w64 (envCtx.symAddr 12 &&& 0xfffffffffffff000#64),
       .int .w64 (envCtx.symAddr 14 &&& 0xfffffffffffff000#64),
       .int .w64 (envCtx.symAddr 15 &&& 0xfffffffffffff000#64),
       .int .w64 (envCtx.symAddr 16 &&& 0xfffffffffffff000#64),
       .int .w64 (envCtx.symAddr 17 &&& 0xfffffffffffff000#64),
       .int .w64 (envCtx.symAddr 18 &&& 0xfffffffffffff000#64)]
      (initRegs (keptAllocaPlan 32992)) (.init (ab 0) .full bs0 :: roCells) arm64BufRawSem := by
    have hMatch0 : SymBufsMatch (sb0 :: roBufs) (.init (ab 0) .full bs0 :: roCells) := by
      refine symBufsMatch_cons ?_ (roCells_symBufsMatch envCtx)
      have hInit := symBuf_matches_init_chunk16 (base := ab 0) (bs := bs0) (f := f0)
        (by omega) (fun k hk => by
          simpa [Val.encodeLE, f0] using (leBytes128_word128_slice (bs := bs0) (off := 16 * k) hk).symm)
      simpa [sb0, hBs0Len] using hInit
    have hBases : ∀ (i : Nat) (sb : SymBuf), (sb0 :: roBufs)[i]? = some sb → sb.base = bases i := by
      intro i sb h
      cases i with
      | zero => cases h; rfl
      | succ n =>
        simp only [List.getElem?_cons_succ, roBufs, List.getElem?_map] at h
        by_cases hn : n < 24
        · simp only [List.getElem?_range hn, Option.map_some] at h
          cases h; simp [bases, show 11 + (n + 1) = 12 + n by omega]
        · have hNone : (List.range 24)[n]? = none := List.getElem?_eq_none (by simp; omega)
          rw [hNone] at h; cases h
    have hSym : ∀ s sv, roSymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := by
      intro (s : Nat) sv h
      unfold roSymMap at h
      by_cases h1 : 12 ≤ s ∧ s ≤ 35
      · simp only [h1, and_self, ↓reduceIte] at h
        cases h
        have h1a : 12 ≤ s := h1.1
        have h1b : s ≤ 35 := h1.2
        simp [symVal_eval_ptr0, bases, show s - 11 ≠ 0 by omega, show 11 + (s - 11) = s by omega]
      · simp only [h1, ↓reduceIte] at h
        by_cases h2 : s = 36
        · simp only [h2, ↓reduceIte] at h
          cases h; simp [symVal_eval_ptr0, bases, h2]
        · simp only [h2, ↓reduceIte] at h; cases h
    have hAlloca : ∀ slot sv, byteAllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => cases h; rfl | succ n => cases h
    rcases b163_to_b165_step_core bases f0 roCstVec
      (word128OfBytesLE prf0 48) (word128OfBytesLE prf0 80) (word128OfBytesLE prf1 0) with
      ⟨sb1, hChain, hB1, hD1, hL1, hCh1, hK1, hRoMap, hPrfMap⟩
    rw [hRoBufsEq] at hChain
    have hArgsIn :
        ([.ptrPage 2 0, .ptr 0 12880, .ptrPage 8 0, .ptrPage 9 0,
          .ptr 0 24768, .ptr 0 33056,
          .val (.v128 (word128OfBytesLE prf0 48)),
          .val (.v128 (word128OfBytesLE prf0 80)),
          .val (.v128 (word128OfBytesLE prf1 0)),
          .ptrPage 1 0, .ptrPage 3 0, .ptrPage 4 0, .ptrPage 5 0, .ptrPage 6 0, .ptrPage 7 0] :
          List SymVal).map (SymVal.eval bases) =
        [.int .w64 (envCtx.symAddr 13 &&& 0xfffffffffffff000#64),
         .int .w64 (ab 0 + 12880#64),
         .int .w64 (envCtx.symAddr 19 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 20 &&& 0xfffffffffffff000#64),
         .int .w64 (ab 0 + 24768#64),
         .int .w64 (ab 0 + 33056#64),
         .v128 (word128OfBytesLE prf0 48),
         .v128 (word128OfBytesLE prf0 80),
         .v128 (word128OfBytesLE prf1 0),
         .int .w64 (envCtx.symAddr 12 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 14 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 15 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 16 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 17 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 18 &&& 0xfffffffffffff000#64)] := by
      simp only [List.map, symVal_eval_val, symVal_eval_ptr, symVal_eval_ptrPage0, bases, ↓reduceIte]
      rfl
    rw [← hArgsIn]
    refine MlKemV5BufSim.bufReaches_runBrChain 3 hBases hSym hAlloca hChain hMatch0 ?_
    intro m1 hM1
    rcases symBufsMatch_cons_elim hM1 with ⟨c1, rest1, rfl, hMc1, hMrest1⟩
    have hRestEq : rest1 = roCells := roCells_matches_eq envCtx (List.range 24)
      (fun k hk => List.mem_range.mp hk) rest1 hMrest1
    subst hRestEq
    rcases hMc1 with ⟨bs1, hCell1, hBs1Len, hLe1, hCo1, hC16_1, hC8_1, hCh16_1⟩
    have hM1' : sb1.Matches (.init (ab 0) .full bs1) :=
      ⟨bs1, by rw [hB1, hD1]; rfl, hBs1Len, hLe1, hCo1, hC16_1, hC8_1, hCh16_1⟩
    rw [hCell1, hB1, hD1]
    have hBs1Len' : bs1.length = 32976 := by rw [hBs1Len, hL1]
    have hArgsOut :
        ([.ptr 0 28896, .ptr 0 24784,
          .val (.int .w64 411#64), .val (.int .w64 8859#64),
          .ptr 0 12880, .ptr 25 0,
          .val (.int .w64 18426#64), .val (.int .w64 37463#64),
          .val (.int .w64 1017#64), .val (.int .w64 24313#64),
          .ptr 0 33056, .val (.int .w64 55004#64),
          .val (.int .w64 732#64), .val (.int .w64 608#64),
          .val (.int .w64 26675#64), .val (.int .w64 63965#64),
          .val (.int .w64 49373#64), .val (.int .w64 62209#64),
          .val (.int .w64 0#64), .val (.int .w64 20159#64),
          .val (.int .w64 8800#64), .val (.int .w64 64434#64),
          .val (.int .w64 63934#64), .val (.int .w64 21438#64),
          .val (.int .w64 39294#64), .val (.int .w64 64855#64),
          .val (.int .w64 63994#64)] : List SymVal).map (SymVal.eval bases) =
        rB166Args (ab 0) (envCtx.symAddr 36) 0 := by
      simp only [rB166Args, List.map, symVal_eval_val, symVal_eval_ptr, bases,
        show (25 : Nat) ≠ 0 by decide, ↓reduceIte, BitVec.add_zero]
      rfl
    rw [hArgsOut]
    have hRoAt : ∀ i < 24, lookupNat sb1.cache16 (roStackOffs.getD i 0) = some (roCstVec i) := by
      intro i hi
      have hG := congrArg (fun l => l[i]?) hRoMap
      simp only [List.getElem?_map, List.getElem?_range, hi] at hG
      have hLenRo : roStackOffs.length = 24 := rfl
      have hGet : roStackOffs[i]? = some (roStackOffs.getD i 0) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < roStackOffs.length)]
      rw [hGet] at hG
      exact Option.some.inj hG
    have hCst1 : stackHasCbd2Csts bs1 := by
      intro k v hK
      have hLk : lookupNat sb1.cache16 (16 * k) = some v := by
        unfold cbd2CstChunk at hK
        split at hK
        · cases hK; exact hRoAt 23 (by decide)
        · cases hK; exact hRoAt 14 (by decide)
        · cases hK; exact hRoAt 13 (by decide)
        · cases hK; exact hRoAt 11 (by decide)
        · cases hK; exact hRoAt 10 (by decide)
        · cases hK; exact hRoAt 9 (by decide)
        · cases hK; exact hRoAt 8 (by decide)
        · cases hK; exact hRoAt 7 (by decide)
        · cases hK; exact hRoAt 6 (by decide)
        · cases hK; exact hRoAt 5 (by decide)
        · cases hK; exact hRoAt 4 (by decide)
        · cases hK; exact hRoAt 3 (by decide)
        · cases hK; exact hRoAt 2 (by decide)
        · cases hK; exact hRoAt 22 (by decide)
        · cases hK; exact hRoAt 1 (by decide)
        · cases hK; exact hRoAt 21 (by decide)
        · cases hK; exact hRoAt 20 (by decide)
        · cases hK; exact hRoAt 0 (by decide)
        · cases hK; exact hRoAt 17 (by decide)
        · cases hK; exact hRoAt 16 (by decide)
        · cases hK; exact hRoAt 15 (by decide)
        · cases hK; exact hRoAt 12 (by decide)
        · cases hK; exact hRoAt 19 (by decide)
        · cases hK; exact hRoAt 18 (by decide)
        · cases hK
      exact (hM1'.get_cache16 hLk).2.2
    -- Helper: extract any of the 28 copied prf chunks from hPrfMap
    have hPrfAt : ∀ i < 28,
        (bs1.drop (b163PrfDstOffs.getD i 0)).take 16 =
          Val.encodeLE .w128 (.v128
            ([f0 1999, f0 2001, word128OfBytesLE prf0 48, word128OfBytesLE prf0 80,
              word128OfBytesLE prf1 0, f0 2022, f0 2023, f0 2024,
              f0 2025, f0 2026, f0 2027, f0 2028,
              f0 1966, f0 1967, f0 1968, f0 1969,
              f0 1970, f0 1971, f0 1972, f0 1973,
              f0 805, f0 806, f0 807, f0 808,
              f0 809, f0 810, f0 811, f0 812].getD i 0#128)) := by
      intro i hi
      let prfVals : List (BitVec 128) :=
        [f0 1999, f0 2001, word128OfBytesLE prf0 48, word128OfBytesLE prf0 80,
         word128OfBytesLE prf1 0, f0 2022, f0 2023, f0 2024,
         f0 2025, f0 2026, f0 2027, f0 2028,
         f0 1966, f0 1967, f0 1968, f0 1969,
         f0 1970, f0 1971, f0 1972, f0 1973,
         f0 805, f0 806, f0 807, f0 808,
         f0 809, f0 810, f0 811, f0 812]
      have hPrfMap' : b163PrfDstOffs.map (fun off => lookupNat sb1.cache16 off) = prfVals.map some := hPrfMap
      have hG := congrArg (fun l => l[i]?) hPrfMap'
      have hLenDst : b163PrfDstOffs.length = 28 := rfl
      have hLenVal : prfVals.length = 28 := rfl
      have hLk : lookupNat sb1.cache16 (b163PrfDstOffs.getD i 0) = some (prfVals.getD i 0#128) := by
        simp only [List.getElem?_map,
          List.getElem?_eq_getElem (show i < b163PrfDstOffs.length by omega),
          List.getElem?_eq_getElem (show i < prfVals.length by omega),
          Option.map_some, Option.some.injEq] at hG
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (show i < b163PrfDstOffs.length by omega),
          List.getElem?_eq_getElem (show i < prfVals.length by omega), Option.getD_some]
        exact hG
      exact (hM1'.get_cache16 hLk).2.2
    have hF0Slice : ∀ k, 16 * k + 16 ≤ 32976 →
        Val.encodeLE .w128 (.v128 (f0 k)) = (stack.drop (16 * k)).take 16 := by
      intro k hk
      have h1 := leBytes128_word128_slice (bs := bs0) (off := 16 * k) (by omega)
      have h2 : (bs0.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 :=
        list_slice_eq_of_getElem? fun j ha hb => by simp [bs0, List.getElem?_take_of_lt (by omega : j < 32976)]
      simpa [Val.encodeLE, f0] using h1.trans h2
    have hSub16 : ∀ (src : List (BitVec 8)) (baseOff subOff : Nat),
        src.length = 128 → subOff + 16 ≤ 128 →
        (stack.drop baseOff).take 128 = src →
        (stack.drop (baseOff + subOff)).take 16 = (src.drop subOff).take 16 := by
      intro src baseOff subOff _ hSub hEq
      have hD := congrArg (fun l => (l.drop subOff).take 16) hEq
      rw [List.drop_take, List.drop_drop, List.take_take] at hD
      simpa [Nat.min_eq_left (show 16 ≤ 128 - subOff by omega)] using hD
    have hJoin128 : ∀ (dstOff : Nat) (src : List (BitVec 8)),
        src.length = 128 →
        (∀ c : Fin 8, (bs1.drop (dstOff + 16 * c.val)).take 16 = (src.drop (16 * c.val)).take 16) →
        (bs1.drop dstOff).take 128 = src := by
      intro dstOff src hSLen hChunks
      apply List.ext_getElem?
      intro j
      by_cases hj : j < 128
      · have hC : j / 16 < 8 := by omega
        have hM : j % 16 < 16 := Nat.mod_lt _ (by decide)
        have hEq := congrArg (fun l => l[j % 16]?) (hChunks ⟨j / 16, hC⟩)
        simp only [List.getElem?_take, hM, ↓reduceIte, List.getElem?_drop] at hEq
        have h1 : dstOff + 16 * (j / 16) + j % 16 = dstOff + j := by omega
        have h2 : 16 * (j / 16) + j % 16 = j := Nat.div_add_mod j 16
        rw [h1, h2] at hEq
        simp [hj, List.getElem?_drop, hEq]
      · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
            List.getElem?_eq_none (by omega)]
    have hKeep4 : ∀ off, (off = 28912 ∨ off = 28960 ∨ off = 28992 ∨ off = 29008) →
        (bs1.drop off).take 16 = (stack.drop off).take 16 := by
      intro off hOff
      refine list_slice_eq_of_getElem? fun j ha hb => ?_
      have hMiss : lookupNat sb1.cache16 (16 * (j / 16)) = none := by
        refine lookupNat_none_of_all
          (P := fun k => k = 1696 || k = 1712 || (2128 ≤ k && k < 2480) ||
            (28896 ≤ k && k < 29408 && k ≠ 28912 && k ≠ 28960 && k ≠ 28992 && k ≠ 29008)) hK1 ?_
        have hQ : 16 * (j / 16) = off := by omega
        rw [hQ]
        rcases hOff with rfl | rfl | rfl | rfl <;> decide
      rw [symBuf_matches_chunk16_byte hM1' hCh1 (by omega) (by rw [hL1]) (fun k _ => rfl)
        (by rw [hL1]; omega) hMiss]
      simp [bs0, List.getElem?_take_of_lt (by omega : j < 32976)]
    have hPrfAtD : ∀ (i dstOff : Nat) (v : BitVec 128), i < 28 →
        b163PrfDstOffs.getD i 0 = dstOff →
        ([f0 1999, f0 2001, word128OfBytesLE prf0 48, word128OfBytesLE prf0 80,
          word128OfBytesLE prf1 0, f0 2022, f0 2023, f0 2024,
          f0 2025, f0 2026, f0 2027, f0 2028,
          f0 1966, f0 1967, f0 1968, f0 1969,
          f0 1970, f0 1971, f0 1972, f0 1973,
          f0 805, f0 806, f0 807, f0 808,
          f0 809, f0 810, f0 811, f0 812].getD i 0#128) = v →
        (bs1.drop dstOff).take 16 = Val.encodeLE .w128 (.v128 v) := by
      intro i dstOff v hi hDst hV
      rw [← hDst, ← hV]
      exact hPrfAt i hi
    have hOutP0 : (bs1.drop 28896).take 128 = prf0 := by
      refine hJoin128 28896 prf0 hP0Len fun c => ?_
      fin_cases c
      · have h := hPrfAtD 0 28896 (f0 1999) (by decide) rfl rfl; rw [hF0Slice 1999 (by decide)] at h
        exact h.trans (hSub16 prf0 31984 0 hP0Len (by decide) h31984)
      · exact (hKeep4 28912 (by omega)).trans h28912
      · have h := hPrfAtD 1 28928 (f0 2001) (by decide) rfl rfl; rw [hF0Slice 2001 (by decide)] at h
        exact h.trans (hSub16 prf0 31984 32 hP0Len (by decide) h31984)
      · have h := hPrfAtD 2 28944 (word128OfBytesLE prf0 48) (by decide) rfl rfl
        exact h.trans (leBytes128_word128_slice (bs := prf0) (off := 48) (by omega))
      · exact (hKeep4 28960 (by omega)).trans h28960
      · have h := hPrfAtD 3 28976 (word128OfBytesLE prf0 80) (by decide) rfl rfl
        exact h.trans (leBytes128_word128_slice (bs := prf0) (off := 80) (by omega))
      · exact (hKeep4 28992 (by omega)).trans h28992
      · exact (hKeep4 29008 (by omega)).trans h29008
    have hOutP1 : (bs1.drop 29024).take 128 = prf1 := by
      refine hJoin128 29024 prf1 hP1Len fun c => ?_
      fin_cases c
      · have h := hPrfAtD 4 29024 (word128OfBytesLE prf1 0) (by decide) rfl rfl
        exact h.trans (leBytes128_word128_slice (bs := prf1) (off := 0) (by omega))
      · have h := hPrfAtD 5 29040 (f0 2022) (by decide) rfl rfl; rw [hF0Slice 2022 (by decide)] at h
        exact h.trans (hSub16 prf1 32336 16 hP1Len (by decide) h32336)
      · have h := hPrfAtD 6 29056 (f0 2023) (by decide) rfl rfl; rw [hF0Slice 2023 (by decide)] at h
        exact h.trans (hSub16 prf1 32336 32 hP1Len (by decide) h32336)
      · have h := hPrfAtD 7 29072 (f0 2024) (by decide) rfl rfl; rw [hF0Slice 2024 (by decide)] at h
        exact h.trans (hSub16 prf1 32336 48 hP1Len (by decide) h32336)
      · have h := hPrfAtD 8 29088 (f0 2025) (by decide) rfl rfl; rw [hF0Slice 2025 (by decide)] at h
        exact h.trans (hSub16 prf1 32336 64 hP1Len (by decide) h32336)
      · have h := hPrfAtD 9 29104 (f0 2026) (by decide) rfl rfl; rw [hF0Slice 2026 (by decide)] at h
        exact h.trans (hSub16 prf1 32336 80 hP1Len (by decide) h32336)
      · have h := hPrfAtD 10 29120 (f0 2027) (by decide) rfl rfl; rw [hF0Slice 2027 (by decide)] at h
        exact h.trans (hSub16 prf1 32336 96 hP1Len (by decide) h32336)
      · have h := hPrfAtD 11 29136 (f0 2028) (by decide) rfl rfl; rw [hF0Slice 2028 (by decide)] at h
        exact h.trans (hSub16 prf1 32336 112 hP1Len (by decide) h32336)
    have hOutP2 : (bs1.drop 29152).take 128 = prf2 := by
      refine hJoin128 29152 prf2 hP2Len fun c => ?_
      fin_cases c
      · have h := hPrfAtD 12 29152 (f0 1966) (by decide) rfl rfl; rw [hF0Slice 1966 (by decide)] at h
        exact h.trans (hSub16 prf2 31456 0 hP2Len (by decide) h31456)
      · have h := hPrfAtD 13 29168 (f0 1967) (by decide) rfl rfl; rw [hF0Slice 1967 (by decide)] at h
        exact h.trans (hSub16 prf2 31456 16 hP2Len (by decide) h31456)
      · have h := hPrfAtD 14 29184 (f0 1968) (by decide) rfl rfl; rw [hF0Slice 1968 (by decide)] at h
        exact h.trans (hSub16 prf2 31456 32 hP2Len (by decide) h31456)
      · have h := hPrfAtD 15 29200 (f0 1969) (by decide) rfl rfl; rw [hF0Slice 1969 (by decide)] at h
        exact h.trans (hSub16 prf2 31456 48 hP2Len (by decide) h31456)
      · have h := hPrfAtD 16 29216 (f0 1970) (by decide) rfl rfl; rw [hF0Slice 1970 (by decide)] at h
        exact h.trans (hSub16 prf2 31456 64 hP2Len (by decide) h31456)
      · have h := hPrfAtD 17 29232 (f0 1971) (by decide) rfl rfl; rw [hF0Slice 1971 (by decide)] at h
        exact h.trans (hSub16 prf2 31456 80 hP2Len (by decide) h31456)
      · have h := hPrfAtD 18 29248 (f0 1972) (by decide) rfl rfl; rw [hF0Slice 1972 (by decide)] at h
        exact h.trans (hSub16 prf2 31456 96 hP2Len (by decide) h31456)
      · have h := hPrfAtD 19 29264 (f0 1973) (by decide) rfl rfl; rw [hF0Slice 1973 (by decide)] at h
        exact h.trans (hSub16 prf2 31456 112 hP2Len (by decide) h31456)
    have hOutP3 : (bs1.drop 29280).take 128 = prf3 := by
      refine hJoin128 29280 prf3 hP3Len fun c => ?_
      fin_cases c
      · have h := hPrfAtD 20 29280 (f0 805) (by decide) rfl rfl; rw [hF0Slice 805 (by decide)] at h
        exact h.trans (hSub16 prf3 12880 0 hP3Len (by decide) h12880)
      · have h := hPrfAtD 21 29296 (f0 806) (by decide) rfl rfl; rw [hF0Slice 806 (by decide)] at h
        exact h.trans (hSub16 prf3 12880 16 hP3Len (by decide) h12880)
      · have h := hPrfAtD 22 29312 (f0 807) (by decide) rfl rfl; rw [hF0Slice 807 (by decide)] at h
        exact h.trans (hSub16 prf3 12880 32 hP3Len (by decide) h12880)
      · have h := hPrfAtD 23 29328 (f0 808) (by decide) rfl rfl; rw [hF0Slice 808 (by decide)] at h
        exact h.trans (hSub16 prf3 12880 48 hP3Len (by decide) h12880)
      · have h := hPrfAtD 24 29344 (f0 809) (by decide) rfl rfl; rw [hF0Slice 809 (by decide)] at h
        exact h.trans (hSub16 prf3 12880 64 hP3Len (by decide) h12880)
      · have h := hPrfAtD 25 29360 (f0 810) (by decide) rfl rfl; rw [hF0Slice 810 (by decide)] at h
        exact h.trans (hSub16 prf3 12880 80 hP3Len (by decide) h12880)
      · have h := hPrfAtD 26 29376 (f0 811) (by decide) rfl rfl; rw [hF0Slice 811 (by decide)] at h
        exact h.trans (hSub16 prf3 12880 96 hP3Len (by decide) h12880)
      · have h := hPrfAtD 27 29392 (f0 812) (by decide) rfl rfl; rw [hF0Slice 812 (by decide)] at h
        exact h.trans (hSub16 prf3 12880 112 hP3Len (by decide) h12880)
    refine BufReaches.done _ _ _ _ ⟨bs1, rfl, rfl, hBs1Len', hCst1, hOutP0, hOutP1, hOutP2, hOutP3, ?_⟩
    intro j hIdx hN1 hN2 hN3
    have hMiss : lookupNat sb1.cache16 (16 * (j / 16)) = none := by
      refine lookupNat_none_of_all
        (P := fun k => k = 1696 || k = 1712 || (2128 ≤ k && k < 2480) ||
          (28896 ≤ k && k < 29408 && k ≠ 28912 && k ≠ 28960 && k ≠ 28992 && k ≠ 29008)) hK1 ?_
      simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        decide_eq_false_iff_not, ne_eq]
      omega
    exact symBuf_matches_chunk16_byte hM1' hCh1 (by omega) (by rw [hL1]) (fun k _ => rfl)
      (by rw [hL1]; exact hIdx) hMiss
  have hReach163K := MlKemV5BufSim.bufReaches_keptAllocaPlan (sz := 32992) hReach163
  have hSplitPre :
      (ptsTo (ab 0) .full stack ∗ kyberEncNoiseRoSep envCtx ∗ F) =
      interpBufMem arm64V4Arch.logic (.init (ab 0) .full bs0 :: roCells) ∗
        (ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
         ptsTo (ab 0 + 32976#64) .full tail16 ∗ F) := by
    have hApp : ptsTo (ab 0) .full stack =
        (ptsTo (ab 0) .full bs0 ∗ ptsTo (ab 0 + 32976#64) .full tail16) := by
      have hEq : stack = bs0 ++ tail16 := (List.take_append_drop 32976 stack).symm
      conv_lhs => rw [hEq]
      simpa [hBs0Len] using ptsTo_append (bs1 := bs0) (bs2 := tail16)
        (by rw [hBs0Len, hTailLen]; decide)
    have hRo := interpBufMem_roCells envCtx bs0 (ab 0)
    rw [hApp]
    calc ((ptsTo (ab 0) .full bs0 ∗ ptsTo (ab 0 + 32976#64) .full tail16) ∗
            kyberEncNoiseRoSep envCtx ∗ F)
        = (ptsTo (ab 0) .full bs0 ∗ kyberEncNoiseRoSep envCtx) ∗
            (ptsTo (ab 0 + 32976#64) .full tail16 ∗ F) := by sep_perm
      _ = (interpBufMem arm64V4Arch.logic (.init (ab 0) .full bs0 :: roCells) ∗
            ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes) ∗
            (ptsTo (ab 0 + 32976#64) .full tail16 ∗ F) := by rw [← hRo]
      _ = _ := by sep_perm
  rw [hSplitPre]
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_kyberEnc hReach163K ?_ ?_
  · intro nb nvs nrs m1 hStop1
    rcases hStop1 with ⟨bs1, hOut1, rfl, hBs1Len, hCst1, hP0', hP1', hP2', hP3', hPres1⟩
    cases hOut1
    let stack' := bs1 ++ tail16
    have hStack'Len : stack'.length = 32992 := by simp [stack', hBs1Len, hTailLen]
    have hJoinPost :
        (interpBufMem arm64V4Arch.logic (.init (ab 0) .full bs1 :: roCells) ∗
          (ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
           ptsTo (ab 0 + 32976#64) .full tail16 ∗ F)) =
        (ptsTo (ab 0) .full stack' ∗ kyberEncNoiseRoSep envCtx ∗ F) := by
      have hRo := interpBufMem_roCells envCtx bs1 (ab 0)
      have hApp : ptsTo (ab 0) .full stack' =
          (ptsTo (ab 0) .full bs1 ∗ ptsTo (ab 0 + 32976#64) .full tail16) := by
        simpa [stack', hBs1Len] using ptsTo_append (bs1 := bs1) (bs2 := tail16)
          (by rw [hBs1Len, hTailLen]; decide)
      calc (interpBufMem arm64V4Arch.logic (.init (ab 0) .full bs1 :: roCells) ∗
              (ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
               ptsTo (ab 0 + 32976#64) .full tail16 ∗ F))
          = (interpBufMem arm64V4Arch.logic (.init (ab 0) .full bs1 :: roCells) ∗
              ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes) ∗
              (ptsTo (ab 0 + 32976#64) .full tail16 ∗ F) := by sep_perm
        _ = (ptsTo (ab 0) .full bs1 ∗ kyberEncNoiseRoSep envCtx) ∗
              (ptsTo (ab 0 + 32976#64) .full tail16 ∗ F) := by rw [hRo]
        _ = (ptsTo (ab 0) .full bs1 ∗ ptsTo (ab 0 + 32976#64) .full tail16) ∗
              kyberEncNoiseRoSep envCtx ∗ F := by sep_perm
        _ = ptsTo (ab 0) .full stack' ∗ kyberEncNoiseRoSep envCtx ∗ F := by rw [← hApp]
    rw [hJoinPost]
    have hSlApp : ∀ off n, off + n ≤ 32976 → (stack'.drop off).take n = (bs1.drop off).take n := by
      intro off n hle
      simp only [stack']
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hBs1Len]; omega)]
    have hCst' : stackHasCbd2Csts stack' := by
      intro k v hK
      have hkLt : 16 * k + 16 ≤ 32976 := by
        have := cbd2CstChunk_bounds hK; omega
      rw [hSlApp (16 * k) 16 hkLt]
      exact hCst1 k v hK
    refine hCont stack' hStack'Len hCst'
      (by rw [hSlApp 28896 128 (by decide)]; exact hP0')
      (by rw [hSlApp 29024 128 (by decide)]; exact hP1')
      (by rw [hSlApp 29152 128 (by decide)]; exact hP2')
      (by rw [hSlApp 29280 128 (by decide)]; exact hP3') ?_
    intro j hIdx hN1 hN2 hN3
    by_cases hLt : j < 32976
    · rw [show stack'[j]? = bs1[j]? by simp [stack', List.getElem?_append_left, hBs1Len, hLt]]
      rw [hPres1 j hLt hN1 hN2 hN3]
      simp [bs0, List.getElem?_take_of_lt hLt]
    · rw [show stack'[j]? = tail16[j - 32976]? by
        simp [stack', List.getElem?_append_right, hBs1Len, show 32976 ≤ j by omega]]
      simp [tail16, List.getElem?_drop, show 32976 + (j - 32976) = j by omega]
  · intro _ _ _ hStop1; rcases hStop1 with ⟨_, hOut1, _⟩; cases hOut1

/-- One complete outer iteration `idx : Fin 4` (`b166 -> b166/b192`): CBD2 + FwdNTT of `prfI`
    into `[24768 + 512 * idx .. +512)`. -/
private theorem rIter_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {stack prfI : List (BitVec 8)} (idx : Fin 4)
    (hStackLen : stack.length = 32992) (hCst : stackHasCbd2Csts stack)
    (hPrfLen : prfI.length = 128)
    (hPrf : (stack.drop (28896 + 128 * idx.val)).take 128 = prfI)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      stackHasCbd2Csts stack' →
      (stack'.drop (24768 + 512 * idx.val)).take 512 =
        Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prfI)) →
      (∀ j < 32992,
        ¬(1728 ≤ j ∧ j < 2128) →
        ¬(12880 ≤ j ∧ j < 13392) →
        ¬(24768 + 512 * idx.val ≤ j ∧ j < 24768 + 512 * idx.val + 512) →
        ¬(32984 ≤ j ∧ j < 32992) →
        stack'[j]? = stack[j]?) →
      (ptsTo (ab 0) .full stack' ∗ kyberEncNoiseRoSep envCtx ∗ F) ⊢
        if hLt : idx.val < 3 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
            post tailPost 166 (rB166Args (ab 0) (envCtx.symAddr 36) ⟨idx.val + 1, by omega⟩)
            (initRegs (keptAllocaPlan 32992))
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
            post tailPost 192 [.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)]
            (initRegs (keptAllocaPlan 32992))) :
    (ptsTo (ab 0) .full stack ∗ kyberEncNoiseRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 166 (rB166Args (ab 0) (envCtx.symAddr 36) idx)
        (initRegs (keptAllocaPlan 32992)) := by
  refine rCbd2_wp idx hStackLen hCst hPrfLen hPrf ?_
  intro stack1 hLen1 hPoly1 hPres1
  have hCst1 : stackHasCbd2Csts stack1 := by
    intro k v hK
    have hkBnd : 16 * k + 16 ≤ 32992 ∧ ¬(1728 ≤ 16 * k ∧ 16 * k < 2128) ∧
        16 * k + 16 ≤ 12880 ∧ 16 * k + 16 ≤ 32984 := by
      have := cbd2CstChunk_bounds hK; omega
    rw [list_slice_eq_of_getElem? (ys := stack)
      (fun j ha hb => hPres1 j (by omega) (by omega) (by omega) (by omega))]
    exact hCst k v hK
  -- Extract zetaAtom from kyberEncNoiseRoSep envCtx for rFwdNtt_wp
  let roRest : SepProp :=
    ptsTo (envCtx.symAddr 12) .discarded cst16_off25e0Atom.bytes ∗
    ptsTo (envCtx.symAddr 13) .discarded cst16_off2630Atom.bytes ∗
    ptsTo (envCtx.symAddr 14) .discarded cst16_off2650Atom.bytes ∗
    ptsTo (envCtx.symAddr 15) .discarded cst16_off2660Atom.bytes ∗
    ptsTo (envCtx.symAddr 16) .discarded cst16_off2670Atom.bytes ∗
    ptsTo (envCtx.symAddr 17) .discarded cst16_off2680Atom.bytes ∗
    ptsTo (envCtx.symAddr 18) .discarded cst16_off2690Atom.bytes ∗
    ptsTo (envCtx.symAddr 19) .discarded cst16_off26a0Atom.bytes ∗
    ptsTo (envCtx.symAddr 20) .discarded cst16_off26b0Atom.bytes ∗
    ptsTo (envCtx.symAddr 21) .discarded cst16_off26c0Atom.bytes ∗
    ptsTo (envCtx.symAddr 22) .discarded cst16_off26d0Atom.bytes ∗
    ptsTo (envCtx.symAddr 23) .discarded cst16_off26e0Atom.bytes ∗
    ptsTo (envCtx.symAddr 24) .discarded cst16_off25a0Atom.bytes ∗
    ptsTo (envCtx.symAddr 25) .discarded cst16_off26f0Atom.bytes ∗
    ptsTo (envCtx.symAddr 26) .discarded cst16_off2700Atom.bytes ∗
    ptsTo (envCtx.symAddr 27) .discarded cst16_off25b0Atom.bytes ∗
    ptsTo (envCtx.symAddr 28) .discarded cst16_off25c0Atom.bytes ∗
    ptsTo (envCtx.symAddr 29) .discarded cst16_off25d0Atom.bytes ∗
    ptsTo (envCtx.symAddr 30) .discarded cst16_off25f0Atom.bytes ∗
    ptsTo (envCtx.symAddr 31) .discarded cst16_off2600Atom.bytes ∗
    ptsTo (envCtx.symAddr 32) .discarded cst16_off2610Atom.bytes ∗
    ptsTo (envCtx.symAddr 33) .discarded cst16_off2620Atom.bytes ∗
    ptsTo (envCtx.symAddr 34) .discarded cst16_off2640Atom.bytes ∗
    ptsTo (envCtx.symAddr 35) .discarded cst16_off2710Atom.bytes
  have hRoSplit : kyberEncNoiseRoSep envCtx =
      (ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ roRest) := by
    dsimp only [kyberEncNoiseRoSep, roRest]; sep_perm
  rw [hRoSplit, AtomSep.sepConj_assoc]
  refine rFwdNtt_wp idx hLen1 hCst1 (neonCbd2Poly16_size prfI) hPoly1 ?_
  intro stack2 hLen2 hOut2 hPres2
  have hReRo :
      (ptsTo (ab 0) .full stack2 ∗
        ptsTo (envCtx.symAddr 36) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ roRest ∗ F) =
      (ptsTo (ab 0) .full stack2 ∗ kyberEncNoiseRoSep envCtx ∗ F) := by
    rw [hRoSplit]; sep_perm
  rw [hReRo]
  have hCst2 : stackHasCbd2Csts stack2 := by
    intro k v hK
    have hkBnd : 16 * k + 16 ≤ 32992 ∧ ¬(1728 ≤ 16 * k ∧ 16 * k < 2128) ∧
        16 * k + 16 ≤ 24768 := by
      have := cbd2CstChunk_bounds hK; omega
    rw [list_slice_eq_of_getElem? (ys := stack1) (fun j ha hb => hPres2 j (by omega) (by omega) (by omega))]
    exact hCst1 k v hK
  refine hCont stack2 hLen2 hCst2 hOut2 ?_
  intro j hIdx hN1 hN2 hN3 hN4
  rw [hPres2 j hIdx hN1 hN3, hPres1 j hIdx hN1 hN2 hN4]

/-- Complete pure loop `b163..b191 -> b192`: spills `.rodata` constants (`stackHasCbd2Csts`),
    assembles `prf0..3`, and computes `r_hat[0..3]` at `[24768..26816)`. -/
private theorem kyberEncV5_b163_to_b192
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {stack prf0 prf1 prf2 prf3 : List (BitVec 8)}
    (hStackLen : stack.length = 32992)
    (hP0Len : prf0.length = 128) (hP1Len : prf1.length = 128)
    (hP2Len : prf2.length = 128) (hP3Len : prf3.length = 128)
    (h31984 : (stack.drop 31984).take 128 = prf0)
    (h32336 : (stack.drop 32336).take 128 = prf1)
    (h31456 : (stack.drop 31456).take 128 = prf2)
    (h12880 : (stack.drop 12880).take 128 = prf3)
    (h28912 : (stack.drop 28912).take 16 = (prf0.drop 16).take 16)
    (h28960 : (stack.drop 28960).take 16 = (prf0.drop 64).take 16)
    (h28992 : (stack.drop 28992).take 16 = (prf0.drop 96).take 16)
    (h29008 : (stack.drop 29008).take 16 = (prf0.drop 112).take 16)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      stackHasCbd2Csts stack' →
      (stack'.drop 24768).take 512 = Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf0)) →
      (stack'.drop 25280).take 512 = Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf1)) →
      (stack'.drop 25792).take 512 = Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf2)) →
      (stack'.drop 26304).take 512 = Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf3)) →
      (∀ j < 32992,
        ¬(1696 ≤ j ∧ j < 2480) →
        ¬(12880 ≤ j ∧ j < 13392) →
        ¬(24768 ≤ j ∧ j < 26816) →
        ¬(28896 ≤ j ∧ j < 29408) →
        ¬(32984 ≤ j ∧ j < 32992) →
        stack'[j]? = stack[j]?) →
      (ptsTo (ab 0) .full stack' ∗ kyberEncNoiseRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 192 [.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)]
          (initRegs (keptAllocaPlan 32992))) :
    (ptsTo (ab 0) .full stack ∗ kyberEncNoiseRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 163
        [.int .w64 (envCtx.symAddr 13 &&& 0xfffffffffffff000#64),
         .int .w64 (ab 0 + 12880#64),
         .int .w64 (envCtx.symAddr 19 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 20 &&& 0xfffffffffffff000#64),
         .int .w64 (ab 0 + 24768#64),
         .int .w64 (ab 0 + 33056#64),
         .v128 (word128OfBytesLE prf0 48),
         .v128 (word128OfBytesLE prf0 80),
         .v128 (word128OfBytesLE prf1 0),
         .int .w64 (envCtx.symAddr 12 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 14 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 15 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 16 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 17 &&& 0xfffffffffffff000#64),
         .int .w64 (envCtx.symAddr 18 &&& 0xfffffffffffff000#64)]
        (initRegs (keptAllocaPlan 32992)) := by
  refine b163_to_b166_wp hStackLen hP0Len hP1Len hP2Len hP3Len
    h31984 h32336 h31456 h12880 h28912 h28960 h28992 h29008 ?_
  intro s0 hL0 hC0 h0p0 h0p1 h0p2 h0p3 hPres0
  refine rIter_wp 0 hL0 hC0 hP0Len h0p0 ?_
  intro s1 hL1 hC1 hR0 hPres1
  simp only [Fin.val_zero, show (0 : Nat) < 3 by decide, ↓reduceDIte]
  have h1p1 : (s1.drop 29024).take 128 = prf1 := by
    rw [list_slice_eq_of_getElem? (ys := s0) (fun j ha hb => hPres1 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)))]
    exact h0p1
  refine rIter_wp 1 hL1 hC1 hP1Len h1p1 ?_
  intro s2 hL2 hC2 hR1 hPres2
  simp only [Fin.val_one, show (1 : Nat) < 3 by decide, ↓reduceDIte]
  have h2p2 : (s2.drop 29152).take 128 = prf2 := by
    rw [list_slice_eq_of_getElem? (ys := s0) (fun j ha hb => by
      rw [hPres2 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hPres1 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))])]
    exact h0p2
  refine rIter_wp 2 hL2 hC2 hP2Len h2p2 ?_
  intro s3 hL3 hC3 hR2 hPres3
  simp only [show (2 : Fin 4).val < 3 by decide, ↓reduceDIte]
  have h3p3 : (s3.drop 29280).take 128 = prf3 := by
    rw [list_slice_eq_of_getElem? (ys := s0) (fun j ha hb => by
      rw [hPres3 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hPres2 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hPres1 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))])]
    exact h0p3
  refine rIter_wp 3 hL3 hC3 hP3Len h3p3 ?_
  intro s4 hL4 hC4 hR3 hPres4
  simp only [show ¬((3 : Fin 4).val < 3) by decide, ↓reduceDIte]
  have hR0' : (s4.drop 24768).take 512 = Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf0)) := by
    rw [list_slice_eq_of_getElem? (ys := s1) (fun j ha hb => by
      rw [hPres4 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hPres3 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hPres2 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))])]
    exact hR0
  have hR1' : (s4.drop 25280).take 512 = Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf1)) := by
    rw [list_slice_eq_of_getElem? (ys := s2) (fun j ha hb => by
      rw [hPres4 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hPres3 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))])]
    exact hR1
  have hR2' : (s4.drop 25792).take 512 = Encaps2Defs.poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 prf2)) := by
    rw [list_slice_eq_of_getElem? (ys := s3) (fun j ha hb =>
      hPres4 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)))]
    exact hR2
  refine hCont s4 hL4 hC4 hR0' hR1' hR2' hR3 ?_
  intro j hIdx hN1 hN2 hN3 hN4 hN5
  rw [hPres4 j hIdx (by omega) hN2 (by omega) hN5,
      hPres3 j hIdx (by omega) hN2 (by omega) hN5,
      hPres2 j hIdx (by omega) hN2 (by omega) hN5,
      hPres1 j hIdx (by omega) hN2 (by omega) hN5,
      hPres0 j hIdx (by omega) (by omega) hN4]

/-! ### Section 6: Call Blocks (`b161`, `b162`, `b192`, `b193`, `b203`) & Public `kyberEncV5_noise_ok` -/

private theorem arm64WpPromotedBlock_kept_step
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {blkId : BlockId} {blk : V4Block} {ops : List PromotedOp}
    {args : List Val} {P : SepProp}
    (hBlk : mlkemV5KyberEnc_l1.blocks[blkId]? = some blk)
    (hOps : blk.ops.map PromotedOp.orig = ops)
    (hStep : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs => arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1
            (keptAllocaPlan 32992) post tailPost nb nvs nrs
        | .ret vals _ => |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas
            (keptAllocaPlan 32992) ab ∗ post vals))
      (fun vals => |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberEnc_l1.allocas
            (keptAllocaPlan 32992) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase ops args.reverse []
        (fun e r => evalPromotedTerm blk.term e r))) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
      post tailPost blkId args [] := by
  refine Entails.trans hStep ?_
  have hEq := ProofLib.Core.V5.evalPromotedBlockStep_of_eq mlkemV5KyberEnc_l1
    (keptAllocaPlan 32992) envCtx.symAddr ab cfg.tlsBase blkId hBlk args []
  rw [ProofLib.Core.V5.promoteBlock_ops_empty (keptAllocaPlan 32992) blkId blk rfl rfl, hOps] at hEq
  rw [← hEq]
  exact arm64WpPromotedBlock_step checkMem2Reg_kyberEnc

private theorem decodeLE_leBytes128 (w : BitVec 128) :
    Val.decodeLE .w128 (leBytes128 w) = .v128 w := by
  simp [Val.decodeLE, AtomSep.Pure.word128OfBytesLE_leBytes128]

private theorem encodeLE_decodeLE_leBytes128 (w : BitVec 128) :
    Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 w)) = leBytes128 w := by
  simp [Val.encodeLE, decodeLE_leBytes128]

private theorem applyWritesRev_getElem?_of_all {bs : List (BitVec 8)}
    {ws : List (Nat × List (BitVec 8))} {P : Nat → Nat → Bool} {idx : Nat}
    (hB : writesInBounds bs.length ws)
    (hAll : ws.all (fun w => P w.1 w.2.length) = true)
    (hOut : ∀ off len, P off len = true → idx < off ∨ off + len ≤ idx) :
    (applyWritesRev bs ws)[idx]? = bs[idx]? :=
  applyWritesRev_getElem?_eq hB fun p hMem => hOut p.1 p.2.length (List.all_eq_true.mp hAll p hMem)

private theorem applyWritesRev_slice_eq_of_lookup {bs : List (BitVec 8)}
    {ws : List (Nat × List (BitVec 8))} {off n : Nat} {val : List (BitVec 8)}
    (hB : writesInBounds bs.length ws)
    (hLk : lookupBytes (fun _ _ => none) ws off n = some val) :
    ((applyWritesRev bs ws).drop off).take n = val :=
  lookupBytes_sound (fun _ _ _ h => by cases h) hB hLk

private def updateBytes2 (bs : List (BitVec 8)) (o0 : Nat) (p0 : List (BitVec 8))
    (o1 : Nat) (p1 : List (BitVec 8)) : List (BitVec 8) :=
  updateBytes (updateBytes bs o0 p0) o1 p1

private theorem updateBytes2_length {bs p0 p1 : List (BitVec 8)} {o0 o1 : Nat}
    (h0 : o0 + p0.length ≤ bs.length) (h1 : o1 + p1.length ≤ bs.length) :
    (updateBytes2 bs o0 p0 o1 p1).length = bs.length := by
  dsimp only [updateBytes2]
  rw [updateBytes_length _ _ _ (by rw [updateBytes_length _ _ _ h0]; exact h1),
      updateBytes_length _ _ _ h0]

private theorem updateBytes2_slice_0 {bs p0 p1 : List (BitVec 8)} {o0 o1 : Nat}
    (h0 : o0 + p0.length ≤ bs.length) (h1 : o1 + p1.length ≤ bs.length)
    (hDisj : o0 + p0.length ≤ o1 ∨ o1 + p1.length ≤ o0) :
    ((updateBytes2 bs o0 p0 o1 p1).drop o0).take p0.length = p0 := by
  dsimp only [updateBytes2]
  rw [updateBytes_slice_disjoint _ _ _ _ _ (by rw [updateBytes_length _ _ _ h0]; exact h1)
        (by omega),
      updateBytes_slice_eq _ _ _ h0]

private theorem updateBytes2_slice_1 {bs p0 p1 : List (BitVec 8)} {o0 o1 : Nat}
    (h0 : o0 + p0.length ≤ bs.length) (h1 : o1 + p1.length ≤ bs.length) :
    ((updateBytes2 bs o0 p0 o1 p1).drop o1).take p1.length = p1 := by
  dsimp only [updateBytes2]
  exact updateBytes_slice_eq _ _ _ (by rw [updateBytes_length _ _ _ h0]; exact h1)

private theorem updateBytes2_slice_disjoint {bs p0 p1 : List (BitVec 8)} {o0 o1 a n : Nat}
    (h0 : o0 + p0.length ≤ bs.length) (h1 : o1 + p1.length ≤ bs.length)
    (hD0 : a + n ≤ o0 ∨ o0 + p0.length ≤ a) (hD1 : a + n ≤ o1 ∨ o1 + p1.length ≤ a) :
    ((updateBytes2 bs o0 p0 o1 p1).drop a).take n = (bs.drop a).take n := by
  dsimp only [updateBytes2]
  rw [updateBytes_slice_disjoint _ _ _ _ _ (by rw [updateBytes_length _ _ _ h0]; exact h1) hD1,
      updateBytes_slice_disjoint _ _ _ _ _ h0 hD0]

private theorem updateBytes2_getElem?_outside {bs p0 p1 : List (BitVec 8)} {o0 o1 idx : Nat}
    (h0 : o0 + p0.length ≤ bs.length) (h1 : o1 + p1.length ≤ bs.length)
    (hD0 : idx < o0 ∨ o0 + p0.length ≤ idx) (hD1 : idx < o1 ∨ o1 + p1.length ≤ idx) :
    (updateBytes2 bs o0 p0 o1 p1)[idx]? = bs[idx]? := by
  dsimp only [updateBytes2]
  rw [updateBytes_getElem?_eq _ _ _ _ (by rw [updateBytes_length _ _ _ h0]; exact h1) hD1,
      updateBytes_getElem?_eq _ _ _ _ h0 hD0]

private theorem desc32_of_4_slices {bs : List (BitVec 8)} {off : Nat} {a b : BitVec 64}
    (hLen : off + 32 ≤ bs.length)
    (h0 : (bs.drop off).take 8 = leBytes64 a)
    (h1 : (bs.drop (off + 8)).take 8 = leBytes64 33#64)
    (h2 : (bs.drop (off + 16)).take 8 = leBytes64 b)
    (h3 : (bs.drop (off + 24)).take 8 = leBytes64 33#64) :
    (bs.drop off).take 32 =
      leBytes64 a ++ leBytes64 33#64 ++ leBytes64 b ++ leBytes64 33#64 := by
  have h01 : (bs.drop off).take 16 = leBytes64 a ++ leBytes64 33#64 :=
    slice_append_eq (n1 := 8) (n2 := 8) h0 h1 (by omega)
  have h23 : (bs.drop (off + 16)).take 16 = leBytes64 b ++ leBytes64 33#64 :=
    slice_append_eq (n1 := 8) (n2 := 8) h2 (by simpa [Nat.add_assoc] using h3) (by omega)
  have hAll := slice_append_eq (n1 := 16) (n2 := 16) h01 h23 (by omega)
  simpa [List.append_assoc] using hAll

private theorem coinsNonce33_of_3_slices {bs coins : List (BitVec 8)} {off : Nat} {nonce : BitVec 8}
    (hLen : off + 33 ≤ bs.length) (hCoins : coins.length = 32)
    (h0 : (bs.drop off).take 16 = leBytes128 (word128OfBytesLE coins 0))
    (h1 : (bs.drop (off + 16)).take 16 = leBytes128 (word128OfBytesLE coins 16))
    (h2 : (bs.drop (off + 32)).take 1 = [nonce]) :
    (bs.drop off).take 33 = coins ++ [nonce] := by
  have h32 : (bs.drop off).take 32 = coins := by
    rw [slice_append_eq (n1 := 16) (n2 := 16) h0 h1 (by omega), leBytes128_word128_append hCoins]
  exact slice_append_eq (n1 := 32) (n2 := 1) h32 h2 (by omega)

private theorem slice128_of_8_chunks {bs src : List (BitVec 8)} {dstOff : Nat}
    (hSrc : src.length = 128)
    (hC : ∀ c : Fin 8, (bs.drop (dstOff + 16 * c.val)).take 16 = leBytes128 (word128OfBytesLE src (16 * c.val))) :
    (bs.drop dstOff).take 128 = src := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 128
  · have hEq := congrArg (fun l => l[j % 16]?)
      ((hC ⟨j / 16, by omega⟩).trans (leBytes128_word128_slice (bs := src) (off := 16 * (j / 16)) (by omega)))
    have hM : j % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [List.getElem?_take, hM, ↓reduceIte, List.getElem?_drop] at hEq
    have h1 : dstOff + 16 * (j / 16) + j % 16 = dstOff + j := by omega
    have h2 : 16 * (j / 16) + j % 16 = j := Nat.div_add_mod j 16
    rw [h1, h2] at hEq
    simp [hj, List.getElem?_drop, hEq]
  · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
        List.getElem?_eq_none (by omega)]

private theorem finRange_map_eq_at {α : Type} {n : Nat} {f g : Fin n → α}
    (h : (List.finRange n).map f = (List.finRange n).map g) (c : Fin n) : f c = g c := by
  have hM := congrArg (fun l => l[c.val]?) h
  have hL : c.val < (List.finRange n).length := by simp
  simp only [List.getElem?_map, List.getElem?_eq_getElem hL, List.getElem_finRange,
    Option.map_some, Option.some.injEq] at hM
  exact hM

private theorem slice64_of_4_chunks {bs src : List (BitVec 8)} {dstOff srcOff : Nat}
    (hSrc : srcOff + 64 ≤ src.length)
    (hC : ∀ c : Fin 4, (bs.drop (dstOff + 16 * c.val)).take 16 =
      leBytes128 (word128OfBytesLE src (srcOff + 16 * c.val))) :
    (bs.drop dstOff).take 64 = (src.drop srcOff).take 64 := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < 64
  · have hEq := congrArg (fun l => l[j % 16]?)
      ((hC ⟨j / 16, by omega⟩).trans
        (leBytes128_word128_slice (bs := src) (off := srcOff + 16 * (j / 16)) (by omega)))
    have hM : j % 16 < 16 := Nat.mod_lt _ (by decide)
    simp only [List.getElem?_take, hM, ↓reduceIte, List.getElem?_drop] at hEq
    have h1 : dstOff + 16 * (j / 16) + j % 16 = dstOff + j := by omega
    have h2 : srcOff + 16 * (j / 16) + j % 16 = srcOff + j := by omega
    rw [h1, h2] at hEq
    simp [hj, List.getElem?_drop, hEq]
  · rw [List.getElem?_eq_none (by simp [List.length_take]; omega),
        List.getElem?_eq_none (by simp [List.length_take]; omega)]

private theorem slice32_of_2_chunks {bs src : List (BitVec 8)} {dstOff : Nat}
    (hLen : dstOff + 32 ≤ bs.length) (hSrc : 32 ≤ src.length)
    (h0 : (bs.drop dstOff).take 16 = leBytes128 (word128OfBytesLE src 0))
    (h1 : (bs.drop (dstOff + 16)).take 16 = leBytes128 (word128OfBytesLE src 16)) :
    (bs.drop dstOff).take 32 = src.take 32 := by
  rw [slice_append_eq (n1 := 16) (n2 := 16)
    (h0.trans (leBytes128_word128_slice (bs := src) (off := 0) (by omega)))
    (h1.trans (leBytes128_word128_slice (bs := src) (off := 16) (by omega))) (by omega)]
  simp only [List.drop_zero]
  have hSp : src.take 32 = (src.take 32).take 16 ++ (src.take 32).drop 16 := (List.take_append_drop 16 _).symm
  rw [List.take_take, List.drop_take] at hSp
  simpa using hSp.symm

/-! #### Section 6b: `stepByteOps` Core Lemmas for `b161`, `b162`, `b192`, `b193`, `b203` -/

private def initCoins2576 (wLo wHi : BitVec 128) (off n : Nat) : Option (List (BitVec 8)) :=
  if off == 2576 && n == 16 then some (leBytes128 wLo)
  else if off == 2592 && n == 16 then some (leBytes128 wHi)
  else none

private def initCoins24720 (wLo wHi : BitVec 128) (off n : Nat) : Option (List (BitVec 8)) :=
  if off == 24720 && n == 16 then some (leBytes128 wLo)
  else if off == 24736 && n == 16 then some (leBytes128 wHi)
  else none

private def b162SymMap (envCtx : Arm64EnvCtx) (s : SymId) : Option SymVal :=
  if 12 ≤ s ∧ s ≤ 20 then some (.val (.int .w64 (envCtx.symAddr s))) else none

private def initB162Post (p0_16 p0_48 p0_64 p0_80 p0_96 p0_112 p1_0 : BitVec 128)
    (off n : Nat) : Option (List (BitVec 8)) :=
  if n == 16 then
    match off with
    | 32000 => some (leBytes128 p0_16)
    | 32032 => some (leBytes128 p0_48)
    | 32048 => some (leBytes128 p0_64)
    | 32064 => some (leBytes128 p0_80)
    | 32080 => some (leBytes128 p0_96)
    | 32096 => some (leBytes128 p0_112)
    | 32336 => some (leBytes128 p1_0)
    | _ => none
  else none

private def initB193Post (prf4 prf5 prf7 : List (BitVec 8)) (off n : Nat) : Option (List (BitVec 8)) :=
  if n == 16 then
    match off with
    | 32784 => some (leBytes128 (word128OfBytesLE prf4 0))
    | 32800 => some (leBytes128 (word128OfBytesLE prf4 16))
    | 32816 => some (leBytes128 (word128OfBytesLE prf4 32))
    | 32832 => some (leBytes128 (word128OfBytesLE prf4 48))
    | 32848 => some (leBytes128 (word128OfBytesLE prf4 64))
    | 32864 => some (leBytes128 (word128OfBytesLE prf4 80))
    | 32880 => some (leBytes128 (word128OfBytesLE prf4 96))
    | 32896 => some (leBytes128 (word128OfBytesLE prf4 112))
    | 31984 => some (leBytes128 (word128OfBytesLE prf5 0))
    | 32000 => some (leBytes128 (word128OfBytesLE prf5 16))
    | 32016 => some (leBytes128 (word128OfBytesLE prf5 32))
    | 32032 => some (leBytes128 (word128OfBytesLE prf5 48))
    | 32048 => some (leBytes128 (word128OfBytesLE prf5 64))
    | 32064 => some (leBytes128 (word128OfBytesLE prf5 80))
    | 32080 => some (leBytes128 (word128OfBytesLE prf5 96))
    | 32096 => some (leBytes128 (word128OfBytesLE prf5 112))
    | 12944 => some (leBytes128 (word128OfBytesLE prf7 64))
    | _ => none
  else none

private def initB203Post (prf8 : List (BitVec 8)) (off n : Nat) : Option (List (BitVec 8)) :=
  if n == 16 then
    match off with
    | 28896 => some (leBytes128 (word128OfBytesLE prf8 0))
    | 28912 => some (leBytes128 (word128OfBytesLE prf8 16))
    | 28928 => some (leBytes128 (word128OfBytesLE prf8 32))
    | 28944 => some (leBytes128 (word128OfBytesLE prf8 48))
    | 28960 => some (leBytes128 (word128OfBytesLE prf8 64))
    | 28976 => some (leBytes128 (word128OfBytesLE prf8 80))
    | 28992 => some (leBytes128 (word128OfBytesLE prf8 96))
    | 29008 => some (leBytes128 (word128OfBytesLE prf8 112))
    | _ => none
  else none

private def b161Seg2WrOk (off len : Nat) : Bool :=
  Nat.ble 24720 off && Nat.ble (off + len) 24753

private def b161Seg3WrOk (off len : Nat) : Bool :=
  (Nat.ble 26816 off && Nat.ble (off + len) 26948) ||
  (Nat.ble 12912 off && Nat.ble (off + len) 13008)

private def b162Seg0WrOk (off len : Nat) : Bool :=
  (Nat.ble 12880 off && Nat.ble (off + len) 12912) ||
  (Nat.ble 28896 off && Nat.ble (off + len) 28928) ||
  (Nat.ble 31456 off && Nat.ble (off + len) 31584) ||
  (Nat.ble 31984 off && Nat.ble (off + len) 32112) ||
  (Nat.ble 32336 off && Nat.ble (off + len) 32464)

private def b162Seg1WrOk (off len : Nat) : Bool :=
  Nat.ble 28896 off && Nat.ble (off + len) 28928

private def b162Seg2WrOk (off len : Nat) : Bool :=
  Nat.ble 28896 off && Nat.ble (off + len) 29024

private def b192Seg1WrOk (off len : Nat) : Bool :=
  (Nat.ble 12880 off && Nat.ble (off + len) 13008) ||
  (Nat.ble 31456 off && Nat.ble (off + len) 31588) ||
  (Nat.ble 32016 off && Nat.ble (off + len) 32112) ||
  (Nat.ble 32784 off && Nat.ble (off + len) 32912)

private def b193Seg0WrOk (off len : Nat) : Bool :=
  (Nat.ble 28896 off && Nat.ble (off + len) 28928) ||
  (Nat.ble 31984 off && Nat.ble (off + len) 32016) ||
  (Nat.ble 32336 off && Nat.ble (off + len) 32464)

private def b193Seg1WrOk (off len : Nat) : Bool :=
  Nat.ble 28896 off && Nat.ble (off + len) 28928

private def b193Seg2WrOk (off len : Nat) : Bool :=
  Nat.ble 28896 off && Nat.ble (off + len) 29152

private def b203Seg0WrOk (off len : Nat) : Bool :=
  (Nat.ble 24752 off && Nat.ble (off + len) 24753) ||
  (Nat.ble 28896 off && Nat.ble (off + len) 29024) ||
  (Nat.ble 31456 off && Nat.ble (off + len) 31488)

private def b203Seg1WrOk (off len : Nat) : Bool :=
  (Nat.ble 13184 off && Nat.ble (off + len) 13392) ||
  (Nat.ble 32784 off && Nat.ble (off + len) 32912)

private theorem b161_step_core (base : BitVec 64) (rv0 rv1 rv2 : Val) (wLo wHi : BitVec 128) :
    let eIn : List SymVal := [.ptr 0 33056, .ptr 0 26816]
    let dLo := Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 wLo))
    let dHi := Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 wHi))
    ∃ e0 e1 e2 ws2 e3 ws3,
      stepByteOps base (fun _ => none) (fun _ _ => none) 32992 ((blkOps 161).take 9) eIn [] = some (e0, []) ∧
      ([7, 3, 5].map (symEnvGet e0)) = [.ptr 0 2608, .ptr 0 12880, .val (.int .w64 10272#64)] ∧
      stepByteOps base (fun _ => none) (fun _ _ => none) 32992 (((blkOps 161).drop 10).take 9) (.val rv0 :: e0) [] =
        some (e1, []) ∧
      ([0, 4, 2].map (symEnvGet e1)) = [.ptr 0 23152, .val (.int .w64 0#64), .val (.int .w64 1568#64)] ∧
      stepByteOps base (fun _ => none) (initCoins2576 wLo wHi) 32992 (((blkOps 161).drop 20).take 31)
        (.val rv1 :: e1) [] = some (e2, ws2) ∧
      ([11, 22, 9].map (symEnvGet e2)) = [.ptr 0 24768, .val (.int .w64 0#64), .val (.int .w64 2048#64)] ∧
      ws2.all (fun w => b161Seg2WrOk w.1 w.2.length) = true ∧
      lookupBytes (fun _ _ => none) ws2 24720 16 = some dLo ∧
      lookupBytes (fun _ _ => none) ws2 24736 16 = some dHi ∧
      stepByteOps base (fun _ => none) (initCoins24720 wLo wHi) 32992 ((blkOps 161).drop 52)
        (.val rv2 :: e2) [] = some (e3, ws3) ∧
      ws3.all (fun w => b161Seg3WrOk w.1 w.2.length) = true ∧
      lookupBytes (fun _ _ => none) ws3 26816 16 = some dLo ∧
      lookupBytes (fun _ _ => none) ws3 26832 16 = some dHi ∧
      lookupBytes (fun _ _ => none) ws3 26848 1 = some [0#8] ∧
      lookupBytes (fun _ _ => none) ws3 26849 16 = some dLo ∧
      lookupBytes (fun _ _ => none) ws3 26865 16 = some dHi ∧
      lookupBytes (fun _ _ => none) ws3 26881 1 = some [1#8] ∧
      lookupBytes (fun _ _ => none) ws3 26882 16 = some dLo ∧
      lookupBytes (fun _ _ => none) ws3 26898 16 = some dHi ∧
      lookupBytes (fun _ _ => none) ws3 26914 1 = some [2#8] ∧
      lookupBytes (fun _ _ => none) ws3 26915 16 = some dLo ∧
      lookupBytes (fun _ _ => none) ws3 26931 16 = some dHi ∧
      lookupBytes (fun _ _ => none) ws3 26947 1 = some [3#8] ∧
      ([47, 43, 36, 23, 20, 108, 49, 16, 6, 70, 117, 38, 41, 29].map (symEnvGet e3)) =
        [.ptr 0 28896, .ptr 0 31984, .val (.int .w64 128#64),
         .ptr 0 26816, .ptr 0 26849, .ptr 0 12880, .val (.int .w64 33#64),
         .ptr 0 26882, .ptr 0 26915, .ptr 0 24768, .ptr 0 33056,
         .val (.v128 0#128), .ptr 0 32336, .val (.int .w64 128#64)] :=
  ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b162_step_core (envCtx : Arm64EnvCtx) (base : BitVec 64) (rv0 rv1 : Val)
    (p0_16 p0_48 p0_64 p0_80 p0_96 p0_112 p1_0 : BitVec 128) :
    let eIn : List SymVal :=
      ([.ptr 0 28896, .ptr 0 31984, .val (.int .w64 128#64),
        .ptr 0 26816, .ptr 0 26849, .ptr 0 12880, .val (.int .w64 33#64),
        .ptr 0 26882, .ptr 0 26915, .ptr 0 24768, .ptr 0 33056,
        .val (.v128 0#128), .ptr 0 32336, .val (.int .w64 128#64)] : List SymVal).reverse
    ∃ e0 ws0 e1 ws1 e2 ws2,
      stepByteOps base (fun _ => none) (fun _ _ => none) 32992 ((blkOps 162).take 60) eIn [] = some (e0, ws0) ∧
      ([43, 42, 41, 31, 30].map (symEnvGet e0)) =
        [.ptr 0 28896, .ptr 0 31984, .val (.int .w64 128#64), .ptr 0 32336, .val (.int .w64 128#64)] ∧
      ws0.all (fun w => b162Seg0WrOk w.1 w.2.length) = true ∧
      lookupBytes (fun _ _ => none) ws0 28896 8 = some (leBytes64 (base + 26816#64)) ∧
      lookupBytes (fun _ _ => none) ws0 28904 8 = some (leBytes64 33#64) ∧
      lookupBytes (fun _ _ => none) ws0 28912 8 = some (leBytes64 (base + 26849#64)) ∧
      lookupBytes (fun _ _ => none) ws0 28920 8 = some (leBytes64 33#64) ∧
      stepByteOps base (fun _ => none) (fun _ _ => none) 32992 (((blkOps 162).drop 61).take 21)
        (.val rv0 :: e0) [] = some (e1, ws1) ∧
      ([12, 10, 6, 8, 4].map (symEnvGet e1)) =
        [.ptr 0 28896, .ptr 0 31456, .val (.int .w64 128#64), .ptr 0 12880, .val (.int .w64 128#64)] ∧
      ws1.all (fun w => b162Seg1WrOk w.1 w.2.length) = true ∧
      lookupBytes (fun _ _ => none) ws1 28896 8 = some (leBytes64 (base + 26882#64)) ∧
      lookupBytes (fun _ _ => none) ws1 28904 8 = some (leBytes64 33#64) ∧
      lookupBytes (fun _ _ => none) ws1 28912 8 = some (leBytes64 (base + 26915#64)) ∧
      lookupBytes (fun _ _ => none) ws1 28920 8 = some (leBytes64 33#64) ∧
      stepByteOps base (b162SymMap envCtx) (initB162Post p0_16 p0_48 p0_64 p0_80 p0_96 p0_112 p1_0)
        32992 ((blkOps 162).drop 83) (.val rv1 :: e1) [] = some (e2, ws2) ∧
      ws2.all (fun w => b162Seg2WrOk w.1 w.2.length) = true ∧
      lookupBytes (fun _ _ => none) ws2 28912 16 = some (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 p0_16))) ∧
      lookupBytes (fun _ _ => none) ws2 28960 16 = some (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 p0_64))) ∧
      lookupBytes (fun _ _ => none) ws2 28992 16 = some (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 p0_96))) ∧
      lookupBytes (fun _ _ => none) ws2 29008 16 = some (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 p0_112))) ∧
      ([37, 102, 14, 8, 98, 97, 0, 3, 5, 40, 34, 31, 28, 22, 19].map (symEnvGet e2)) =
        [.val (.int .w64 ((envCtx.symAddr 13 + 0#64) &&& 0xfffffffffffff000#64)),
         .ptr 0 12880,
         .val (.int .w64 ((envCtx.symAddr 19 + 0#64) &&& 0xfffffffffffff000#64)),
         .val (.int .w64 ((envCtx.symAddr 20 + 0#64) &&& 0xfffffffffffff000#64)),
         .ptr 0 24768, .ptr 0 33056,
         .val (Val.decodeLE .w128 (leBytes128 p0_48)),
         .val (Val.decodeLE .w128 (leBytes128 p0_80)),
         .val (Val.decodeLE .w128 (leBytes128 p1_0)),
         .val (.int .w64 ((envCtx.symAddr 12 + 0#64) &&& 0xfffffffffffff000#64)),
         .val (.int .w64 ((envCtx.symAddr 14 + 0#64) &&& 0xfffffffffffff000#64)),
         .val (.int .w64 ((envCtx.symAddr 15 + 0#64) &&& 0xfffffffffffff000#64)),
         .val (.int .w64 ((envCtx.symAddr 16 + 0#64) &&& 0xfffffffffffff000#64)),
         .val (.int .w64 ((envCtx.symAddr 17 + 0#64) &&& 0xfffffffffffff000#64)),
         .val (.int .w64 ((envCtx.symAddr 18 + 0#64) &&& 0xfffffffffffff000#64))] :=
  ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b192_step_core (base zetaBase : BitVec 64) (rv0 : Val) (wLo wHi : BitVec 128) :
    let eIn : List SymVal := [.ptr 0 33056, .val (.int .w64 zetaBase)]
    let dLo := Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 wLo))
    let dHi := Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 wHi))
    ∃ e0 e1 ws1,
      stepByteOps base (fun _ => none) (fun _ _ => none) 32992 ((blkOps 192).take 12) eIn [] = some (e0, []) ∧
      ([3, 7, 5].map (symEnvGet e0)) = [.ptr 0 26816, .val (.int .w64 0#64), .val (.int .w64 2048#64)] ∧
      stepByteOps base (fun _ => none) (initCoins24720 wLo wHi) 32992 ((blkOps 192).drop 13)
        (.val rv0 :: e0) [] = some (e1, ws1) ∧
      ws1.all (fun w => b192Seg1WrOk w.1 w.2.length) = true ∧
      lookupBytes (fun _ _ => none) ws1 31456 16 = some dLo ∧
      lookupBytes (fun _ _ => none) ws1 31472 16 = some dHi ∧
      lookupBytes (fun _ _ => none) ws1 31488 1 = some [4#8] ∧
      lookupBytes (fun _ _ => none) ws1 31489 16 = some dLo ∧
      lookupBytes (fun _ _ => none) ws1 31505 16 = some dHi ∧
      lookupBytes (fun _ _ => none) ws1 31521 1 = some [5#8] ∧
      lookupBytes (fun _ _ => none) ws1 31522 16 = some dLo ∧
      lookupBytes (fun _ _ => none) ws1 31538 16 = some dHi ∧
      lookupBytes (fun _ _ => none) ws1 31554 1 = some [6#8] ∧
      lookupBytes (fun _ _ => none) ws1 31555 16 = some dLo ∧
      lookupBytes (fun _ _ => none) ws1 31571 16 = some dHi ∧
      lookupBytes (fun _ _ => none) ws1 31587 1 = some [7#8] ∧
      ([61, 57, 51, 35, 23, 89, 102, 63, 29, 27, 101, 46, 55, 49].map (symEnvGet e1)) =
        [.ptr 0 28896, .ptr 0 32784, .val (.int .w64 128#64),
         .ptr 0 31456, .ptr 0 31489, .ptr 0 26816, .val (.int .w64 zetaBase),
         .val (.int .w64 33#64), .ptr 0 31522, .ptr 0 31555, .ptr 0 33056,
         .val (.v128 0#128), .ptr 0 31984, .val (.int .w64 128#64)] :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b193_step_core (base zetaBase : BitVec 64) (rv0 rv1 : Val)
    (prf4 prf5 prf7 : List (BitVec 8)) :
    let eIn : List SymVal :=
      ([.ptr 0 28896, .ptr 0 32784, .val (.int .w64 128#64),
        .ptr 0 31456, .ptr 0 31489, .ptr 0 26816, .val (.int .w64 zetaBase),
        .val (.int .w64 33#64), .ptr 0 31522, .ptr 0 31555, .ptr 0 33056,
        .val (.v128 0#128), .ptr 0 31984, .val (.int .w64 128#64)] : List SymVal).reverse
    let enc := fun (src : List (BitVec 8)) (o : Nat) =>
      Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 (word128OfBytesLE src o)))
    ∃ e0 ws0 e1 ws1 e2 ws2,
      stepByteOps base (fun _ => none) (fun _ _ => none) 32992 ((blkOps 193).take 28) eIn [] = some (e0, ws0) ∧
      ([27, 26, 25, 15, 14].map (symEnvGet e0)) =
        [.ptr 0 28896, .ptr 0 32784, .val (.int .w64 128#64), .ptr 0 31984, .val (.int .w64 128#64)] ∧
      ws0.all (fun w => b193Seg0WrOk w.1 w.2.length) = true ∧
      lookupBytes (fun _ _ => none) ws0 28896 8 = some (leBytes64 (base + 31456#64)) ∧
      lookupBytes (fun _ _ => none) ws0 28904 8 = some (leBytes64 33#64) ∧
      lookupBytes (fun _ _ => none) ws0 28912 8 = some (leBytes64 (base + 31489#64)) ∧
      lookupBytes (fun _ _ => none) ws0 28920 8 = some (leBytes64 33#64) ∧
      stepByteOps base (fun _ => none) (fun _ _ => none) 32992 (((blkOps 193).drop 29).take 24)
        (.val rv0 :: e0) [] = some (e1, ws1) ∧
      ([14, 12, 7, 9, 5].map (symEnvGet e1)) =
        [.ptr 0 28896, .ptr 0 32336, .val (.int .w64 128#64), .ptr 0 12880, .val (.int .w64 128#64)] ∧
      ws1.all (fun w => b193Seg1WrOk w.1 w.2.length) = true ∧
      lookupBytes (fun _ _ => none) ws1 28896 8 = some (leBytes64 (base + 31522#64)) ∧
      lookupBytes (fun _ _ => none) ws1 28904 8 = some (leBytes64 33#64) ∧
      lookupBytes (fun _ _ => none) ws1 28912 8 = some (leBytes64 (base + 31555#64)) ∧
      lookupBytes (fun _ _ => none) ws1 28920 8 = some (leBytes64 33#64) ∧
      stepByteOps base (fun _ => none) (initB193Post prf4 prf5 prf7) 32992 ((blkOps 193).drop 54)
        (.val rv1 :: e1) [] = some (e2, ws2) ∧
      ws2.all (fun w => b193Seg2WrOk w.1 w.2.length) = true ∧
      ((List.finRange 8).map fun c => lookupBytes (fun _ _ => none) ws2 (28896 + 16 * c.val) 16) =
        ((List.finRange 8).map fun c => some (enc prf4 (16 * c.val))) ∧
      lookupBytes (fun _ _ => none) ws2 29024 16 = some (enc prf5 0) ∧
      lookupBytes (fun _ _ => none) ws2 29040 16 = some (enc prf5 16) ∧
      ((List.finRange 4).map fun c => lookupBytes (fun _ _ => none) ws2 (29088 + 16 * c.val) 16) =
        ((List.finRange 4).map fun c => some (enc prf5 (64 + 16 * c.val))) ∧
      ([42, 37, 98, 97, 55, 93, 1, 4, 45].map (symEnvGet e2)) =
        [.val (.int .w64 0#64), .ptr 0 28896, .ptr 0 26816, .val (.int .w64 zetaBase),
         .ptr 0 12880, .ptr 0 33056,
         .val (Val.decodeLE .w128 (leBytes128 (word128OfBytesLE prf5 48))),
         .val (Val.decodeLE .w128 (leBytes128 (word128OfBytesLE prf5 32))),
         .val (Val.decodeLE .w128 (leBytes128 (word128OfBytesLE prf7 64)))] :=
  ⟨_, _, _, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem b203_step_core (base zetaBase : BitVec 64) (rv0 : Val) (prf8 : List (BitVec 8)) :
    let eIn : List SymVal := [.ptr 0 33056, .val (.int .w64 zetaBase)]
    let enc := fun (o : Nat) =>
      Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 (word128OfBytesLE prf8 o)))
    ∃ e0 ws0 e1 ws1,
      stepByteOps base (fun _ => none) (fun _ _ => none) 32992 ((blkOps 203).take 55) eIn [] = some (e0, ws0) ∧
      ([23, 21, 17, 19, 15].map (symEnvGet e0)) =
        [.ptr 0 31456, .ptr 0 28896, .val (.int .w64 128#64), .ptr 0 12880, .val (.int .w64 128#64)] ∧
      ws0.all (fun w => b203Seg0WrOk w.1 w.2.length) = true ∧
      lookupBytes (fun _ _ => none) ws0 24752 1 = some [8#8] ∧
      lookupBytes (fun _ _ => none) ws0 31456 8 = some (leBytes64 (base + 24720#64)) ∧
      lookupBytes (fun _ _ => none) ws0 31464 8 = some (leBytes64 33#64) ∧
      lookupBytes (fun _ _ => none) ws0 31472 8 = some (leBytes64 (base + 24720#64)) ∧
      lookupBytes (fun _ _ => none) ws0 31480 8 = some (leBytes64 33#64) ∧
      stepByteOps base (fun _ => none) (initB203Post prf8) 32992 ((blkOps 203).drop 56)
        (.val rv0 :: e0) [] = some (e1, ws1) ∧
      ws1.all (fun w => b203Seg1WrOk w.1 w.2.length) = true ∧
      ((List.finRange 8).map fun c => lookupBytes (fun _ _ => none) ws1 (32784 + 16 * c.val) 16) =
        ((List.finRange 8).map fun c => some (enc (16 * c.val))) ∧
      ([34, 32, 55, 88, 87, 14].map (symEnvGet e1)) =
        [.val (.int .w64 0#64), .ptr 0 32784, .ptr 0 12880,
         .val (.int .w64 zetaBase), .ptr 0 33056, .val (.v128 0#128)] :=
  ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! #### Section 6c: Block WP Theorems (`b161_wp`, `b162_wp`, `b192_wp`, `b193_wp`, `b203_wp`) -/

private theorem updateBytes2_take_disjoint {bs p0 p1 : List (BitVec 8)} {o0 o1 n : Nat}
    (h0 : o0 + p0.length ≤ bs.length) (h1 : o1 + p1.length ≤ bs.length)
    (hD0 : n ≤ o0) (hD1 : n ≤ o1) :
    (updateBytes2 bs o0 p0 o1 p1).take n = bs.take n := by
  simpa using updateBytes2_slice_disjoint (a := 0) (n := n) h0 h1 (Or.inl (by omega)) (Or.inl (by omega))

private theorem updateBytes2_drop_disjoint {bs p0 p1 : List (BitVec 8)} {o0 o1 a : Nat}
    (h0 : o0 + p0.length ≤ bs.length) (h1 : o1 + p1.length ≤ bs.length)
    (hD0 : o0 + p0.length ≤ a) (hD1 : o1 + p1.length ≤ a) :
    (updateBytes2 bs o0 p0 o1 p1).drop a = bs.drop a := by
  have hLen := updateBytes2_length h0 h1
  have hSl := updateBytes2_slice_disjoint (a := a) (n := bs.length - a) h0 h1 (Or.inr hD0) (Or.inr hD1)
  have h1' : ((updateBytes2 bs o0 p0 o1 p1).drop a).length ≤ bs.length - a := by simp [hLen]
  have h2' : (bs.drop a).length ≤ bs.length - a := by simp
  rwa [List.take_of_length_le h1', List.take_of_length_le h2'] at hSl

private theorem b161_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack coins atSlice : List (BitVec 8)}
    (hMemcpy : KyberEncMemcpy10272Ok envCtx)
    (hMemset1568 : KyberEncMemset1568Ok envCtx)
    (hMemset2048 : KyberEncMemset2048Ok envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hStackLen : stack.length = 32992)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 2576).take 32 = coins)
    (_hAtLen : atSlice.length = 10272)
    (hAt : (stack.drop 12880).take 10272 = atSlice)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      (stack'.drop 2608).take 10272 = atSlice →
      (stack'.drop 23152).take 1568 = List.replicate 1568 0#8 →
      (stack'.drop 24720).take 32 = coins →
      (stack'.drop 26816).take 33 = coins ++ [0#8] →
      (stack'.drop 26849).take 33 = coins ++ [1#8] →
      (stack'.drop 26882).take 33 = coins ++ [2#8] →
      (stack'.drop 26915).take 33 = coins ++ [3#8] →
      (∀ idx < 32992,
        ¬(2608 ≤ idx ∧ idx < 12880) →
        ¬(12912 ≤ idx ∧ idx < 13008) →
        ¬(23152 ≤ idx ∧ idx < 24753) →
        ¬(24768 ≤ idx ∧ idx < 26948) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 162
          [.int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 31984#64), .int .w64 128#64,
           .int .w64 (ab 0 + 26816#64), .int .w64 (ab 0 + 26849#64), .int .w64 (ab 0 + 12880#64),
           .int .w64 33#64, .int .w64 (ab 0 + 26882#64), .int .w64 (ab 0 + 26915#64),
           .int .w64 (ab 0 + 24768#64), .int .w64 (ab 0 + 33056#64), .v128 0#128,
           .int .w64 (ab 0 + 32336#64), .int .w64 128#64] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 161 [.int .w64 (ab 0 + 26816#64), .int .w64 (ab 0 + 33056#64)] [] := by
  have hBlk : mlkemV5KyberEnc_l1.blocks[161]? = some (mlkemV5KyberEnc_l1.blocks[161]!) := rfl
  have hOps : (mlkemV5KyberEnc_l1.blocks[161]!).ops.map PromotedOp.orig =
      ((blkOps 161).take 9).map .orig ++
        (.orig (.call 4 1 [7, 3, 5]) ::
          ((((blkOps 161).drop 10).take 9).map .orig ++
            (.orig (.call 2 1 [0, 4, 2]) ::
              ((((blkOps 161).drop 20).take 31).map .orig ++
                (.orig (.call 2 1 [11, 22, 9]) ::
                  (((blkOps 161).drop 52).map .orig ++ [])))))) := by
    have hSplit : blkOps 161 =
        (blkOps 161).take 9 ++
          (.call 4 1 [7, 3, 5] ::
            (((blkOps 161).drop 10).take 9 ++
              (.call 2 1 [0, 4, 2] ::
                (((blkOps 161).drop 20).take 31 ++
                  (.call 2 1 [11, 22, 9] :: ((blkOps 161).drop 52 ++ [])))))) := rfl
    simpa [blkOps, List.map_append] using congrArg (List.map PromotedOp.orig) hSplit
  have hTerm : (mlkemV5KyberEnc_l1.blocks[161]!).term =
      .br 162 [47, 43, 36, 23, 20, 108, 49, 16, 6, 70, 117, 38, 41, 29] := rfl
  refine arm64WpPromotedBlock_kept_step hBlk hOps ?_
  let wLo := word128OfBytesLE coins 0
  let wHi := word128OfBytesLE coins 16
  have hSymN : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
  have hInitN : ∀ (bs : List (BitVec 8)) off n val,
      (fun _ _ : Nat => (none : Option (List (BitVec 8)))) off n = some val →
      (bs.drop off).take n = val := by intro _ _ _ _ h; cases h
  have hInEq : ([.int .w64 (ab 0 + 26816#64), .int .w64 (ab 0 + 33056#64)] : List Val).reverse =
      ([.ptr 0 33056, .ptr 0 26816] : List SymVal).map (SymVal.eval (fun _ => ab 0)) := by
    simp [symVal_eval_ptr]
  rw [hInEq]
  -- Segment 0 -> call memcpy 10272
  rcases b161_step_core (ab 0) (.int .w64 0#64) (.int .w64 0#64) (.int .w64 0#64) wLo wHi with ⟨e0, _, _, _, _, _, hS0, hC0, _⟩
  refine stepByteOps_sound hSymN (by omega) (hInitN stack) (writesInBounds_nil _) (by rw [hStackLen]; exact hS0) ?_
  intro _
  dsimp only [applyWritesRev, evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hC0]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  refine call_memcpy10272_in_buf hMemcpy (by rw [hStackLen]; exact hAb) (by decide) (by rw [hStackLen]; decide) ?_
  intro rv0
  let s1 := updateBytes stack 2608 ((stack.drop 12880).take 10272)
  have hS1Len : s1.length = 32992 := by
    dsimp only [s1]; rw [updateBytes_length _ _ _ (by simp [hStackLen]), hStackLen]
  have hS1At : (s1.drop 2608).take 10272 = atSlice := by
    have hL : ((stack.drop 12880).take 10272).length = 10272 := by simp [hStackLen]
    have hEq := updateBytes_slice_eq stack ((stack.drop 12880).take 10272) 2608 (by omega)
    rw [hL] at hEq; exact hEq.trans hAt
  -- Segment 1 -> call memset 1568
  rcases b161_step_core (ab 0) rv0 (.int .w64 0#64) (.int .w64 0#64) wLo wHi with ⟨e0', e1, _, _, _, _, hS0', _, hS1, hC1, _⟩
  have he0Eq : e0' = e0 := by have := hS0'.symm.trans hS0; cases this; rfl
  subst e0'
  have hEnv1 : ([rv0].reverse ++ e0.map (SymVal.eval (fun _ => ab 0))) =
      ((.val rv0 :: e0).map (SymVal.eval (fun _ => ab 0))) := rfl
  rw [hEnv1]
  refine stepByteOps_sound hSymN (by omega) (hInitN s1) (writesInBounds_nil _) (by rw [hS1Len]; exact hS1) ?_
  intro _
  dsimp only [applyWritesRev, evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hC1]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  refine call_memset1568_in_buf hMemset1568 (by rw [hS1Len]; exact hAb) (by rw [hS1Len]; decide) ?_
  intro rv1
  let s2 := updateBytes s1 23152 (List.replicate 1568 0#8)
  have hS2Len : s2.length = 32992 := by
    dsimp only [s2]; rw [updateBytes_length _ _ _ (by simp only [List.length_replicate, hS1Len]; decide), hS1Len]
  -- Segment 2 -> call memset 2048
  rcases b161_step_core (ab 0) rv0 rv1 (.int .w64 0#64) wLo wHi with
    ⟨e0'', e1', e2, ws2, _, _, hS0'', _, hS1', _, hS2, hC2, hWr2, hLk24720, hLk24736, _⟩
  have he0Eq2 : e0'' = e0 := by have := hS0''.symm.trans hS0; cases this; rfl
  subst e0''
  have he1Eq : e1' = e1 := by have := hS1'.symm.trans hS1; cases this; rfl
  subst e1'
  have hInit2 : ∀ off n val, initCoins2576 wLo wHi off n = some val → (s2.drop off).take n = val := by
    intro off n val hI
    unfold initCoins2576 at hI
    have hCoinsS2 : (s2.drop 2576).take 32 = coins := by
      have h1 : (s2.drop 2576).take 32 = (s1.drop 2576).take 32 :=
        updateBytes_slice_disjoint _ _ _ _ _ (by simp only [List.length_replicate, hS1Len]; decide) (Or.inl (by decide))
      have h2 : (s1.drop 2576).take 32 = (stack.drop 2576).take 32 :=
        updateBytes_slice_disjoint _ _ _ _ _ (by simp [hStackLen]) (Or.inl (by decide))
      rw [h1, h2, hCoins]
    by_cases h1 : (off == 2576 && n == 16) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hI
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩; subst hI
      have hT := congrArg (List.take 16) hCoinsS2
      rw [List.take_take, show min 16 32 = 16 by decide] at hT
      rw [hT]; simpa [wLo] using (leBytes128_word128_slice (bs := coins) (off := 0) (by omega)).symm
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hI
      by_cases h2 : (off == 2592 && n == 16) = true
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hI
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        rcases h2 with ⟨rfl, rfl⟩; subst hI
        have hD := congrArg (fun l => (l.drop 16).take 16) hCoinsS2
        rw [List.drop_take, List.drop_drop, List.take_take] at hD
        rw [show (2576 + 16) = 2592 by decide, show min 16 (32 - 16) = 16 by decide] at hD
        rw [hD]; simpa [wHi] using (leBytes128_word128_slice (bs := coins) (off := 16) (by omega)).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hI; cases hI
  have hEnv2 : ([rv1].reverse ++ e1.map (SymVal.eval (fun _ => ab 0))) =
      ((.val rv1 :: e1).map (SymVal.eval (fun _ => ab 0))) := rfl
  rw [hEnv2]
  refine stepByteOps_sound hSymN (by omega) hInit2 (writesInBounds_nil _) (by rw [hS2Len]; exact hS2) ?_
  intro hWB2
  let s3 := applyWritesRev s2 ws2
  have hS3Len : s3.length = 32992 := by
    dsimp only [s3]; rw [applyWritesRev_length hWB2, hS2Len]
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hC2]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  refine call_memset2048_in_buf hMemset2048 (by rw [hS3Len]; exact hAb) (by rw [hS3Len]; decide) ?_
  intro rv2
  let s4 := updateBytes s3 24768 (List.replicate 2048 0#8)
  have hS4Len : s4.length = 32992 := by
    dsimp only [s4]; rw [updateBytes_length _ _ _ (by simp only [List.length_replicate, hS3Len]; decide), hS3Len]
  -- Segment 3 -> br 162
  rcases b161_step_core (ab 0) rv0 rv1 rv2 wLo wHi with
    ⟨e0f, e1f, e2f, ws2f, e3, ws3, hS0f, _, hS1f, _, hS2f, _, _, _, _, hS3, hWr3,
     h0a, h0b, h0c, h1a, h1b, h1c, h2a, h2b, h2c, h3a, h3b, h3c, hTermArgs⟩
  have : e0f = e0 := by have := hS0f.symm.trans hS0; cases this; rfl
  subst e0f
  have : e1f = e1 := by have := hS1f.symm.trans hS1; cases this; rfl
  subst e1f
  have : e2f = e2 := by have := hS2f.symm.trans hS2; cases this; rfl
  subst e2f
  have hS3_24720 : (s3.drop 24720).take 16 = leBytes128 wLo := by
    have := applyWritesRev_slice_eq_of_lookup hWB2 hLk24720
    rwa [encodeLE_decodeLE_leBytes128] at this
  have hS3_24736 : (s3.drop 24736).take 16 = leBytes128 wHi := by
    have := applyWritesRev_slice_eq_of_lookup hWB2 hLk24736
    rwa [encodeLE_decodeLE_leBytes128] at this
  have hInit3 : ∀ off n val, initCoins24720 wLo wHi off n = some val → (s4.drop off).take n = val := by
    intro off n val hI
    unfold initCoins24720 at hI
    by_cases h1 : (off == 24720 && n == 16) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hI
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩; subst hI
      rw [updateBytes_slice_disjoint _ _ _ _ _ (by simp only [List.length_replicate, hS3Len]; decide) (Or.inl (by decide)), hS3_24720]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hI
      by_cases h2 : (off == 24736 && n == 16) = true
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hI
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        rcases h2 with ⟨rfl, rfl⟩; subst hI
        rw [updateBytes_slice_disjoint _ _ _ _ _ (by simp only [List.length_replicate, hS3Len]; decide) (Or.inl (by decide)), hS3_24736]
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hI; cases hI
  have hEnv3 : ([rv2].reverse ++ e2.map (SymVal.eval (fun _ => ab 0))) =
      ((.val rv2 :: e2).map (SymVal.eval (fun _ => ab 0))) := rfl
  rw [hEnv3]
  refine stepByteOps_sound hSymN (by omega) hInit3 (writesInBounds_nil _) (by rw [hS4Len]; exact hS3) ?_
  intro hWB3
  let s5 := applyWritesRev s4 ws3
  have hS5Len : s5.length = 32992 := by
    dsimp only [s5]; rw [applyWritesRev_length hWB3, hS4Len]
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, arm64WpFuncM_ret]
  rw [MlKemV5BufSim.envGetList_map_symVal, hTermArgs]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  have hS5Pres : ∀ idx < 32992,
      ¬(2608 ≤ idx ∧ idx < 12880) →
      ¬(12912 ≤ idx ∧ idx < 13008) →
      ¬(23152 ≤ idx ∧ idx < 24753) →
      ¬(24768 ≤ idx ∧ idx < 26948) →
      s5[idx]? = stack[idx]? := by
    intro idx hIdx hN1 hN2 hN3 hN4
    have hP5 : s5[idx]? = s4[idx]? := applyWritesRev_getElem?_of_all hWB3 hWr3 fun off len hOk => by
      simp only [b161Seg3WrOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
    have hP4 : s4[idx]? = s3[idx]? :=
      updateBytes_getElem?_eq _ _ _ _ (by simp only [List.length_replicate, hS3Len]; decide) (by simp only [List.length_replicate]; omega)
    have hP3 : s3[idx]? = s2[idx]? := applyWritesRev_getElem?_of_all hWB2 hWr2 fun off len hOk => by
      simp only [b161Seg2WrOk, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
    have hP2 : s2[idx]? = s1[idx]? :=
      updateBytes_getElem?_eq _ _ _ _ (by simp only [List.length_replicate, hS1Len]; decide) (by simp only [List.length_replicate]; omega)
    have hP1 : s1[idx]? = stack[idx]? :=
      updateBytes_getElem?_eq _ _ _ _ (by simp [hStackLen]) (by simp [hStackLen]; omega)
    rw [hP5, hP4, hP3, hP2, hP1]
  have hS5At : (s5.drop 2608).take 10272 = atSlice := by
    rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb => ?_, hS1At]
    have hP5 : s5[j]? = s4[j]? := applyWritesRev_getElem?_of_all hWB3 hWr3 fun off len hOk => by
      simp only [b161Seg3WrOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
    have hP4 : s4[j]? = s3[j]? := updateBytes_getElem?_eq _ _ _ _ (by simp only [List.length_replicate, hS3Len]; decide) (by simp only [List.length_replicate]; omega)
    have hP3 : s3[j]? = s2[j]? := applyWritesRev_getElem?_of_all hWB2 hWr2 fun off len hOk => by
      simp only [b161Seg2WrOk, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
    have hP2 : s2[j]? = s1[j]? := updateBytes_getElem?_eq _ _ _ _ (by simp only [List.length_replicate, hS1Len]; decide) (by simp only [List.length_replicate]; omega)
    rw [hP5, hP4, hP3, hP2]
  have hS5Ct : (s5.drop 23152).take 1568 = List.replicate 1568 0#8 := by
    rw [list_slice_eq_of_getElem? (ys := s2) fun j ha hb => ?_]
    · have hEq := updateBytes_slice_eq s1 (List.replicate 1568 0#8) 23152 (by simp only [List.length_replicate, hS1Len]; decide)
      rw [List.length_replicate] at hEq; exact hEq
    · have hP5 : s5[j]? = s4[j]? := applyWritesRev_getElem?_of_all hWB3 hWr3 fun off len hOk => by
        simp only [b161Seg3WrOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
      have hP4 : s4[j]? = s3[j]? := updateBytes_getElem?_eq _ _ _ _ (by simp only [List.length_replicate, hS3Len]; decide) (by simp only [List.length_replicate]; omega)
      have hP3 : s3[j]? = s2[j]? := applyWritesRev_getElem?_of_all hWB2 hWr2 fun off len hOk => by
        simp only [b161Seg2WrOk, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
      rw [hP5, hP4, hP3]
  have hS5Coins : (s5.drop 24720).take 32 = coins := by
    rw [list_slice_eq_of_getElem? (ys := s3) fun j ha hb => ?_]
    · rw [slice_append_eq (n1 := 16) (n2 := 16) hS3_24720 hS3_24736 (by omega), leBytes128_word128_append hCoinsLen]
    · have hP5 : s5[j]? = s4[j]? := applyWritesRev_getElem?_of_all hWB3 hWr3 fun off len hOk => by
        simp only [b161Seg3WrOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
      have hP4 : s4[j]? = s3[j]? := updateBytes_getElem?_eq _ _ _ _ (by simp only [List.length_replicate, hS3Len]; decide) (by simp only [List.length_replicate]; omega)
      rw [hP5, hP4]
  have mkC : ∀ off (nonce : BitVec 8), off + 33 ≤ 32992 →
      lookupBytes (fun _ _ => none) ws3 off 16 = some (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 wLo))) →
      lookupBytes (fun _ _ => none) ws3 (off + 16) 16 = some (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 wHi))) →
      lookupBytes (fun _ _ => none) ws3 (off + 32) 1 = some [nonce] →
      (s5.drop off).take 33 = coins ++ [nonce] := by
    intro off nonce hOff ha hb hc
    exact coinsNonce33_of_3_slices (by omega) hCoinsLen
      (by have := applyWritesRev_slice_eq_of_lookup hWB3 ha; rwa [encodeLE_decodeLE_leBytes128] at this)
      (by have := applyWritesRev_slice_eq_of_lookup hWB3 hb; rwa [encodeLE_decodeLE_leBytes128] at this)
      (applyWritesRev_slice_eq_of_lookup hWB3 hc)
  exact hCont s5 hS5Len hS5At hS5Ct hS5Coins
    (mkC 26816 0#8 (by decide) h0a h0b h0c) (mkC 26849 1#8 (by decide) h1a h1b h1c)
    (mkC 26882 2#8 (by decide) h2a h2b h2c) (mkC 26915 3#8 (by decide) h3a h3b h3c) hS5Pres

set_option maxHeartbeats 400000 in
private theorem b162_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack coins : List (BitVec 8)}
    (hKeccak : KyberEncKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hStackLen : stack.length = 32992)
    (hCoinsLen : coins.length = 32)
    (hC0 : (stack.drop 26816).take 33 = coins ++ [0#8])
    (hC1 : (stack.drop 26849).take 33 = coins ++ [1#8])
    (hC2 : (stack.drop 26882).take 33 = coins ++ [2#8])
    (hC3 : (stack.drop 26915).take 33 = coins ++ [3#8])
    (hCont : ∀ stack' : List (BitVec 8),
      let prf0 := shake256List 128 (coins ++ [0#8])
      let prf1 := shake256List 128 (coins ++ [1#8])
      let prf2 := shake256List 128 (coins ++ [2#8])
      let prf3 := shake256List 128 (coins ++ [3#8])
      stack'.length = 32992 →
      (stack'.drop 31984).take 128 = prf0 →
      (stack'.drop 32336).take 128 = prf1 →
      (stack'.drop 31456).take 128 = prf2 →
      (stack'.drop 12880).take 128 = prf3 →
      (stack'.drop 28912).take 16 = (prf0.drop 16).take 16 →
      (stack'.drop 28960).take 16 = (prf0.drop 64).take 16 →
      (stack'.drop 28992).take 16 = (prf0.drop 96).take 16 →
      (stack'.drop 29008).take 16 = (prf0.drop 112).take 16 →
      (∀ idx < 32992,
        ¬(12880 ≤ idx ∧ idx < 13008) →
        ¬(28896 ≤ idx ∧ idx < 29024) →
        ¬(31456 ≤ idx ∧ idx < 31584) →
        ¬(31984 ≤ idx ∧ idx < 32112) →
        ¬(32336 ≤ idx ∧ idx < 32464) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 163
          [.int .w64 (envCtx.symAddr 13 &&& 0xfffffffffffff000#64),
           .int .w64 (ab 0 + 12880#64),
           .int .w64 (envCtx.symAddr 19 &&& 0xfffffffffffff000#64),
           .int .w64 (envCtx.symAddr 20 &&& 0xfffffffffffff000#64),
           .int .w64 (ab 0 + 24768#64),
           .int .w64 (ab 0 + 33056#64),
           .v128 (word128OfBytesLE prf0 48),
           .v128 (word128OfBytesLE prf0 80),
           .v128 (word128OfBytesLE prf1 0),
           .int .w64 (envCtx.symAddr 12 &&& 0xfffffffffffff000#64),
           .int .w64 (envCtx.symAddr 14 &&& 0xfffffffffffff000#64),
           .int .w64 (envCtx.symAddr 15 &&& 0xfffffffffffff000#64),
           .int .w64 (envCtx.symAddr 16 &&& 0xfffffffffffff000#64),
           .int .w64 (envCtx.symAddr 17 &&& 0xfffffffffffff000#64),
           .int .w64 (envCtx.symAddr 18 &&& 0xfffffffffffff000#64)] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 162
        [.int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 31984#64), .int .w64 128#64,
         .int .w64 (ab 0 + 26816#64), .int .w64 (ab 0 + 26849#64), .int .w64 (ab 0 + 12880#64),
         .int .w64 33#64, .int .w64 (ab 0 + 26882#64), .int .w64 (ab 0 + 26915#64),
         .int .w64 (ab 0 + 24768#64), .int .w64 (ab 0 + 33056#64), .v128 0#128,
         .int .w64 (ab 0 + 32336#64), .int .w64 128#64] [] := by
  have hBlk : mlkemV5KyberEnc_l1.blocks[162]? = some (mlkemV5KyberEnc_l1.blocks[162]!) := rfl
  have hOps : (mlkemV5KyberEnc_l1.blocks[162]!).ops.map PromotedOp.orig =
      ((blkOps 162).take 60).map .orig ++
        (.orig (.call 11 2 [43, 42, 41, 31, 30]) ::
          ((((blkOps 162).drop 61).take 21).map .orig ++
            (.orig (.call 11 2 [12, 10, 6, 8, 4]) ::
              (((blkOps 162).drop 83).map .orig ++ [])))) := by
    have hSplit : blkOps 162 =
        (blkOps 162).take 60 ++
          (.call 11 2 [43, 42, 41, 31, 30] ::
            (((blkOps 162).drop 61).take 21 ++
              (.call 11 2 [12, 10, 6, 8, 4] :: ((blkOps 162).drop 83 ++ [])))) := rfl
    simpa [blkOps, List.map_append] using congrArg (List.map PromotedOp.orig) hSplit
  have hTerm : (mlkemV5KyberEnc_l1.blocks[162]!).term =
      .br 163 [37, 102, 14, 8, 98, 97, 0, 3, 5, 40, 34, 31, 28, 22, 19] := rfl
  refine arm64WpPromotedBlock_kept_step hBlk hOps ?_
  let prf0 := shake256List 128 (coins ++ [0#8])
  let prf1 := shake256List 128 (coins ++ [1#8])
  let prf2 := shake256List 128 (coins ++ [2#8])
  let prf3 := shake256List 128 (coins ++ [3#8])
  have hP0Len : prf0.length = 128 := by simp [prf0]
  have hP1Len : prf1.length = 128 := by simp [prf1]
  have hP2Len : prf2.length = 128 := by simp [prf2]
  have hP3Len : prf3.length = 128 := by simp [prf3]
  have hSymN : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
  have hInitN : ∀ (bs : List (BitVec 8)) off n val,
      (fun _ _ : Nat => (none : Option (List (BitVec 8)))) off n = some val →
      (bs.drop off).take n = val := by intro _ _ _ _ h; cases h
  let sIn : List SymVal :=
    ([.ptr 0 28896, .ptr 0 31984, .val (.int .w64 128#64),
      .ptr 0 26816, .ptr 0 26849, .ptr 0 12880, .val (.int .w64 33#64),
      .ptr 0 26882, .ptr 0 26915, .ptr 0 24768, .ptr 0 33056,
      .val (.v128 0#128), .ptr 0 32336, .val (.int .w64 128#64)] : List SymVal).reverse
  have hInEq : ([.int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 31984#64), .int .w64 128#64,
      .int .w64 (ab 0 + 26816#64), .int .w64 (ab 0 + 26849#64), .int .w64 (ab 0 + 12880#64),
      .int .w64 33#64, .int .w64 (ab 0 + 26882#64), .int .w64 (ab 0 + 26915#64),
      .int .w64 (ab 0 + 24768#64), .int .w64 (ab 0 + 33056#64), .v128 0#128,
      .int .w64 (ab 0 + 32336#64), .int .w64 128#64] : List Val).reverse =
      sIn.map (SymVal.eval (fun _ => ab 0)) := by
    simp [sIn, symVal_eval_val, symVal_eval_ptr]
  rw [hInEq]
  -- Segment 0 -> keccak2 #1 (26816, 26849 -> 31984, 32336)
  rcases b162_step_core envCtx (ab 0) (.int .w64 0#64) (.int .w64 0#64)
    (word128OfBytesLE prf0 16) (word128OfBytesLE prf0 48) (word128OfBytesLE prf0 64)
    (word128OfBytesLE prf0 80) (word128OfBytesLE prf0 96) (word128OfBytesLE prf0 112)
    (word128OfBytesLE prf1 0) with ⟨e0, ws0, _, _, _, _, hS0, hCall0, hWr0, hd00, hd01, hd02, hd03, _⟩
  refine stepByteOps_sound hSymN (by omega) (hInitN stack) (writesInBounds_nil _) (by rw [hStackLen]; exact hS0) ?_
  intro hWB0
  let s1 := applyWritesRev stack ws0
  have hS1Len : s1.length = 32992 := by dsimp only [s1]; rw [applyWritesRev_length hWB0, hStackLen]
  have hS1Desc : (s1.drop 28896).take 32 =
      leBytes64 (ab 0 + 26816#64) ++ leBytes64 33#64 ++
      leBytes64 (ab 0 + 26849#64) ++ leBytes64 33#64 :=
    desc32_of_4_slices (by rw [hS1Len]; decide)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd00)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd01)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd02)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd03)
  have hS1Pres : ∀ j, ¬(12880 ≤ j ∧ j < 12912) → ¬(28896 ≤ j ∧ j < 28928) →
      ¬(31456 ≤ j ∧ j < 31584) → ¬(31984 ≤ j ∧ j < 32112) → ¬(32336 ≤ j ∧ j < 32464) →
      s1[j]? = stack[j]? := fun j h1 h2 h3 h4 h5 =>
    applyWritesRev_getElem?_of_all hWB0 hWr0 fun off len hOk => by
      simp only [b162Seg0WrOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
  have hS1C0 : (s1.drop 26816).take 33 = coins ++ [0#8] := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => hS1Pres j (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)), hC0]
  have hS1C1 : (s1.drop 26849).take 33 = coins ++ [1#8] := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => hS1Pres j (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)), hC1]
  let s2 := updateBytes2 s1 31984 prf0 32336 prf1
  have hS2Len : s2.length = 32992 := by
    dsimp only [s2]; rw [updateBytes2_length (by rw [hS1Len, hP0Len]; decide) (by rw [hS1Len, hP1Len]; decide), hS1Len]
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hCall0]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  have hSplit1 := ptsTo_split5 (o1 := 26816) (l1 := 33) (o2 := 26849) (l2 := 33)
    (o3 := 28896) (l3 := 32) (o4 := 31984) (l4 := 128) (o5 := 32336) (l5 := 128)
    (by rw [hS1Len]; exact hAb) (by decide) (by decide) (by decide) (by decide) (by rw [hS1Len]; decide)
  have hSplit2 := ptsTo_split5 (o1 := 26816) (l1 := 33) (o2 := 26849) (l2 := 33)
    (o3 := 28896) (l3 := 32) (o4 := 31984) (l4 := 128) (o5 := 32336) (l5 := 128)
    (by rw [hS2Len]; exact hAb) (by decide) (by decide) (by decide) (by decide) (by rw [hS2Len]; decide)
  have hS1B0 : 31984 + prf0.length ≤ s1.length := by omega
  have hS1B1 : 32336 + prf1.length ≤ s1.length := by omega
  refine call_keccak2_distinct_of_split
    (p0Off := 26816) (p1Off := 26849) (bs' := s2)
    (msg0 := coins ++ [0#8]) (msg1 := coins ++ [1#8])
    (old0 := (s1.drop 31984).take 128) (old1 := (s1.drop 32336).take 128)
    (G := ptsToGap5 (ab 0) s1 26816 33 26849 33 28896 32 31984 128 32336 128)
    hKeccak (by rw [hS1Len]; exact hAb)
    (by rw [hS1Len]; decide) (by rw [hS1Len]; decide) (by rw [hS1Len]; decide)
    (by rw [hS1Len]; decide) (by rw [hS1Len]; decide)
    (by simp [hCoinsLen]) (by simp [hCoinsLen]) (by simp [hS1Len]) (by simp [hS1Len])
    (by rw [hSplit1, hS1Desc, hS1C0, hS1C1]; dsimp only [ptsToGap5]; sep_perm)
    (by dsimp only [ptsToGap5]
        rw [hSplit2,
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          hS1Desc, hS1C0, hS1C1,
          show (s2.drop 31984).take 128 = prf0 by
            simpa [s2, hP0Len] using updateBytes2_slice_0 hS1B0 hS1B1 (Or.inl (by rw [hP0Len]; decide)),
          show (s2.drop 32336).take 128 = prf1 by
            simpa [s2, hP1Len] using updateBytes2_slice_1 hS1B0 hS1B1,
          updateBytes2_take_disjoint hS1B0 hS1B1 (by decide) (by decide),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inr (by rw [hP0Len])) (Or.inl (by decide)),
          updateBytes2_drop_disjoint hS1B0 hS1B1 (by rw [hP0Len]; decide) (by rw [hP1Len])]
        dsimp only [prf0, prf1]; sep_perm) ?_
  intro rv0
  -- Segment 1 -> keccak2 #2 (26882, 26915 -> 31456, 12880)
  rcases b162_step_core envCtx (ab 0) rv0 (.int .w64 0#64)
    (word128OfBytesLE prf0 16) (word128OfBytesLE prf0 48) (word128OfBytesLE prf0 64)
    (word128OfBytesLE prf0 80) (word128OfBytesLE prf0 96) (word128OfBytesLE prf0 112)
    (word128OfBytesLE prf1 0) with ⟨e0', _, e1, ws1, _, _, hS0', _, _, _, _, _, _, hS1, hCall1, hWr1, hd10, hd11, hd12, hd13, _⟩
  have : e0' = e0 := by have := hS0'.symm.trans hS0; cases this; rfl
  subst e0'
  have hEnv1 : ([rv0].reverse ++ e0.map (SymVal.eval (fun _ => ab 0))) =
      ((.val rv0 :: e0).map (SymVal.eval (fun _ => ab 0))) := rfl
  rw [hEnv1]
  refine stepByteOps_sound hSymN (by omega) (hInitN s2) (writesInBounds_nil _) (by rw [hS2Len]; exact hS1) ?_
  intro hWB1
  let s3 := applyWritesRev s2 ws1
  have hS3Len : s3.length = 32992 := by dsimp only [s3]; rw [applyWritesRev_length hWB1, hS2Len]
  have hS3Desc : (s3.drop 28896).take 32 =
      leBytes64 (ab 0 + 26882#64) ++ leBytes64 33#64 ++
      leBytes64 (ab 0 + 26915#64) ++ leBytes64 33#64 :=
    desc32_of_4_slices (by rw [hS3Len]; decide)
      (applyWritesRev_slice_eq_of_lookup hWB1 hd10)
      (applyWritesRev_slice_eq_of_lookup hWB1 hd11)
      (applyWritesRev_slice_eq_of_lookup hWB1 hd12)
      (applyWritesRev_slice_eq_of_lookup hWB1 hd13)
  have hS3Pres2 : ∀ j, ¬(28896 ≤ j ∧ j < 28928) → s3[j]? = s2[j]? := fun j hN =>
    applyWritesRev_getElem?_of_all hWB1 hWr1 fun off len hOk => by
      simp only [b162Seg1WrOk, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
  have hS3C2 : (s3.drop 26882).take 33 = coins ++ [2#8] := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => by
      rw [hS3Pres2 j (noMem ha hb (by decide)),
          updateBytes2_getElem?_outside hS1B0 hS1B1 (Or.inl (outLt hb (by decide))) (Or.inl (outLt hb (by decide))),
          hS1Pres j (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))], hC2]
  have hS3C3 : (s3.drop 26915).take 33 = coins ++ [3#8] := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => by
      rw [hS3Pres2 j (noMem ha hb (by decide)),
          updateBytes2_getElem?_outside hS1B0 hS1B1 (Or.inl (outLt hb (by decide))) (Or.inl (outLt hb (by decide))),
          hS1Pres j (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))], hC3]
  let s4 := updateBytes2 s3 31456 prf2 12880 prf3
  have hS4Len : s4.length = 32992 := by
    dsimp only [s4]; rw [updateBytes2_length (by rw [hS3Len, hP2Len]; decide) (by rw [hS3Len, hP3Len]; decide), hS3Len]
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hCall1]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  have hSplit3 := ptsTo_split5 (o1 := 12880) (l1 := 128) (o2 := 26882) (l2 := 33)
    (o3 := 26915) (l3 := 33) (o4 := 28896) (l4 := 32) (o5 := 31456) (l5 := 128)
    (by rw [hS3Len]; exact hAb) (by decide) (by decide) (by decide) (by decide) (by rw [hS3Len]; decide)
  have hSplit4 := ptsTo_split5 (o1 := 12880) (l1 := 128) (o2 := 26882) (l2 := 33)
    (o3 := 26915) (l3 := 33) (o4 := 28896) (l4 := 32) (o5 := 31456) (l5 := 128)
    (by rw [hS4Len]; exact hAb) (by decide) (by decide) (by decide) (by decide) (by rw [hS4Len]; decide)
  have hS3B0 : 31456 + prf2.length ≤ s3.length := by omega
  have hS3B1 : 12880 + prf3.length ≤ s3.length := by omega
  refine call_keccak2_distinct_of_split
    (p0Off := 26882) (p1Off := 26915) (bs' := s4)
    (msg0 := coins ++ [2#8]) (msg1 := coins ++ [3#8])
    (old0 := (s3.drop 31456).take 128) (old1 := (s3.drop 12880).take 128)
    (G := ptsToGap5 (ab 0) s3 12880 128 26882 33 26915 33 28896 32 31456 128)
    hKeccak (by rw [hS3Len]; exact hAb)
    (by rw [hS3Len]; decide) (by rw [hS3Len]; decide) (by rw [hS3Len]; decide)
    (by rw [hS3Len]; decide) (by rw [hS3Len]; decide)
    (by simp [hCoinsLen]) (by simp [hCoinsLen]) (by simp [hS3Len]) (by simp [hS3Len])
    (by rw [hSplit3, hS3Desc, hS3C2, hS3C3]; dsimp only [ptsToGap5]; sep_perm)
    (by dsimp only [ptsToGap5]
        rw [hSplit4,
          show (s4.drop 12880).take 128 = prf3 by
            simpa [s4, hP3Len] using updateBytes2_slice_1 hS3B0 hS3B1,
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP3Len]; decide)),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP3Len]; decide)),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP3Len]; decide)),
          hS3Desc, hS3C2, hS3C3,
          show (s4.drop 31456).take 128 = prf2 by
            simpa [s4, hP2Len] using updateBytes2_slice_0 hS3B0 hS3B1 (Or.inr (by rw [hP3Len]; decide)),
          updateBytes2_take_disjoint hS3B0 hS3B1 (by decide) (by decide),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP3Len])),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP3Len]; decide)),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP3Len]; decide)),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP3Len]; decide)),
          updateBytes2_drop_disjoint hS3B0 hS3B1 (by rw [hP2Len]) (by rw [hP3Len]; decide)]
        dsimp only [prf2, prf3]; sep_perm) ?_
  intro rv1
  -- Segment 2 -> br 163
  rcases b162_step_core envCtx (ab 0) rv0 rv1
    (word128OfBytesLE prf0 16) (word128OfBytesLE prf0 48) (word128OfBytesLE prf0 64)
    (word128OfBytesLE prf0 80) (word128OfBytesLE prf0 96) (word128OfBytesLE prf0 112)
    (word128OfBytesLE prf1 0) with
    ⟨e0f, _, e1f, _, e2, ws2, hS0f, _, _, _, _, _, _, hS1f, _, _, _, _, _, _,
     hS2, hWr2, hW16, hW64, hW96, hW112, hTermArgs⟩
  have : e0f = e0 := by have := hS0f.symm.trans hS0; cases this; rfl
  subst e0f
  have : e1f = e1 := by have := hS1f.symm.trans hS1; cases this; rfl
  subst e1f
  have hS4P0 : (s4.drop 31984).take 128 = prf0 := by
    rw [list_slice_eq_of_getElem? (ys := s2) fun j ha hb => by
      rw [updateBytes2_getElem?_outside hS3B0 hS3B1 (Or.inr (by rw [hP2Len]; exact outGe ha (by decide))) (Or.inr (by rw [hP3Len]; exact outGe ha (by decide))),
          hS3Pres2 j (noMem ha hb (by decide))]]
    simpa [s2, hP0Len] using updateBytes2_slice_0 hS1B0 hS1B1 (Or.inl (by rw [hP0Len]; decide))
  have hS4P1 : (s4.drop 32336).take 128 = prf1 := by
    rw [list_slice_eq_of_getElem? (ys := s2) fun j ha hb => by
      rw [updateBytes2_getElem?_outside hS3B0 hS3B1 (Or.inr (by rw [hP2Len]; exact outGe ha (by decide))) (Or.inr (by rw [hP3Len]; exact outGe ha (by decide))),
          hS3Pres2 j (noMem ha hb (by decide))]]
    simpa [s2, hP1Len] using updateBytes2_slice_1 hS1B0 hS1B1
  have hS4P2 : (s4.drop 31456).take 128 = prf2 := by
    simpa [s4, hP2Len] using updateBytes2_slice_0 hS3B0 hS3B1 (Or.inr (by rw [hP3Len]; decide))
  have hS4P3 : (s4.drop 12880).take 128 = prf3 := by
    simpa [s4, hP3Len] using updateBytes2_slice_1 hS3B0 hS3B1
  have hSubSlice : ∀ (src : List (BitVec 8)) (baseOff subOff : Nat),
      src.length = 128 → subOff + 16 ≤ 128 → (s4.drop baseOff).take 128 = src →
      (s4.drop (baseOff + subOff)).take 16 = leBytes128 (word128OfBytesLE src subOff) := by
    intro src baseOff subOff hLen hSub hEq
    have hD := congrArg (fun l => (l.drop subOff).take 16) hEq
    rw [List.drop_take, List.drop_drop, List.take_take, show min 16 (128 - subOff) = 16 by omega] at hD
    rw [hD]; exact (leBytes128_word128_slice (bs := src) (off := subOff) (by omega)).symm
  have hSymB162 : ∀ s sv, b162SymMap envCtx s = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by
    intro s sv h; unfold b162SymMap at h; split at h <;> cases h; rfl
  have hInit2 : ∀ off n val,
      initB162Post (word128OfBytesLE prf0 16) (word128OfBytesLE prf0 48) (word128OfBytesLE prf0 64)
        (word128OfBytesLE prf0 80) (word128OfBytesLE prf0 96) (word128OfBytesLE prf0 112)
        (word128OfBytesLE prf1 0) off n = some val → (s4.drop off).take n = val := by
    intro off n val hI
    unfold initB162Post at hI
    by_cases hn : n = 16
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte] at hI
      split at hI <;> cases hI
      · exact hSubSlice prf0 31984 16 hP0Len (by decide) hS4P0
      · exact hSubSlice prf0 31984 48 hP0Len (by decide) hS4P0
      · exact hSubSlice prf0 31984 64 hP0Len (by decide) hS4P0
      · exact hSubSlice prf0 31984 80 hP0Len (by decide) hS4P0
      · exact hSubSlice prf0 31984 96 hP0Len (by decide) hS4P0
      · exact hSubSlice prf0 31984 112 hP0Len (by decide) hS4P0
      · exact hSubSlice prf1 32336 0 hP1Len (by decide) hS4P1
    · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte] at hI; cases hI
  have hEnv2 : ([rv1].reverse ++ e1.map (SymVal.eval (fun _ => ab 0))) =
      ((.val rv1 :: e1).map (SymVal.eval (fun _ => ab 0))) := rfl
  rw [hEnv2]
  refine stepByteOps_sound hSymB162 (by omega) hInit2 (writesInBounds_nil _) (by rw [hS4Len]; exact hS2) ?_
  intro hWB2
  let s5 := applyWritesRev s4 ws2
  have hS5Len : s5.length = 32992 := by dsimp only [s5]; rw [applyWritesRev_length hWB2, hS4Len]
  have hS5Pres4 : ∀ j, ¬(28896 ≤ j ∧ j < 29024) → s5[j]? = s4[j]? := fun j hN =>
    applyWritesRev_getElem?_of_all hWB2 hWr2 fun off len hOk => by
      simp only [b162Seg2WrOk, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, arm64WpFuncM_ret]
  rw [MlKemV5BufSim.envGetList_map_symVal, hTermArgs]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr, BitVec.add_zero, decodeLE_leBytes128]
  refine hCont s5 hS5Len
    (by rw [list_slice_eq_of_getElem? (ys := s4) fun j ha hb => hS5Pres4 j (noMem ha hb (by decide)), hS4P0])
    (by rw [list_slice_eq_of_getElem? (ys := s4) fun j ha hb => hS5Pres4 j (noMem ha hb (by decide)), hS4P1])
    (by rw [list_slice_eq_of_getElem? (ys := s4) fun j ha hb => hS5Pres4 j (noMem ha hb (by decide)), hS4P2])
    (by rw [list_slice_eq_of_getElem? (ys := s4) fun j ha hb => hS5Pres4 j (noMem ha hb (by decide)), hS4P3])
    (by have := applyWritesRev_slice_eq_of_lookup hWB2 hW16; rw [encodeLE_decodeLE_leBytes128] at this
        exact this.trans (leBytes128_word128_slice (bs := prf0) (off := 16) (by omega)))
    (by have := applyWritesRev_slice_eq_of_lookup hWB2 hW64; rw [encodeLE_decodeLE_leBytes128] at this
        exact this.trans (leBytes128_word128_slice (bs := prf0) (off := 64) (by omega)))
    (by have := applyWritesRev_slice_eq_of_lookup hWB2 hW96; rw [encodeLE_decodeLE_leBytes128] at this
        exact this.trans (leBytes128_word128_slice (bs := prf0) (off := 96) (by omega)))
    (by have := applyWritesRev_slice_eq_of_lookup hWB2 hW112; rw [encodeLE_decodeLE_leBytes128] at this
        exact this.trans (leBytes128_word128_slice (bs := prf0) (off := 112) (by omega))) ?_
  intro idx hIdx hN1 hN2 hN3 hN4 hN5
  rw [hS5Pres4 idx hN2,
      updateBytes2_getElem?_outside hS3B0 hS3B1 (by rw [hP2Len]; omega) (by rw [hP3Len]; omega),
      hS3Pres2 idx (by omega),
      updateBytes2_getElem?_outside hS1B0 hS1B1 (by rw [hP0Len]; omega) (by rw [hP1Len]; omega),
      hS1Pres idx (by omega) (by omega) hN3 hN4 hN5]

private theorem b192_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack coins : List (BitVec 8)}
    (hMemset2048 : KyberEncMemset2048Ok envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hStackLen : stack.length = 32992)
    (hCoinsLen : coins.length = 32)
    (hCoins24720 : (stack.drop 24720).take 32 = coins)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      (stack'.drop 31456).take 33 = coins ++ [4#8] →
      (stack'.drop 31489).take 33 = coins ++ [5#8] →
      (stack'.drop 31522).take 33 = coins ++ [6#8] →
      (stack'.drop 31555).take 33 = coins ++ [7#8] →
      (∀ idx < 32992,
        ¬(12880 ≤ idx ∧ idx < 13008) →
        ¬(26816 ≤ idx ∧ idx < 28864) →
        ¬(31456 ≤ idx ∧ idx < 31588) →
        ¬(32016 ≤ idx ∧ idx < 32112) →
        ¬(32784 ≤ idx ∧ idx < 32912) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 193
          [.int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 32784#64), .int .w64 128#64,
           .int .w64 (ab 0 + 31456#64), .int .w64 (ab 0 + 31489#64), .int .w64 (ab 0 + 26816#64),
           .int .w64 (envCtx.symAddr 36), .int .w64 33#64, .int .w64 (ab 0 + 31522#64),
           .int .w64 (ab 0 + 31555#64), .int .w64 (ab 0 + 33056#64), .v128 0#128,
           .int .w64 (ab 0 + 31984#64), .int .w64 128#64] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 192 [.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)] [] := by
  have hBlk : mlkemV5KyberEnc_l1.blocks[192]? = some (mlkemV5KyberEnc_l1.blocks[192]!) :=
    blocks_getElem?_eq 192 (by decide)
  have hOps : (mlkemV5KyberEnc_l1.blocks[192]!).ops.map PromotedOp.orig =
      ((blkOps 192).take 12).map .orig ++
        (.orig (.call 2 1 [3, 7, 5]) :: (((blkOps 192).drop 13).map .orig ++ [])) := by
    have hSplit : blkOps 192 =
        (blkOps 192).take 12 ++ (.call 2 1 [3, 7, 5] :: ((blkOps 192).drop 13 ++ [])) := rfl
    simpa [blkOps, List.map_append] using congrArg (List.map PromotedOp.orig) hSplit
  have hTerm : (mlkemV5KyberEnc_l1.blocks[192]!).term =
      .br 193 [61, 57, 51, 35, 23, 89, 102, 63, 29, 27, 101, 46, 55, 49] := rfl
  refine arm64WpPromotedBlock_kept_step hBlk hOps ?_
  let wLo := word128OfBytesLE coins 0
  let wHi := word128OfBytesLE coins 16
  have hSymN : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
  have hInitN : ∀ (bs : List (BitVec 8)) off n val,
      (fun _ _ : Nat => (none : Option (List (BitVec 8)))) off n = some val →
      (bs.drop off).take n = val := by intro _ _ _ _ h; cases h
  have hInEq : ([.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)] : List Val).reverse =
      ([.ptr 0 33056, .val (.int .w64 (envCtx.symAddr 36))] : List SymVal).map (SymVal.eval (fun _ => ab 0)) := by
    simp [symVal_eval_val, symVal_eval_ptr]
  rw [hInEq]
  rcases b192_step_core (ab 0) (envCtx.symAddr 36) (.int .w64 0#64) wLo wHi with ⟨e0, _, _, hS0, hC0, _⟩
  refine stepByteOps_sound hSymN (by omega) (hInitN stack) (writesInBounds_nil _) (by rw [hStackLen]; exact hS0) ?_
  intro _
  dsimp only [applyWritesRev, evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hC0]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  refine call_memset2048_in_buf hMemset2048 (by rw [hStackLen]; exact hAb) (by rw [hStackLen]; decide) ?_
  intro rv0
  let s1 := updateBytes stack 26816 (List.replicate 2048 0#8)
  have hS1Len : s1.length = 32992 := by
    dsimp only [s1]; rw [updateBytes_length _ _ _ (by simp only [List.length_replicate, hStackLen]; decide), hStackLen]
  rcases b192_step_core (ab 0) (envCtx.symAddr 36) rv0 wLo wHi with
    ⟨e0', e1, ws1, hS0', _, hS1, hWr1, h4a, h4b, h4c, h5a, h5b, h5c, h6a, h6b, h6c, h7a, h7b, h7c, hTermArgs⟩
  have : e0' = e0 := by have := hS0'.symm.trans hS0; cases this; rfl
  subst e0'
  have hInit1 : ∀ off n val, initCoins24720 wLo wHi off n = some val → (s1.drop off).take n = val := by
    intro off n val hI
    unfold initCoins24720 at hI
    have hCoinsS1 : (s1.drop 24720).take 32 = coins := by
      rw [updateBytes_slice_disjoint _ _ _ _ _ (by simp only [List.length_replicate, hStackLen]; decide) (Or.inl (by decide)), hCoins24720]
    by_cases h1 : (off == 24720 && n == 16) = true
    · simp only [h1, ↓reduceIte, Option.some.injEq] at hI
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      rcases h1 with ⟨rfl, rfl⟩; subst hI
      have hT := congrArg (List.take 16) hCoinsS1
      rw [List.take_take, show min 16 32 = 16 by decide] at hT
      rw [hT]; simpa [wLo] using (leBytes128_word128_slice (bs := coins) (off := 0) (by omega)).symm
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hI
      by_cases h2 : (off == 24736 && n == 16) = true
      · simp only [h2, ↓reduceIte, Option.some.injEq] at hI
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        rcases h2 with ⟨rfl, rfl⟩; subst hI
        have hD := congrArg (fun l => (l.drop 16).take 16) hCoinsS1
        rw [List.drop_take, List.drop_drop, List.take_take] at hD
        rw [show (24720 + 16) = 24736 by decide, show min 16 (32 - 16) = 16 by decide] at hD
        rw [hD]; simpa [wHi] using (leBytes128_word128_slice (bs := coins) (off := 16) (by omega)).symm
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hI; cases hI
  have hEnv1 : ([rv0].reverse ++ e0.map (SymVal.eval (fun _ => ab 0))) =
      ((.val rv0 :: e0).map (SymVal.eval (fun _ => ab 0))) := rfl
  rw [hEnv1]
  refine stepByteOps_sound hSymN (by omega) hInit1 (writesInBounds_nil _) (by rw [hS1Len]; exact hS1) ?_
  intro hWB1
  let s2 := applyWritesRev s1 ws1
  have hS2Len : s2.length = 32992 := by dsimp only [s2]; rw [applyWritesRev_length hWB1, hS1Len]
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, arm64WpFuncM_ret]
  rw [MlKemV5BufSim.envGetList_map_symVal, hTermArgs]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  have mkC : ∀ off (nonce : BitVec 8), off + 33 ≤ 32992 →
      lookupBytes (fun _ _ => none) ws1 off 16 = some (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 wLo))) →
      lookupBytes (fun _ _ => none) ws1 (off + 16) 16 = some (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes128 wHi))) →
      lookupBytes (fun _ _ => none) ws1 (off + 32) 1 = some [nonce] →
      (s2.drop off).take 33 = coins ++ [nonce] := by
    intro off nonce hOff ha hb hc
    exact coinsNonce33_of_3_slices (by omega) hCoinsLen
      (by have := applyWritesRev_slice_eq_of_lookup hWB1 ha; rwa [encodeLE_decodeLE_leBytes128] at this)
      (by have := applyWritesRev_slice_eq_of_lookup hWB1 hb; rwa [encodeLE_decodeLE_leBytes128] at this)
      (applyWritesRev_slice_eq_of_lookup hWB1 hc)
  refine hCont s2 hS2Len
    (mkC 31456 4#8 (by decide) h4a h4b h4c) (mkC 31489 5#8 (by decide) h5a h5b h5c)
    (mkC 31522 6#8 (by decide) h6a h6b h6c) (mkC 31555 7#8 (by decide) h7a h7b h7c) ?_
  intro idx hIdx hN1 hN2 hN3 hN4 hN5
  have hP2 : s2[idx]? = s1[idx]? := applyWritesRev_getElem?_of_all hWB1 hWr1 fun off len hOk => by
    simp only [b192Seg1WrOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
  have hP1 : s1[idx]? = stack[idx]? :=
    updateBytes_getElem?_eq _ _ _ _ (by simp only [List.length_replicate, hStackLen]; decide) (by simp only [List.length_replicate]; omega)
  rw [hP2, hP1]

set_option maxHeartbeats 400000 in
private theorem b193_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack coins : List (BitVec 8)}
    (hKeccak : KyberEncKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hStackLen : stack.length = 32992)
    (hCoinsLen : coins.length = 32)
    (hC4 : (stack.drop 31456).take 33 = coins ++ [4#8])
    (hC5 : (stack.drop 31489).take 33 = coins ++ [5#8])
    (hC6 : (stack.drop 31522).take 33 = coins ++ [6#8])
    (hC7 : (stack.drop 31555).take 33 = coins ++ [7#8])
    (hCont : ∀ stack' : List (BitVec 8),
      let prf4 := shake256List 128 (coins ++ [4#8])
      let prf5 := shake256List 128 (coins ++ [5#8])
      let prf6 := shake256List 128 (coins ++ [6#8])
      let prf7 := shake256List 128 (coins ++ [7#8])
      stack'.length = 32992 →
      (stack'.drop 28896).take 128 = prf4 →
      (stack'.drop 29024).take 32 = prf5.take 32 →
      (stack'.drop 29088).take 64 = prf5.drop 64 →
      (stack'.drop 32336).take 128 = prf6 →
      (stack'.drop 12880).take 128 = prf7 →
      (∀ idx < 32992,
        ¬(12880 ≤ idx ∧ idx < 13008) →
        ¬(28896 ≤ idx ∧ idx < 29152) →
        ¬(31984 ≤ idx ∧ idx < 32112) →
        ¬(32336 ≤ idx ∧ idx < 32464) →
        ¬(32784 ≤ idx ∧ idx < 32912) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 194
          [.int .w64 0#64, .int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 26816#64),
           .int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 12880#64), .int .w64 (ab 0 + 33056#64),
           .v128 (word128OfBytesLE prf5 48), .v128 (word128OfBytesLE prf5 32),
           .v128 (word128OfBytesLE prf7 64)] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 193
        [.int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 32784#64), .int .w64 128#64,
         .int .w64 (ab 0 + 31456#64), .int .w64 (ab 0 + 31489#64), .int .w64 (ab 0 + 26816#64),
         .int .w64 (envCtx.symAddr 36), .int .w64 33#64, .int .w64 (ab 0 + 31522#64),
         .int .w64 (ab 0 + 31555#64), .int .w64 (ab 0 + 33056#64), .v128 0#128,
         .int .w64 (ab 0 + 31984#64), .int .w64 128#64] [] := by
  have hBlk : mlkemV5KyberEnc_l1.blocks[193]? = some (mlkemV5KyberEnc_l1.blocks[193]!) :=
    blocks_getElem?_eq 193 (by decide)
  have hOps : (mlkemV5KyberEnc_l1.blocks[193]!).ops.map PromotedOp.orig =
      ((blkOps 193).take 28).map .orig ++
        (.orig (.call 11 2 [27, 26, 25, 15, 14]) ::
          ((((blkOps 193).drop 29).take 24).map .orig ++
            (.orig (.call 11 2 [14, 12, 7, 9, 5]) ::
              (((blkOps 193).drop 54).map .orig ++ [])))) := by
    have hSplit : blkOps 193 =
        (blkOps 193).take 28 ++
          (.call 11 2 [27, 26, 25, 15, 14] ::
            (((blkOps 193).drop 29).take 24 ++
              (.call 11 2 [14, 12, 7, 9, 5] :: ((blkOps 193).drop 54 ++ [])))) := rfl
    simpa [blkOps, List.map_append] using congrArg (List.map PromotedOp.orig) hSplit
  have hTerm : (mlkemV5KyberEnc_l1.blocks[193]!).term =
      .br 194 [42, 37, 98, 97, 55, 93, 1, 4, 45] := rfl
  refine arm64WpPromotedBlock_kept_step hBlk hOps ?_
  let prf4 := shake256List 128 (coins ++ [4#8])
  let prf5 := shake256List 128 (coins ++ [5#8])
  let prf6 := shake256List 128 (coins ++ [6#8])
  let prf7 := shake256List 128 (coins ++ [7#8])
  have hP4Len : prf4.length = 128 := by simp [prf4]
  have hP5Len : prf5.length = 128 := by simp [prf5]
  have hP6Len : prf6.length = 128 := by simp [prf6]
  have hP7Len : prf7.length = 128 := by simp [prf7]
  have hSymN : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
  have hInitN : ∀ (bs : List (BitVec 8)) off n val,
      (fun _ _ : Nat => (none : Option (List (BitVec 8)))) off n = some val →
      (bs.drop off).take n = val := by intro _ _ _ _ h; cases h
  let sIn : List SymVal :=
    ([.ptr 0 28896, .ptr 0 32784, .val (.int .w64 128#64),
      .ptr 0 31456, .ptr 0 31489, .ptr 0 26816, .val (.int .w64 (envCtx.symAddr 36)),
      .val (.int .w64 33#64), .ptr 0 31522, .ptr 0 31555, .ptr 0 33056,
      .val (.v128 0#128), .ptr 0 31984, .val (.int .w64 128#64)] : List SymVal).reverse
  have hInEq : ([.int .w64 (ab 0 + 28896#64), .int .w64 (ab 0 + 32784#64), .int .w64 128#64,
      .int .w64 (ab 0 + 31456#64), .int .w64 (ab 0 + 31489#64), .int .w64 (ab 0 + 26816#64),
      .int .w64 (envCtx.symAddr 36), .int .w64 33#64, .int .w64 (ab 0 + 31522#64),
      .int .w64 (ab 0 + 31555#64), .int .w64 (ab 0 + 33056#64), .v128 0#128,
      .int .w64 (ab 0 + 31984#64), .int .w64 128#64] : List Val).reverse =
      sIn.map (SymVal.eval (fun _ => ab 0)) := by
    simp [sIn, symVal_eval_val, symVal_eval_ptr]
  rw [hInEq]
  -- Segment 0 -> keccak2 #1 (31456, 31489 -> 32784, 31984)
  rcases b193_step_core (ab 0) (envCtx.symAddr 36) (.int .w64 0#64) (.int .w64 0#64) prf4 prf5 prf7 with
    ⟨e0, ws0, _, _, _, _, hS0, hCall0, hWr0, hd00, hd01, hd02, hd03, _⟩
  refine stepByteOps_sound hSymN (by omega) (hInitN stack) (writesInBounds_nil _) (by rw [hStackLen]; exact hS0) ?_
  intro hWB0
  let s1 := applyWritesRev stack ws0
  have hS1Len : s1.length = 32992 := by dsimp only [s1]; rw [applyWritesRev_length hWB0, hStackLen]
  have hS1Desc : (s1.drop 28896).take 32 =
      leBytes64 (ab 0 + 31456#64) ++ leBytes64 33#64 ++
      leBytes64 (ab 0 + 31489#64) ++ leBytes64 33#64 :=
    desc32_of_4_slices (by rw [hS1Len]; decide)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd00)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd01)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd02)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd03)
  have hS1Pres : ∀ j, ¬(28896 ≤ j ∧ j < 28928) → ¬(31984 ≤ j ∧ j < 32016) → ¬(32336 ≤ j ∧ j < 32464) →
      s1[j]? = stack[j]? := fun j h1 h2 h3 =>
    applyWritesRev_getElem?_of_all hWB0 hWr0 fun off len hOk => by
      simp only [b193Seg0WrOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
  have hS1C4 : (s1.drop 31456).take 33 = coins ++ [4#8] := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => hS1Pres j (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)), hC4]
  have hS1C5 : (s1.drop 31489).take 33 = coins ++ [5#8] := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => hS1Pres j (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)), hC5]
  let s2 := updateBytes2 s1 32784 prf4 31984 prf5
  have hS2Len : s2.length = 32992 := by
    dsimp only [s2]; rw [updateBytes2_length (by rw [hS1Len, hP4Len]; decide) (by rw [hS1Len, hP5Len]; decide), hS1Len]
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hCall0]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  have hSplit1 := ptsTo_split5 (o1 := 28896) (l1 := 32) (o2 := 31456) (l2 := 33)
    (o3 := 31489) (l3 := 33) (o4 := 31984) (l4 := 128) (o5 := 32784) (l5 := 128)
    (by rw [hS1Len]; exact hAb) (by decide) (by decide) (by decide) (by decide) (by rw [hS1Len]; decide)
  have hSplit2 := ptsTo_split5 (o1 := 28896) (l1 := 32) (o2 := 31456) (l2 := 33)
    (o3 := 31489) (l3 := 33) (o4 := 31984) (l4 := 128) (o5 := 32784) (l5 := 128)
    (by rw [hS2Len]; exact hAb) (by decide) (by decide) (by decide) (by decide) (by rw [hS2Len]; decide)
  have hS1B0 : 32784 + prf4.length ≤ s1.length := by omega
  have hS1B1 : 31984 + prf5.length ≤ s1.length := by omega
  refine call_keccak2_distinct_of_split
    (p0Off := 31456) (p1Off := 31489) (bs' := s2)
    (msg0 := coins ++ [4#8]) (msg1 := coins ++ [5#8])
    (old0 := (s1.drop 32784).take 128) (old1 := (s1.drop 31984).take 128)
    (G := ptsToGap5 (ab 0) s1 28896 32 31456 33 31489 33 31984 128 32784 128)
    hKeccak (by rw [hS1Len]; exact hAb)
    (by rw [hS1Len]; decide) (by rw [hS1Len]; decide) (by rw [hS1Len]; decide)
    (by rw [hS1Len]; decide) (by rw [hS1Len]; decide)
    (by simp [hCoinsLen]) (by simp [hCoinsLen]) (by simp [hS1Len]) (by simp [hS1Len])
    (by rw [hSplit1, hS1Desc, hS1C4, hS1C5]; dsimp only [ptsToGap5]; sep_perm)
    (by dsimp only [ptsToGap5]
        rw [hSplit2,
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          hS1Desc, hS1C4, hS1C5,
          show (s2.drop 31984).take 128 = prf5 by
            simpa [s2, hP5Len] using updateBytes2_slice_1 hS1B0 hS1B1,
          show (s2.drop 32784).take 128 = prf4 by
            simpa [s2, hP4Len] using updateBytes2_slice_0 hS1B0 hS1B1 (Or.inr (by rw [hP5Len]; decide)),
          updateBytes2_take_disjoint hS1B0 hS1B1 (by decide) (by decide),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inl (by decide)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by decide)) (Or.inr (by rw [hP5Len])),
          updateBytes2_drop_disjoint hS1B0 hS1B1 (by rw [hP4Len]) (by rw [hP5Len]; decide)]
        dsimp only [prf4, prf5]; sep_perm) ?_
  intro rv0
  -- Segment 1 -> keccak2 #2 (31522, 31555 -> 32336, 12880)
  rcases b193_step_core (ab 0) (envCtx.symAddr 36) rv0 (.int .w64 0#64) prf4 prf5 prf7 with
    ⟨e0', _, e1, ws1, _, _, hS0', _, _, _, _, _, _, hS1, hCall1, hWr1, hd10, hd11, hd12, hd13, _⟩
  have : e0' = e0 := by have := hS0'.symm.trans hS0; cases this; rfl
  subst e0'
  have hEnv1 : ([rv0].reverse ++ e0.map (SymVal.eval (fun _ => ab 0))) =
      ((.val rv0 :: e0).map (SymVal.eval (fun _ => ab 0))) := rfl
  rw [hEnv1]
  refine stepByteOps_sound hSymN (by omega) (hInitN s2) (writesInBounds_nil _) (by rw [hS2Len]; exact hS1) ?_
  intro hWB1
  let s3 := applyWritesRev s2 ws1
  have hS3Len : s3.length = 32992 := by dsimp only [s3]; rw [applyWritesRev_length hWB1, hS2Len]
  have hS3Desc : (s3.drop 28896).take 32 =
      leBytes64 (ab 0 + 31522#64) ++ leBytes64 33#64 ++
      leBytes64 (ab 0 + 31555#64) ++ leBytes64 33#64 :=
    desc32_of_4_slices (by rw [hS3Len]; decide)
      (applyWritesRev_slice_eq_of_lookup hWB1 hd10)
      (applyWritesRev_slice_eq_of_lookup hWB1 hd11)
      (applyWritesRev_slice_eq_of_lookup hWB1 hd12)
      (applyWritesRev_slice_eq_of_lookup hWB1 hd13)
  have hS3Pres2 : ∀ j, ¬(28896 ≤ j ∧ j < 28928) → s3[j]? = s2[j]? := fun j hN =>
    applyWritesRev_getElem?_of_all hWB1 hWr1 fun off len hOk => by
      simp only [b193Seg1WrOk, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
  have hS3C6 : (s3.drop 31522).take 33 = coins ++ [6#8] := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => by
      rw [hS3Pres2 j (noMem ha hb (by decide)),
          updateBytes2_getElem?_outside hS1B0 hS1B1 (Or.inl (outLt hb (by decide))) (Or.inl (outLt hb (by decide))),
          hS1Pres j (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))], hC6]
  have hS3C7 : (s3.drop 31555).take 33 = coins ++ [7#8] := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => by
      rw [hS3Pres2 j (noMem ha hb (by decide)),
          updateBytes2_getElem?_outside hS1B0 hS1B1 (Or.inl (outLt hb (by decide))) (Or.inl (outLt hb (by decide))),
          hS1Pres j (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))], hC7]
  let s4 := updateBytes2 s3 32336 prf6 12880 prf7
  have hS4Len : s4.length = 32992 := by
    dsimp only [s4]; rw [updateBytes2_length (by rw [hS3Len, hP6Len]; decide) (by rw [hS3Len, hP7Len]; decide), hS3Len]
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hCall1]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  have hSplit3 := ptsTo_split5 (o1 := 12880) (l1 := 128) (o2 := 28896) (l2 := 32)
    (o3 := 31522) (l3 := 33) (o4 := 31555) (l4 := 33) (o5 := 32336) (l5 := 128)
    (by rw [hS3Len]; exact hAb) (by decide) (by decide) (by decide) (by decide) (by rw [hS3Len]; decide)
  have hSplit4 := ptsTo_split5 (o1 := 12880) (l1 := 128) (o2 := 28896) (l2 := 32)
    (o3 := 31522) (l3 := 33) (o4 := 31555) (l4 := 33) (o5 := 32336) (l5 := 128)
    (by rw [hS4Len]; exact hAb) (by decide) (by decide) (by decide) (by decide) (by rw [hS4Len]; decide)
  have hS3B0 : 32336 + prf6.length ≤ s3.length := by omega
  have hS3B1 : 12880 + prf7.length ≤ s3.length := by omega
  refine call_keccak2_distinct_of_split
    (p0Off := 31522) (p1Off := 31555) (bs' := s4)
    (msg0 := coins ++ [6#8]) (msg1 := coins ++ [7#8])
    (old0 := (s3.drop 32336).take 128) (old1 := (s3.drop 12880).take 128)
    (G := ptsToGap5 (ab 0) s3 12880 128 28896 32 31522 33 31555 33 32336 128)
    hKeccak (by rw [hS3Len]; exact hAb)
    (by rw [hS3Len]; decide) (by rw [hS3Len]; decide) (by rw [hS3Len]; decide)
    (by rw [hS3Len]; decide) (by rw [hS3Len]; decide)
    (by simp [hCoinsLen]) (by simp [hCoinsLen]) (by simp [hS3Len]) (by simp [hS3Len])
    (by rw [hSplit3, hS3Desc, hS3C6, hS3C7]; dsimp only [ptsToGap5]; sep_perm)
    (by dsimp only [ptsToGap5]
        rw [hSplit4,
          show (s4.drop 12880).take 128 = prf7 by
            simpa [s4, hP7Len] using updateBytes2_slice_1 hS3B0 hS3B1,
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP7Len]; decide)),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP7Len]; decide)),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP7Len]; decide)),
          hS3Desc, hS3C6, hS3C7,
          show (s4.drop 32336).take 128 = prf6 by
            simpa [s4, hP6Len] using updateBytes2_slice_0 hS3B0 hS3B1 (Or.inr (by rw [hP7Len]; decide)),
          updateBytes2_take_disjoint hS3B0 hS3B1 (by decide) (by decide),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP7Len])),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP7Len]; decide)),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP7Len]; decide)),
          updateBytes2_slice_disjoint hS3B0 hS3B1 (Or.inl (by decide)) (Or.inr (by rw [hP7Len]; decide)),
          updateBytes2_drop_disjoint hS3B0 hS3B1 (by rw [hP6Len]) (by rw [hP7Len]; decide)]
        dsimp only [prf6, prf7]; sep_perm) ?_
  intro rv1
  -- Segment 2 -> br 194
  rcases b193_step_core (ab 0) (envCtx.symAddr 36) rv0 rv1 prf4 prf5 prf7 with
    ⟨e0f, _, e1f, _, e2, ws2, hS0f, _, _, _, _, _, _, hS1f, _, _, _, _, _, _,
     hS2, hWr2, hW4, hW5a, hW5b, hW5hi, hTermArgs⟩
  have : e0f = e0 := by have := hS0f.symm.trans hS0; cases this; rfl
  subst e0f
  have : e1f = e1 := by have := hS1f.symm.trans hS1; cases this; rfl
  subst e1f
  have hS4P4 : (s4.drop 32784).take 128 = prf4 := by
    rw [list_slice_eq_of_getElem? (ys := s2) fun j ha hb => by
      rw [updateBytes2_getElem?_outside hS3B0 hS3B1 (Or.inr (by rw [hP6Len]; exact outGe ha (by decide))) (Or.inr (by rw [hP7Len]; exact outGe ha (by decide))),
          hS3Pres2 j (noMem ha hb (by decide))]]
    simpa [s2, hP4Len] using updateBytes2_slice_0 hS1B0 hS1B1 (Or.inr (by rw [hP5Len]; decide))
  have hS4P5 : (s4.drop 31984).take 128 = prf5 := by
    rw [list_slice_eq_of_getElem? (ys := s2) fun j ha hb => by
      rw [updateBytes2_getElem?_outside hS3B0 hS3B1 (Or.inl (outLt hb (by decide))) (Or.inr (by rw [hP7Len]; exact outGe ha (by decide))),
          hS3Pres2 j (noMem ha hb (by decide))]]
    simpa [s2, hP5Len] using updateBytes2_slice_1 hS1B0 hS1B1
  have hS4P6 : (s4.drop 32336).take 128 = prf6 := by
    simpa [s4, hP6Len] using updateBytes2_slice_0 hS3B0 hS3B1 (Or.inr (by rw [hP7Len]; decide))
  have hS4P7 : (s4.drop 12880).take 128 = prf7 := by
    simpa [s4, hP7Len] using updateBytes2_slice_1 hS3B0 hS3B1
  have hSubSlice : ∀ (src : List (BitVec 8)) (baseOff subOff : Nat),
      src.length = 128 → subOff + 16 ≤ 128 → (s4.drop baseOff).take 128 = src →
      (s4.drop (baseOff + subOff)).take 16 = leBytes128 (word128OfBytesLE src subOff) := by
    intro src baseOff subOff hLen hSub hEq
    have hD := congrArg (fun l => (l.drop subOff).take 16) hEq
    rw [List.drop_take, List.drop_drop, List.take_take, show min 16 (128 - subOff) = 16 by omega] at hD
    rw [hD]; exact (leBytes128_word128_slice (bs := src) (off := subOff) (by omega)).symm
  have hInit2 : ∀ off n val, initB193Post prf4 prf5 prf7 off n = some val → (s4.drop off).take n = val := by
    intro off n val hI
    unfold initB193Post at hI
    by_cases hn : n = 16
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte] at hI
      split at hI <;> cases hI
      · exact hSubSlice prf4 32784 0 hP4Len (by decide) hS4P4
      · exact hSubSlice prf4 32784 16 hP4Len (by decide) hS4P4
      · exact hSubSlice prf4 32784 32 hP4Len (by decide) hS4P4
      · exact hSubSlice prf4 32784 48 hP4Len (by decide) hS4P4
      · exact hSubSlice prf4 32784 64 hP4Len (by decide) hS4P4
      · exact hSubSlice prf4 32784 80 hP4Len (by decide) hS4P4
      · exact hSubSlice prf4 32784 96 hP4Len (by decide) hS4P4
      · exact hSubSlice prf4 32784 112 hP4Len (by decide) hS4P4
      · exact hSubSlice prf5 31984 0 hP5Len (by decide) hS4P5
      · exact hSubSlice prf5 31984 16 hP5Len (by decide) hS4P5
      · exact hSubSlice prf5 31984 32 hP5Len (by decide) hS4P5
      · exact hSubSlice prf5 31984 48 hP5Len (by decide) hS4P5
      · exact hSubSlice prf5 31984 64 hP5Len (by decide) hS4P5
      · exact hSubSlice prf5 31984 80 hP5Len (by decide) hS4P5
      · exact hSubSlice prf5 31984 96 hP5Len (by decide) hS4P5
      · exact hSubSlice prf5 31984 112 hP5Len (by decide) hS4P5
      · exact hSubSlice prf7 12880 64 hP7Len (by decide) hS4P7
    · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte] at hI; cases hI
  have hEnv2 : ([rv1].reverse ++ e1.map (SymVal.eval (fun _ => ab 0))) =
      ((.val rv1 :: e1).map (SymVal.eval (fun _ => ab 0))) := rfl
  rw [hEnv2]
  refine stepByteOps_sound hSymN (by omega) hInit2 (writesInBounds_nil _) (by rw [hS4Len]; exact hS2) ?_
  intro hWB2
  let s5 := applyWritesRev s4 ws2
  have hS5Len : s5.length = 32992 := by dsimp only [s5]; rw [applyWritesRev_length hWB2, hS4Len]
  have hS5Pres4 : ∀ j, ¬(28896 ≤ j ∧ j < 29152) → s5[j]? = s4[j]? := fun j hN =>
    applyWritesRev_getElem?_of_all hWB2 hWr2 fun off len hOk => by
      simp only [b193Seg2WrOk, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, arm64WpFuncM_ret]
  rw [MlKemV5BufSim.envGetList_map_symVal, hTermArgs]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr, decodeLE_leBytes128]
  have hOut4 : (s5.drop 28896).take 128 = prf4 := by
    refine slice128_of_8_chunks hP4Len fun c => ?_
    have hG := finRange_map_eq_at hW4 c
    have hSl := applyWritesRev_slice_eq_of_lookup hWB2 hG
    dsimp only at hSl; rwa [encodeLE_decodeLE_leBytes128] at hSl
  have hOut5lo : (s5.drop 29024).take 32 = prf5.take 32 :=
    slice32_of_2_chunks (by rw [hS5Len]; decide) (by omega)
      (by have hSl := applyWritesRev_slice_eq_of_lookup hWB2 hW5a; dsimp only at hSl; rwa [encodeLE_decodeLE_leBytes128] at hSl)
      (by have hSl := applyWritesRev_slice_eq_of_lookup hWB2 hW5b; dsimp only at hSl; rwa [encodeLE_decodeLE_leBytes128] at hSl)
  have hOut5hi : (s5.drop 29088).take 64 = prf5.drop 64 := by
    have hSl := slice64_of_4_chunks (bs := s5) (src := prf5) (dstOff := 29088) (srcOff := 64) (by omega) fun c => by
      have hG := finRange_map_eq_at hW5hi c
      have hL := applyWritesRev_slice_eq_of_lookup hWB2 hG
      dsimp only at hL; rwa [encodeLE_decodeLE_leBytes128] at hL
    exact hSl.trans (List.take_of_length_le (by simp [hP5Len]))
  refine hCont s5 hS5Len hOut4 hOut5lo hOut5hi
    (by rw [list_slice_eq_of_getElem? (ys := s4) fun j ha hb => hS5Pres4 j (noMem ha hb (by decide)), hS4P6])
    (by rw [list_slice_eq_of_getElem? (ys := s4) fun j ha hb => hS5Pres4 j (noMem ha hb (by decide)), hS4P7]) ?_
  intro idx hIdx hN1 hN2 hN3 hN4 hN5
  rw [hS5Pres4 idx hN2,
      updateBytes2_getElem?_outside hS3B0 hS3B1 (by rw [hP6Len]; omega) (by rw [hP7Len]; omega),
      hS3Pres2 idx (by omega),
      updateBytes2_getElem?_outside hS1B0 hS1B1 (by rw [hP4Len]; omega) (by rw [hP5Len]; omega),
      hS1Pres idx (by omega) (by omega) hN4]

private theorem b203_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack coins : List (BitVec 8)}
    (hKeccak : KyberEncKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hStackLen : stack.length = 32992)
    (hCoinsLen : coins.length = 32)
    (hCoins24720 : (stack.drop 24720).take 32 = coins)
    (hCont : ∀ stack' : List (BitVec 8),
      let prf8 := shake256List 128 (coins ++ [8#8])
      stack'.length = 32992 →
      (stack'.drop 32784).take 128 = prf8 →
      (∀ idx < 32992,
        ¬(12880 ≤ idx ∧ idx < 13008) →
        ¬(13184 ≤ idx ∧ idx < 13392) →
        ¬(24752 ≤ idx ∧ idx < 24753) →
        ¬(28896 ≤ idx ∧ idx < 29024) →
        ¬(31456 ≤ idx ∧ idx < 31488) →
        ¬(32784 ≤ idx ∧ idx < 32912) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 204
          [.int .w64 0#64, .int .w64 (ab 0 + 32784#64), .int .w64 (ab 0 + 12880#64),
           .int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64), .v128 0#128] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 203 [.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)] [] := by
  have hBlk : mlkemV5KyberEnc_l1.blocks[203]? = some (mlkemV5KyberEnc_l1.blocks[203]!) :=
    blocks_getElem?_eq 203 (by decide)
  have hOps : (mlkemV5KyberEnc_l1.blocks[203]!).ops.map PromotedOp.orig =
      ((blkOps 203).take 55).map .orig ++
        (.orig (.call 11 2 [23, 21, 17, 19, 15]) :: (((blkOps 203).drop 56).map .orig ++ [])) := by
    have hSplit : blkOps 203 =
        (blkOps 203).take 55 ++ (.call 11 2 [23, 21, 17, 19, 15] :: ((blkOps 203).drop 56 ++ [])) := rfl
    simpa [blkOps, List.map_append] using congrArg (List.map PromotedOp.orig) hSplit
  have hTerm : (mlkemV5KyberEnc_l1.blocks[203]!).term = .br 204 [34, 32, 55, 88, 87, 14] := rfl
  refine arm64WpPromotedBlock_kept_step hBlk hOps ?_
  let prf8 := shake256List 128 (coins ++ [8#8])
  have hP8Len : prf8.length = 128 := by simp [prf8]
  have hSymN : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval (fun _ => ab 0) = .int .w64 (envCtx.symAddr s) := by intro _ _ h; cases h
  have hInitN : ∀ (bs : List (BitVec 8)) off n val,
      (fun _ _ : Nat => (none : Option (List (BitVec 8)))) off n = some val →
      (bs.drop off).take n = val := by intro _ _ _ _ h; cases h
  have hInEq : ([.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)] : List Val).reverse =
      ([.ptr 0 33056, .val (.int .w64 (envCtx.symAddr 36))] : List SymVal).map (SymVal.eval (fun _ => ab 0)) := by
    simp [symVal_eval_val, symVal_eval_ptr]
  rw [hInEq]
  -- Segment 0 -> aliased keccak2 (24720, 24720 -> 28896, 12880)
  rcases b203_step_core (ab 0) (envCtx.symAddr 36) (.int .w64 0#64) prf8 with
    ⟨e0, ws0, _, _, hS0, hCall0, hWr0, hN8, hd0, hd1, hd2, hd3, _⟩
  refine stepByteOps_sound hSymN (by omega) (hInitN stack) (writesInBounds_nil _) (by rw [hStackLen]; exact hS0) ?_
  intro hWB0
  let s1 := applyWritesRev stack ws0
  have hS1Len : s1.length = 32992 := by dsimp only [s1]; rw [applyWritesRev_length hWB0, hStackLen]
  have hS1Desc : (s1.drop 31456).take 32 =
      leBytes64 (ab 0 + 24720#64) ++ leBytes64 33#64 ++
      leBytes64 (ab 0 + 24720#64) ++ leBytes64 33#64 :=
    desc32_of_4_slices (by rw [hS1Len]; decide)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd0)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd1)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd2)
      (applyWritesRev_slice_eq_of_lookup hWB0 hd3)
  have hS1Pres : ∀ j, ¬(24752 ≤ j ∧ j < 24753) → ¬(28896 ≤ j ∧ j < 29024) → ¬(31456 ≤ j ∧ j < 31488) →
      s1[j]? = stack[j]? := fun j h1 h2 h3 =>
    applyWritesRev_getElem?_of_all hWB0 hWr0 fun off len hOk => by
      simp only [b203Seg0WrOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
  have hS1Msg : (s1.drop 24720).take 33 = coins ++ [8#8] := by
    have h32 : (s1.drop 24720).take 32 = coins := by
      rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => hS1Pres j (by omega) (by omega) (by omega), hCoins24720]
    have h1 : (s1.drop 24752).take 1 = [8#8] := applyWritesRev_slice_eq_of_lookup hWB0 hN8
    exact slice_append_eq (n1 := 32) (n2 := 1) h32 h1 (by omega)
  let s2 := updateBytes2 s1 28896 prf8 12880 prf8
  have hS2Len : s2.length = 32992 := by
    dsimp only [s2]; rw [updateBytes2_length (by rw [hS1Len, hP8Len]; decide) (by rw [hS1Len, hP8Len]; decide), hS1Len]
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hCall0]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  have hSplit1 := ptsTo_split4 (o1 := 12880) (l1 := 128) (o2 := 24720) (l2 := 33)
    (o3 := 28896) (l3 := 128) (o4 := 31456) (l4 := 32)
    (by rw [hS1Len]; exact hAb) (by decide) (by decide) (by decide) (by rw [hS1Len]; decide)
  have hSplit2 := ptsTo_split4 (o1 := 12880) (l1 := 128) (o2 := 24720) (l2 := 33)
    (o3 := 28896) (l3 := 128) (o4 := 31456) (l4 := 32)
    (by rw [hS2Len]; exact hAb) (by decide) (by decide) (by decide) (by rw [hS2Len]; decide)
  have hS1B0 : 28896 + prf8.length ≤ s1.length := by omega
  have hS1B1 : 12880 + prf8.length ≤ s1.length := by omega
  refine call_keccak2_aliased_of_split
    (pOff := 24720) (bs' := s2) (msg := coins ++ [8#8])
    (old0 := (s1.drop 28896).take 128) (old1 := (s1.drop 12880).take 128)
    (G := ptsToGap4 (ab 0) s1 12880 128 24720 33 28896 128 31456 32)
    hKeccak (by rw [hS1Len]; exact hAb)
    (by rw [hS1Len]; decide) (by rw [hS1Len]; decide)
    (by rw [hS1Len]; decide) (by rw [hS1Len]; decide)
    (by simp [hCoinsLen]) (by simp [hS1Len]) (by simp [hS1Len])
    (by rw [hSplit1, hS1Desc, hS1Msg]; dsimp only [ptsToGap4]; sep_perm)
    (by dsimp only [ptsToGap4]
        rw [hSplit2,
          show (s2.drop 12880).take 128 = prf8 by
            simpa [s2, hP8Len] using updateBytes2_slice_1 hS1B0 hS1B1,
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by omega)) (Or.inr (by omega)),
          show (s2.drop 28896).take 128 = prf8 by
            simpa [s2, hP8Len] using updateBytes2_slice_0 hS1B0 hS1B1 (Or.inr (by omega)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inr (by omega)) (Or.inr (by omega)),
          hS1Desc, hS1Msg,
          updateBytes2_take_disjoint hS1B0 hS1B1 (by omega) (by omega),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by omega)) (Or.inr (by omega)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inl (by omega)) (Or.inr (by omega)),
          updateBytes2_slice_disjoint hS1B0 hS1B1 (Or.inr (by omega)) (Or.inr (by omega)),
          updateBytes2_drop_disjoint hS1B0 hS1B1 (by omega) (by omega)]
        dsimp only [prf8]; sep_perm) ?_
  intro rv0
  -- Segment 1 -> br 204
  rcases b203_step_core (ab 0) (envCtx.symAddr 36) rv0 prf8 with
    ⟨e0', _, e1, ws1, hS0', _, _, _, _, _, _, _, hS1, hWr1, hW8, hTermArgs⟩
  have : e0' = e0 := by have := hS0'.symm.trans hS0; cases this; rfl
  subst e0'
  have hS2P8 : (s2.drop 28896).take 128 = prf8 := by
    simpa [s2, hP8Len] using updateBytes2_slice_0 hS1B0 hS1B1 (Or.inr (by omega))
  have hSubSlice : ∀ subOff, subOff + 16 ≤ 128 →
      (s2.drop (28896 + subOff)).take 16 = leBytes128 (word128OfBytesLE prf8 subOff) := by
    intro subOff hSub
    have hD := congrArg (fun l => (l.drop subOff).take 16) hS2P8
    rw [List.drop_take, List.drop_drop, List.take_take, show min 16 (128 - subOff) = 16 by omega] at hD
    rw [hD]; exact (leBytes128_word128_slice (bs := prf8) (off := subOff) (by omega)).symm
  have hInit1 : ∀ off n val, initB203Post prf8 off n = some val → (s2.drop off).take n = val := by
    intro off n val hI
    unfold initB203Post at hI
    by_cases hn : n = 16
    · subst hn; simp only [beq_self_eq_true, ↓reduceIte] at hI
      split at hI <;> cases hI
      · exact hSubSlice 0 (by decide)
      · exact hSubSlice 16 (by decide)
      · exact hSubSlice 32 (by decide)
      · exact hSubSlice 48 (by decide)
      · exact hSubSlice 64 (by decide)
      · exact hSubSlice 80 (by decide)
      · exact hSubSlice 96 (by decide)
      · exact hSubSlice 112 (by decide)
    · simp only [beq_false_of_ne hn, Bool.false_eq_true, ↓reduceIte] at hI; cases hI
  have hEnv1 : ([rv0].reverse ++ e0.map (SymVal.eval (fun _ => ab 0))) =
      ((.val rv0 :: e0).map (SymVal.eval (fun _ => ab 0))) := rfl
  rw [hEnv1]
  refine stepByteOps_sound hSymN (by omega) hInit1 (writesInBounds_nil _) (by rw [hS2Len]; exact hS1) ?_
  intro hWB1
  let s3 := applyWritesRev s2 ws1
  have hS3Len : s3.length = 32992 := by dsimp only [s3]; rw [applyWritesRev_length hWB1, hS2Len]
  simp only [evalPromotedOps, hTerm, evalPromotedTerm, arm64WpFuncM_ret]
  rw [MlKemV5BufSim.envGetList_map_symVal, hTermArgs]
  simp only [List.map, symVal_eval_val, symVal_eval_ptr]
  have hOut8 : (s3.drop 32784).take 128 = prf8 := by
    refine slice128_of_8_chunks hP8Len fun c => ?_
    have hG := finRange_map_eq_at hW8 c
    have hSl := applyWritesRev_slice_eq_of_lookup hWB1 hG
    dsimp only at hSl; rwa [encodeLE_decodeLE_leBytes128] at hSl
  refine hCont s3 hS3Len hOut8 ?_
  intro idx hIdx hN1 hN2 hN3 hN4 hN5 hN6
  have hP3 : s3[idx]? = s2[idx]? := applyWritesRev_getElem?_of_all hWB1 hWr1 fun off len hOk => by
    simp only [b203Seg1WrOk, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hOk; omega
  rw [hP3, updateBytes2_getElem?_outside hS1B0 hS1B1 (by rw [hP8Len]; omega) (by rw [hP8Len]; omega),
      hS1Pres idx hN3 hN4 hN5]

/-! #### Section 6d: Public Top-Level Theorem (`b161..b210 -> b211`) -/

public section

/-- Complete ProofLib V5 correctness and memory-safety theorem for Phases 3+4 (`b161..b210 -> b211`)
    of `kyber_encapsulate`: copies `A^T || t_hat || tailZero32` (`10272` B from `[12880..23152)`
    to `[2608..12880)`), zeroes `ct` (`1568` B at `[23152..24720)`), computes `r_hat[0..3]`
    (`CBD2 + FwdNTT`) at `[24768..26816)`, `e1[0..3]` (`CBD2`) at `[26816..28864)`, and `e2`
    (`CBD2`) at `[12880..13392)`, while preserving every byte outside `kyberEncNoiseWritten`
    (including `sretPtr`, `m`, `H(pk)`, `K_bar`, and `coins`). -/
theorem kyberEncV5_noise_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp} {F : SepProp}
    {stack coins atSlice : List (BitVec 8)}
    (hMemcpy : KyberEncMemcpy10272Ok envCtx)
    (hMemset1568 : KyberEncMemset1568Ok envCtx)
    (hMemset2048 : KyberEncMemset2048Ok envCtx)
    (hKeccak : KyberEncKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 32992 ≤ 2 ^ 64)
    (hStackLen : stack.length = 32992)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 2576).take 32 = coins)
    (hAtLen : atSlice.length = 10272)
    (hAt : (stack.drop 12880).take 10272 = atSlice)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 32992 →
      (stack'.drop 2608).take 10272 = atSlice →
      (stack'.drop 23152).take 1568 = List.replicate 1568 0#8 →
      (∀ i : Fin 4,
        (stack'.drop (24768 + 512 * i.val)).take 512 =
          Encaps2Defs.poly16ToBytes (kyberEncRHat coins i)) →
      (∀ i : Fin 4,
        (stack'.drop (26816 + 512 * i.val)).take 512 =
          Encaps2Defs.poly16ToBytes (kyberEncE1 coins i)) →
      (stack'.drop 12880).take 512 =
        Encaps2Defs.poly16ToBytes (kyberEncE2 coins) →
      (∀ idx < 32992, ¬ kyberEncNoiseWritten idx → stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ kyberEncNoiseRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
          post tailPost 211
          [.int .w64 (envCtx.symAddr 36), .int .w64 (ab 0 + 33056#64)]
          (initRegs (keptAllocaPlan 32992))) :
    (ptsTo (ab 0) .full stack ∗ kyberEncNoiseRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberEnc_l1 (keptAllocaPlan 32992)
        post tailPost 161
        [.int .w64 (ab 0 + 26816#64), .int .w64 (ab 0 + 33056#64)]
        (initRegs (keptAllocaPlan 32992)) := by
  refine b161_wp hMemcpy hMemset1568 hMemset2048 hAb hStackLen hCoinsLen hCoins hAtLen hAt ?_
  intro s1 hL1 hAt1 hCt1 hCoins1 hC0 hC1 hC2 hC3 hP1
  refine b162_wp hKeccak hAb hL1 hCoinsLen hC0 hC1 hC2 hC3 ?_
  intro s2
  dsimp only
  intro hL2 h31984 h32336 h31456 h12880 h28912 h28960 h28992 h29008 hP2
  refine kyberEncV5_b163_to_b192 hL2 (by simp) (by simp) (by simp) (by simp)
    h31984 h32336 h31456 h12880 h28912 h28960 h28992 h29008 ?_
  intro s3 hL3 hCst3 hR0 hR1 hR2 hR3 hP3
  have hCoins3 : (s3.drop 24720).take 32 = coins := by
    rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb => by
      rw [hP3 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP2 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))], hCoins1]
  refine b192_wp hMemset2048 hAb hL3 hCoinsLen hCoins3 ?_
  intro s4 hL4 hC4 hC5 hC6 hC7 hP4
  refine b193_wp hKeccak hAb hL4 hCoinsLen hC4 hC5 hC6 hC7 ?_
  intro s5
  dsimp only
  intro hL5 h28896 h29024 h29088 h32336_5 h12880_5 hP5
  have hCst5 : stackHasCbd2Csts s5 := by
    intro k v hK
    have hkBnd : 16 * k + 16 ≤ 2480 := by have := cbd2CstChunk_bounds hK; omega
    rw [list_slice_eq_of_getElem? (ys := s3) fun j ha hb => by
      have hb' : j < 2480 := Nat.lt_of_lt_of_le hb hkBnd
      have ha' : 0 ≤ j := Nat.zero_le j
      rw [hP5 j (ltUb hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)),
          hP4 j (ltUb hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide))]]
    exact hCst3 k v hK
  refine kyberEncV5_b194_to_b203 hL5 hCst5 (by simp) (by simp) (by simp) (by simp)
    h28896 h29024 h29088 h32336_5 h12880_5 ?_
  intro s6 hL6 hE1_0 hE1_1 hE1_2 hE1_3 hP6
  have hCoins6 : (s6.drop 24720).take 32 = coins := by
    rw [list_slice_eq_of_getElem? (ys := s3) fun j ha hb => by
      rw [hP6 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP5 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP4 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))], hCoins3]
  refine b203_wp hKeccak hAb hL6 hCoinsLen hCoins6 ?_
  intro s7
  dsimp only
  intro hL7 h32784_7 hP7
  have hCst7 : stackHasCbd2Csts s7 := by
    intro k v hK
    have hkBnd : 16 * k + 16 ≤ 2480 ∧ ¬(1728 ≤ 16 * k ∧ 16 * k < 2128) := by
      have := cbd2CstChunk_bounds hK; omega
    rw [list_slice_eq_of_getElem? (ys := s5) fun j ha hb => by
      have hb' : j < 2480 := Nat.lt_of_lt_of_le hb hkBnd.1
      have ha' : 0 ≤ j := Nat.zero_le j
      rw [hP7 j (ltUb hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)),
          hP6 j (ltUb hb' (by decide)) (by omega) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide))]]
    exact hCst5 k v hK
  refine kyberEncV5_b204_to_b211 hL7 hCst7 (by simp) h32784_7 ?_
  intro s8 hL8 hE2 hP8
  have hAt8 : (s8.drop 2608).take 10272 = atSlice := by
    rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb => by
      rw [hP8 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP7 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP6 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP5 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP4 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP3 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP2 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))], hAt1]
  have hCt8 : (s8.drop 23152).take 1568 = List.replicate 1568 0#8 := by
    rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb => by
      rw [hP8 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP7 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP6 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP5 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP4 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP3 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)),
          hP2 j (ltUb hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide)) (noMem ha hb (by decide))], hCt1]
  have hRHat8 : ∀ i : Fin 4,
      (s8.drop (24768 + 512 * i.val)).take 512 = Encaps2Defs.poly16ToBytes (kyberEncRHat coins i) := by
    intro i
    rw [list_slice_eq_of_getElem? (ys := s3) fun j ha hb => by
      have ha' : 24768 ≤ j := by omega
      have hb' : j < 26816 := by omega
      rw [hP8 j (ltUb hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)),
          hP7 j (ltUb hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)),
          hP6 j (ltUb hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)),
          hP5 j (ltUb hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)),
          hP4 j (ltUb hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide))]]
    fin_cases i
    · exact hR0
    · exact hR1
    · exact hR2
    · exact hR3
  have hE1_8 : ∀ i : Fin 4,
      (s8.drop (26816 + 512 * i.val)).take 512 = Encaps2Defs.poly16ToBytes (kyberEncE1 coins i) := by
    intro i
    rw [list_slice_eq_of_getElem? (ys := s6) fun j ha hb => by
      have ha' : 26816 ≤ j := by omega
      have hb' : j < 28864 := by omega
      rw [hP8 j (ltUb hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)),
          hP7 j (ltUb hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide)) (noMem ha' hb' (by decide))]]
    fin_cases i
    · exact hE1_0
    · exact hE1_1
    · exact hE1_2
    · exact hE1_3
  refine hCont s8 hL8 hAt8 hCt8 hRHat8 hE1_8 hE2 ?_
  intro idx hIdx hNotWr
  dsimp only [kyberEncNoiseWritten] at hNotWr
  push Not at hNotWr
  rcases hNotWr with ⟨hW1, hW2, hW3, hW4, hW5, hW6, hW7, hW8, hW9, hW10⟩
  rw [hP8 idx hIdx (by omega) (by omega),
      hP7 idx hIdx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      hP6 idx hIdx (by omega) (by omega) (by omega) (by omega),
      hP5 idx hIdx (by omega) (by omega) (by omega) (by omega) (by omega),
      hP4 idx hIdx (by omega) (by omega) (by omega) (by omega) (by omega),
      hP3 idx hIdx (by omega) (by omega) (by omega) (by omega) (by omega),
      hP2 idx hIdx (by omega) (by omega) (by omega) (by omega) (by omega),
      hP1 idx hIdx (by omega) (by omega) (by omega) (by omega)]

end

end LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Noise
