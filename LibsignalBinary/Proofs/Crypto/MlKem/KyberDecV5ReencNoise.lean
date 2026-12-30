/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5KyberDecDecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Noise -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata
import LibsignalBinary.Proofs.Crypto.MlKem.KyberEncapsPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridges
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import ProofLib.Arm64.Sep.Tactics
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Phase 6 for `neon::kyber_decapsulate` (`b238..b287` -> `b288`)

Steps `mlkemV5KyberDec_l1` under `keptAllocaPlan 34800` from block `238`
(`args = [ab 0 + 28496#64, ab 0 + 34864#64]`) through:
- Part A (`b238..b268` -> `b269`, `args = [ab 0 + 34864#64]`):
  `memcpy` (`sym 2`, `10272` B: copies `A^T || t_hat[0..3] || tailZero32` from `[14560..24832)` to
  `[4288..14560)`), `memset` (`sym 0`, `1568` B zeroing `ct_reenc` at `[24832..26400)` and `2048` B
  zeroing `r_hat[0..3]` at `[26448..28496)`), `2× keccak2<136, 0x1f>` (`sym 16, ccId 3`) on
  `coins‖0..3`, spilling the 22 `.rodata` CBD2/NTT shuffle constants (`sym 23..44`) to
  `[2208..2560)`, and the 4-poly `CBD2(r) + FwdNTT(r)` loop (reading pre-spilled `ro2120` at
  `[400..416)` and `ro2130` at `[384..400)`, plus `zetaAtom` at `sym 6`) writing `r_hat[0..3]`
  to `[26448..28496)`;
- Part B1 (`b269..b279` -> `b280`, `args = [ab 0 + 34864#64]`):
  `memset` (`sym 0`, `2048` B zeroing `e1[0..3]` at `[28496..30544)`), `2× keccak2<136, 0x1f>`
  (`sym 16, ccId 3`) on `coins‖4..7`, and the 4-poly `CBD2(e1)` loop writing `e1[0..3]` to
  `[28496..30544)`;
- Part B2 (`b280..b287` -> `b288`, `args = [ab 0 + 34864#64]`):
  aliased `keccak2<136, 0x1f>` (`sym 16, ccId 3`) on `coins‖8` and `CBD2(e2)` writing `e2` to
  `[14560..15072)`.

All bytes outside `kyberDecReencNoiseWritten` (including `[0..128)` `m'` spill, `[128..136)`
`sretPtr`, `[136..144)` `ctPtr`, `[144..176)` `ro2150`/`ro2140`, `[264..272)` `ptr264`,
`[384..416)` `ro2130`/`ro2120`, `[2560..2624)` `gIn`, `[2624..2656)` `kGood`, `[2656..2688)`
`coins`, `[2688..4288)` `z‖ct`, and `[34560..34592)` `kRej`) are preserved byte-for-byte.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencNoise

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
  cst16_off2120Atom cst16_off2130Atom
  cst16_off21d0Atom cst16_off21e0Atom cst16_off21f0Atom cst16_off2200Atom
  cst16_off2210Atom cst16_off2220Atom cst16_off2230Atom cst16_off2240Atom
  cst16_off2250Atom cst16_off2260Atom cst16_off2270Atom cst16_off2280Atom
  cst16_off2290Atom cst16_off22a0Atom cst16_off22b0Atom cst16_off22c0Atom
  cst16_off22d0Atom cst16_off22e0Atom cst16_off22f0Atom cst16_off2300Atom
  cst16_off2310Atom cst16_off2320Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open GeneratedLean.VDec.MlKemV5KyberDecDecomp (mlkemV5KyberDec_l1)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (poly16ToBytes poly16ToBytes_length)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberEncV5Noise (
  kyberEncRHat kyberEncE1 kyberEncE2 kyberEncNoise_pure_spec
)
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
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (
  shake256List_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 lane64 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdUzp1_8h simdUzp2_8h simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
  simdTrn1_4s simdTrn2_4s simdTbl16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  simdAdd4s simdUshr4s simdAddhn4h simdAddhn2_8h simdIns64 simdZip1_2d simdZip2_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (Vec32)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (simdBarrett8h_eq_mla)

public section

/-! ## 1. Public Callee Contracts, `.rodata` Context, & Stack Specification -/

/-- External `memcpy` contract at `(sym := 2, ccId := 1)` for `10272`-byte full-ownership copy
    (`A^T || t_hat[0..3] || tailZero32` from `ab 0 + 14560` to `ab 0 + 4288` in `b238`). -/
@[expose] def KyberDecReencMemcpy10272Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dstBs srcBs : List (BitVec 8)),
    dstBs.length = 10272 → srcBs.length = 10272 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 2 1 spec ∧
      (∀ dst src : BitVec 64,
        dst.toNat + 10272 ≤ 2 ^ 64 → src.toNat + 10272 ≤ 2 ^ 64 →
        (ptsTo dst .full dstBs ∗ ptsTo src .full srcBs) ⊢
          spec.pre [.int .w64 dst, .int .w64 src, .int .w64 10272#64]) ∧
      (∀ dst src : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 src, .int .w64 10272#64] rets ⊢
          ptsTo dst .full srcBs ∗ ptsTo src .full srcBs ∗ ⌜∃ rv, rets = [rv]⌝)

/-- External `memset` contract at `(sym := 0, ccId := 1)` for `1568`-byte full-ownership zeroing
    (re-encrypted ciphertext buffer `ab 0 + 24832` in `b238`). -/
@[expose] def KyberDecReencMemset1568Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (oldBs : List (BitVec 8)),
    oldBs.length = 1568 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 0 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 1568 ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 1568#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 1568#64] rets ⊢
          ptsTo dst .full (List.replicate 1568 0#8) ∗ ⌜∃ rv, rets = [rv]⌝)

/-- External `memset` contract at `(sym := 0, ccId := 1)` for `2048`-byte full-ownership zeroing
    (`r_hat[0..3]` at `ab 0 + 26448` in `b238` and `e1[0..3]` at `ab 0 + 28496` in `b269`). -/
@[expose] def KyberDecReencMemset2048Ok (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (oldBs : List (BitVec 8)),
    oldBs.length = 2048 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 0 1 spec ∧
      (∀ dst : BitVec 64,
        dst.toNat + 2048 ≤ 2 ^ 64 →
        ptsTo dst .full oldBs ⊢
          spec.pre [.int .w64 dst, .int .w64 0#64, .int .w64 2048#64]) ∧
      (∀ dst : BitVec 64, ∀ rets : List Val,
        spec.post [.int .w64 dst, .int .w64 0#64, .int .w64 2048#64] rets ⊢
          ptsTo dst .full (List.replicate 2048 0#8) ∗ ⌜∃ rv, rets = [rv]⌝)

/-- External `keccak2<136, 0x1f>` (`SHAKE-256`, 128-byte output) two-lane contract at
    `(sym := 16, ccId := 3)` for 33-byte PRF inputs overwriting initialized 128-byte output
    slices. Parameterized by `dq0 dq1` so it covers both distinct (`.full`) and aliased
    (`p0 = p1`, `dq0 = dq1 = .own Qp.full.div2`) calls. -/
@[expose] def KyberDecReencKeccak136_1fOk (envCtx : Arm64EnvCtx) : Prop :=
  ∀ (dq0 dq1 : Dfrac) (p0 p1 : BitVec 64) (msg0 msg1 oldOut0 oldOut1 : List (BitVec 8)),
    msg0.length = 33 → msg1.length = 33 →
    oldOut0.length = 128 → oldOut1.length = 128 →
    p0.toNat + 33 ≤ 2 ^ 64 → p1.toNat + 33 ≤ 2 ^ 64 →
    ∃ spec : V4CallSpec SepProp,
      envCtx.calls 16 3 spec ∧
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

/-- Persistent `.rodata` atoms (`sym 6` `zetaAtom` and `sym 23..44`: 22 CBD2/NTT 16-byte shuffle
    constants) read during Phase 6 (`b240..b268`). -/
@[expose] def kyberDecReencNoiseRoSep (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 23) .discarded cst16_off2210Atom.bytes ∗
  ptsTo (envCtx.symAddr 24) .discarded cst16_off2250Atom.bytes ∗
  ptsTo (envCtx.symAddr 25) .discarded cst16_off2260Atom.bytes ∗
  ptsTo (envCtx.symAddr 26) .discarded cst16_off2270Atom.bytes ∗
  ptsTo (envCtx.symAddr 27) .discarded cst16_off2280Atom.bytes ∗
  ptsTo (envCtx.symAddr 28) .discarded cst16_off2290Atom.bytes ∗
  ptsTo (envCtx.symAddr 29) .discarded cst16_off22a0Atom.bytes ∗
  ptsTo (envCtx.symAddr 30) .discarded cst16_off22b0Atom.bytes ∗
  ptsTo (envCtx.symAddr 31) .discarded cst16_off22c0Atom.bytes ∗
  ptsTo (envCtx.symAddr 32) .discarded cst16_off22d0Atom.bytes ∗
  ptsTo (envCtx.symAddr 33) .discarded cst16_off22e0Atom.bytes ∗
  ptsTo (envCtx.symAddr 34) .discarded cst16_off22f0Atom.bytes ∗
  ptsTo (envCtx.symAddr 35) .discarded cst16_off2300Atom.bytes ∗
  ptsTo (envCtx.symAddr 36) .discarded cst16_off2310Atom.bytes ∗
  ptsTo (envCtx.symAddr 37) .discarded cst16_off21d0Atom.bytes ∗
  ptsTo (envCtx.symAddr 38) .discarded cst16_off21e0Atom.bytes ∗
  ptsTo (envCtx.symAddr 39) .discarded cst16_off21f0Atom.bytes ∗
  ptsTo (envCtx.symAddr 40) .discarded cst16_off2200Atom.bytes ∗
  ptsTo (envCtx.symAddr 41) .discarded cst16_off2220Atom.bytes ∗
  ptsTo (envCtx.symAddr 42) .discarded cst16_off2230Atom.bytes ∗
  ptsTo (envCtx.symAddr 43) .discarded cst16_off2240Atom.bytes ∗
  ptsTo (envCtx.symAddr 44) .discarded cst16_off2320Atom.bytes ∗
  ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes

/-- Exact 2 entry arguments `[x26, x29]` entering block `238` (matching `KyberDecV5Sample.kyberDecB238Args`). -/
@[expose] def kyberDecB238Args (ab0 : BitVec 64) : List Val :=
  [ .int .w64 (ab0 + 28496#64),
    .int .w64 (ab0 + 34864#64) ]

/-- Exact 1 exit argument `[x29]` entering block `288` after Phase 6 completes. -/
@[expose] def kyberDecB288Args (ab0 : BitVec 64) : List Val :=
  [ .int .w64 (ab0 + 34864#64) ]

/-- Byte offsets within `alloca 0` (`34800` B) potentially modified by `b238..b287`.
    Every byte outside `kyberDecReencNoiseWritten` (including `[0..1792)` `mSpill`/`sretPtr`/
    `ctPtr`/`ro2150`/`ro2140`/`ptr264`/`ro2130`/`ro2120`, `[2560..4288)` `gIn`/`kGood`/`coins`/
    `jIn`, `[15072..24832)`, `[31088..33136)`, and `[34144..34592)` including `kRej`) is
    preserved byte-for-byte. -/
@[expose] def kyberDecReencNoiseWritten (idx : Nat) : Prop :=
  (1792 ≤ idx ∧ idx < 2560) ∨
  (4288 ≤ idx ∧ idx < 15072) ∨
  (24832 ≤ idx ∧ idx < 26433) ∨
  (26448 ≤ idx ∧ idx < 30544) ∨
  (30576 ≤ idx ∧ idx < 31088) ∨
  (33136 ≤ idx ∧ idx < 33268) ∨
  (33664 ≤ idx ∧ idx < 33792) ∨
  (34016 ≤ idx ∧ idx < 34144) ∨
  (34592 ≤ idx ∧ idx < 34720) ∨
  (34792 ≤ idx ∧ idx < 34800)

/-- O(1) proof that `keptAllocaPlan 34800` is valid for `mlkemV5KyberDec_l1`. -/
theorem kyberDecV5_reencNoise_keptPlan_valid :
    checkMem2Reg mlkemV5KyberDec_l1 (keptAllocaPlan 34800) = true := by
  have hA : mlkemV5KyberDec_l1.allocas = [{ size := 34800, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan, hA]
  decide

end

/-! ## 2. Private Byte-Slice, `ptsTo` Framing, & Exact Call-Block Stepper -/

private def updateBytes (bs : List (BitVec 8)) (off : Nat) (patch : List (BitVec 8)) :
    List (BitVec 8) :=
  bs.take off ++ patch ++ bs.drop (off + patch.length)

private theorem updateBytes_length {bs patch : List (BitVec 8)} {off : Nat}
    (hEnd : off + patch.length ≤ bs.length) :
    (updateBytes bs off patch).length = bs.length := by
  simp only [updateBytes, List.length_append, List.length_take, List.length_drop]
  omega

private theorem updateBytes_slice_eq {bs patch : List (BitVec 8)} {off : Nat}
    (hEnd : off + patch.length ≤ bs.length) :
    ((updateBytes bs off patch).drop off).take patch.length = patch := by
  simp only [updateBytes]
  have hTakeLen : (bs.take off).length = off := by rw [List.length_take]; omega
  rw [List.append_assoc, List.drop_append, hTakeLen, Nat.sub_self, List.drop_zero,
    List.drop_eq_nil_of_le (by rw [List.length_take]; omega), List.nil_append,
    List.take_append_of_le_length (Nat.le_refl _), List.take_length]

private theorem updateBytes_getElem?_of_disjoint {bs patch : List (BitVec 8)} {off idx : Nat}
    (hEnd : off + patch.length ≤ bs.length) (hDisj : idx < off ∨ off + patch.length ≤ idx) :
    (updateBytes bs off patch)[idx]? = bs[idx]? := by
  simp only [updateBytes]
  have hTakeLen : (bs.take off).length = off := by rw [List.length_take]; omega
  rcases hDisj with hLt | hGe
  · rw [List.getElem?_append_left (by simp [hTakeLen]; omega)]
    rw [List.getElem?_append_left (by omega)]
    exact List.getElem?_take_of_lt hLt
  · rw [List.getElem?_append_right (by simp [hTakeLen]; omega)]
    simp only [List.length_append, hTakeLen, List.getElem?_drop]
    congr 1; omega

private theorem list_slice_eq_of_getElem? {xs ys : List (BitVec 8)} {off len : Nat}
    (h : ∀ j, off ≤ j → j < off + len → xs[j]? = ys[j]?) :
    (xs.drop off).take len = (ys.drop off).take len := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < len
  · simp only [List.getElem?_take, List.getElem?_drop, ite_eq_left hk]
    exact h (off + k) (by omega) (by omega)
  · simp only [List.getElem?_take, ite_eq_right hk]

private theorem slice_of_slice {bs : List (BitVec 8)} {o1 l1 o2 l2 : Nat}
    (hSub : o2 + l2 ≤ l1) :
    (((bs.drop o1).take l1).drop o2).take l2 = (bs.drop (o1 + o2)).take l2 := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega), List.drop_drop]

private theorem slice_append_eq {bs : List (BitVec 8)} {off l1 l2 : Nat}
    (hEnd : off + l1 + l2 ≤ bs.length) :
    (bs.drop off).take l1 ++ (bs.drop (off + l1)).take l2 = (bs.drop off).take (l1 + l2) := by
  apply List.ext_getElem?
  intro k
  have hL1 : ((bs.drop off).take l1).length = l1 := by rw [List.length_take, List.length_drop]; omega
  by_cases h1 : k < l1
  · rw [List.getElem?_append_left (by omega)]
    simp only [List.getElem?_take, List.getElem?_drop, ite_eq_left h1,
      ite_eq_left (show k < l1 + l2 by omega)]
  · rw [List.getElem?_append_right (by omega), hL1]
    by_cases h2 : k < l1 + l2
    · simp only [List.getElem?_take, List.getElem?_drop, ite_eq_left h2,
        ite_eq_left (show k - l1 < l2 by omega)]
      congr 1; omega
    · simp only [List.getElem?_take, ite_eq_right h2, ite_eq_right (show ¬ (k - l1 < l2) by omega)]

private theorem ptsTo_split_slice {base : BitVec 64} {bs : List (BitVec 8)}
    {off len : Nat} (hEnd : off + len ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo base .full (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 off) .full ((bs.drop off).take len) ∗
        ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) := by
  have h1 : bs = bs.take off ++ ((bs.drop off).take len ++ bs.drop (off + len)) := by
    have hD : (bs.drop off).take len ++ bs.drop (off + len) = bs.drop off := by
      have hDrop : bs.drop (off + len) = (bs.drop off).drop len := by
        rw [List.drop_drop, Nat.add_comm]
      rw [hDrop, List.take_append_drop]
    rw [hD, List.take_append_drop]
  have hLen1 : (bs.take off).length = off := by rw [List.length_take]; omega
  have hLen2 : ((bs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  have hLen3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  conv_lhs => rw [h1]
  rw [ptsTo_append (by simp [hLen1]; omega),
      ptsTo_append (by simp [hLen2, hLen3]; omega), hLen1, hLen2]
  have hAdd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
      base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [hAdd]

private theorem ptsTo_merge_slice {base : BitVec 64} {bs patch : List (BitVec 8)}
    {off len : Nat} (hEnd : off + len ≤ bs.length) (hBnd : bs.length ≤ 2 ^ 64)
    (hPLen : patch.length = len) :
    (ptsTo base .full (bs.take off) ∗
      ptsTo (base + BitVec.ofNat 64 off) .full patch ∗
      ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) =
      ptsTo base .full (updateBytes bs off patch) := by
  have hLen1 : (bs.take off).length = off := by rw [List.length_take]; omega
  have hLen3 : (bs.drop (off + len)).length = bs.length - (off + len) := List.length_drop
  have hAdd : base + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
      base + BitVec.ofNat 64 (off + len) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  symm
  simp only [updateBytes, hPLen, List.append_assoc]
  rw [ptsTo_append (by simp [hLen1, hPLen, hLen3]; omega),
      ptsTo_append (by simp [hPLen, hLen3]; omega), hLen1, hPLen, hAdd]

private theorem ptsTo_split_two {base : BitVec 64} {bs : List (BitVec 8)}
    {o1 l1 o2 l2 : Nat} (hOrd : o1 + l1 ≤ o2) (hEnd : o2 + l2 ≤ bs.length)
    (hBnd : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      (ptsTo (base + BitVec.ofNat 64 o1) .full ((bs.drop o1).take l1) ∗
        ptsTo (base + BitVec.ofNat 64 o2) .full ((bs.drop o2).take l2) ∗
        (ptsTo base .full (bs.take o1) ∗
         ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
         ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2)))) := by
  have hSplit1 := ptsTo_split_slice (base := base) (bs := bs) (off := o1) (len := l1)
    (by omega) hBnd
  have hDropLen : (bs.drop (o1 + l1)).length = bs.length - (o1 + l1) := List.length_drop
  have hSplit2 := ptsTo_split_slice (base := base + BitVec.ofNat 64 (o1 + l1))
    (bs := bs.drop (o1 + l1)) (off := o2 - (o1 + l1)) (len := l2)
    (by rw [hDropLen]; omega) (by rw [hDropLen]; omega)
  have hA1 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      base + BitVec.ofNat 64 o2 := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1; omega
  have hA2 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2) =
      base + BitVec.ofNat 64 (o2 + l2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1; omega
  have hD1 : (bs.drop (o1 + l1)).drop (o2 - (o1 + l1)) = bs.drop o2 := by
    rw [List.drop_drop]; congr 1; omega
  have hD2 : (bs.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2) = bs.drop (o2 + l2) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hSplit1, hSplit2, hA1, hA2, hD1, hD2]
  exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem ptsTo_merge_two {base : BitVec 64} {bs p1 p2 : List (BitVec 8)}
    {o1 l1 o2 l2 : Nat} (hOrd : o1 + l1 ≤ o2) (hEnd : o2 + l2 ≤ bs.length)
    (hBnd : bs.length ≤ 2 ^ 64)
    (hL1 : p1.length = l1) (hL2 : p2.length = l2) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full p1 ∗
      ptsTo (base + BitVec.ofNat 64 o2) .full p2 ∗
      (ptsTo base .full (bs.take o1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((bs.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (bs.drop (o2 + l2)))) =
      ptsTo base .full (updateBytes (updateBytes bs o1 p1) o2 p2) := by
  have hU1Len : (updateBytes bs o1 p1).length = bs.length :=
    updateBytes_length (by omega)
  have hU2Len : (updateBytes (updateBytes bs o1 p1) o2 p2).length = bs.length := by
    rw [updateBytes_length (by rw [hU1Len]; omega), hU1Len]
  have hSplit := ptsTo_split_two (base := base) (bs := updateBytes (updateBytes bs o1 p1) o2 p2)
    (o1 := o1) (l1 := l1) (o2 := o2) (l2 := l2) hOrd
    (by rw [hU2Len]; exact hEnd) (by rw [hU2Len]; exact hBnd)
  have hS1 : ((updateBytes (updateBytes bs o1 p1) o2 p2).drop o1).take l1 = p1 := by
    rw [list_slice_eq_of_getElem? (ys := updateBytes bs o1 p1) fun j ha hb =>
      updateBytes_getElem?_of_disjoint (by rw [hU1Len]; omega) (Or.inl (by omega))]
    simpa [hL1] using updateBytes_slice_eq (bs := bs) (off := o1) (patch := p1) (by omega)
  have hS2 : ((updateBytes (updateBytes bs o1 p1) o2 p2).drop o2).take l2 = p2 := by
    simpa [hL2] using updateBytes_slice_eq (bs := updateBytes bs o1 p1) (off := o2) (patch := p2)
      (by rw [hU1Len]; omega)
  have hPre : (updateBytes (updateBytes bs o1 p1) o2 p2).take o1 = bs.take o1 := by
    simpa using list_slice_eq_of_getElem? (xs := updateBytes (updateBytes bs o1 p1) o2 p2)
      (ys := bs) (off := 0) (len := o1) fun j _ hb => by
        rw [updateBytes_getElem?_of_disjoint (by rw [hU1Len]; omega) (Or.inl (by omega)),
            updateBytes_getElem?_of_disjoint (by omega) (Or.inl (by omega))]
  have hMid : ((updateBytes (updateBytes bs o1 p1) o2 p2).drop (o1 + l1)).take (o2 - (o1 + l1)) =
      (bs.drop (o1 + l1)).take (o2 - (o1 + l1)) := by
    exact list_slice_eq_of_getElem? fun j ha hb => by
      rw [updateBytes_getElem?_of_disjoint (by rw [hU1Len]; omega) (Or.inl (by omega)),
          updateBytes_getElem?_of_disjoint (by omega) (Or.inr (by omega))]
  have hSuf : (updateBytes (updateBytes bs o1 p1) o2 p2).drop (o2 + l2) = bs.drop (o2 + l2) := by
    have hLenT : (updateBytes (updateBytes bs o1 p1) o2 p2).length = bs.length := by
      rw [updateBytes_length (by rw [hU1Len]; omega), hU1Len]
    have hEq := list_slice_eq_of_getElem? (xs := updateBytes (updateBytes bs o1 p1) o2 p2)
      (ys := bs) (off := o2 + l2) (len := bs.length - (o2 + l2)) fun j ha _ => by
        rw [updateBytes_getElem?_of_disjoint (by rw [hU1Len]; omega) (Or.inr (by omega)),
            updateBytes_getElem?_of_disjoint (by omega) (Or.inr (by omega))]
    have hT1 : ((updateBytes (updateBytes bs o1 p1) o2 p2).drop (o2 + l2)).take
        (bs.length - (o2 + l2)) = (updateBytes (updateBytes bs o1 p1) o2 p2).drop (o2 + l2) :=
      List.take_of_length_le (by simp [hLenT])
    have hT2 : (bs.drop (o2 + l2)).take (bs.length - (o2 + l2)) = bs.drop (o2 + l2) :=
      List.take_of_length_le (by simp)
    rw [hT1, hT2] at hEq; exact hEq
  rw [hSplit, hS1, hS2, hPre, hMid, hSuf]

private theorem val_decodeLE_encodeLE_w128 (v : BitVec 128) :
    Val.decodeLE .w128 (Val.encodeLE .w128 (.v128 v)) = .v128 v :=
  Val.decodeLE_encodeLE .w128 rfl

/-! ### Exact Byte-Tracking Symbolic Evaluator for Call-Block Chunks (`b238`, `b239`, `b269`, `b270`, `b280`) -/

private abbrev ExactWrite := Nat × MemW × SymVal

private def applyRevWrites (bases : Nat → BitVec 64) :
    List ExactWrite → List (BitVec 8) → List (BitVec 8)
  | [], bs => bs
  | (off, w, sv) :: rest, bs =>
      updateBytes (applyRevWrites bases rest bs) off (Val.encodeLE w (sv.eval bases))

private def writesInBounds (len : Nat) : List ExactWrite → Bool
  | [] => true
  | (off, w, _) :: rest => Nat.ble (off + w.bytes) len && writesInBounds len rest

private theorem applyRevWrites_length {bases : Nat → BitVec 64} {rw : List ExactWrite}
    {bs : List (BitVec 8)} (hB : writesInBounds bs.length rw = true) :
    (applyRevWrites bases rw bs).length = bs.length := by
  induction rw with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨off, w, sv⟩
      simp only [writesInBounds, Bool.and_eq_true, Nat.ble_eq] at hB
      simp only [applyRevWrites]
      rw [updateBytes_length (by rw [Val.encodeLE_length, ih hB.2]; exact hB.1), ih hB.2]

private def lookupExactLoad128 (known : List (Nat × BitVec 128)) :
    List ExactWrite → Nat → Option (BitVec 128)
  | [], off => lookupNat known off
  | (woff, w, sv) :: rest, off =>
      match w, sv with
      | .w128, .val (.v128 v) =>
          if Nat.beq woff off then some v
          else if disjointRange woff 16 off 16 then lookupExactLoad128 known rest off
          else none
      | _, _ =>
          if disjointRange woff w.bytes off 16 then lookupExactLoad128 known rest off
          else none

private def stepExactOp
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (len : Nat) (known : List (Nat × BitVec 128)) (op : Op)
    (senv : List SymVal) (rw : List ExactWrite) : Option (List SymVal × List ExactWrite) :=
  match op with
  | .pure p argVars =>
      (stepMlKemPure symMap allocaMap p (argVars.map (symEnvGet senv))).map fun sv => (sv :: senv, rw)
  | .load .w128 addrVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          if Nat.ble (off + 16) len then
            (lookupExactLoad128 known rw off).map fun v => (.val (.v128 v) :: senv, rw)
          else none
      | _ => none
  | .store w addrVar valVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          if Nat.ble (off + w.bytes) len then
            some (senv, (off, w, symEnvGet senv valVar) :: rw)
          else none
      | _ => none
  | _ => none

private def stepExactOps
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (len : Nat) (known : List (Nat × BitVec 128)) :
    List Op → List SymVal → List ExactWrite → Option (List SymVal × List ExactWrite)
  | [], senv, rw => some (senv, rw)
  | op :: rest, senv, rw =>
      match stepExactOp symMap allocaMap len known op senv rw with
      | none => none
      | some (senv', rw') =>
          MlKemV5BufSim.strictHead senv' fun senv'' =>
            stepExactOps symMap allocaMap len known rest senv'' rw'

private theorem disjointRange_iff (a la b lb : Nat) :
    disjointRange a la b lb = true ↔ a + la ≤ b ∨ b + lb ≤ a := by
  simp [disjointRange, Bool.or_eq_true, Nat.ble_eq]

private theorem lookupExactLoad128_sound
    {bases : Nat → BitVec 64} {known : List (Nat × BitVec 128)}
    {rw : List ExactWrite} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hKnown : ∀ k w, lookupNat known k = some w →
      k + 16 ≤ bs.length ∧ (bs.drop k).take 16 = Val.encodeLE .w128 (.v128 w))
    (hB : writesInBounds bs.length rw = true)
    (hLk : lookupExactLoad128 known rw off = some v) :
    ((applyRevWrites bases rw bs).drop off).take 16 = Val.encodeLE .w128 (.v128 v) := by
  induction rw with
  | nil =>
      exact (hKnown off v hLk).2
  | cons hd tl ih =>
      rcases hd with ⟨woff, w, sv⟩
      simp only [writesInBounds, Bool.and_eq_true, Nat.ble_eq] at hB
      have hTlLen : (applyRevWrites bases tl bs).length = bs.length :=
        applyRevWrites_length hB.2
      simp only [applyRevWrites]
      have hStepDisj : disjointRange woff w.bytes off 16 = true →
          lookupExactLoad128 known tl off = some v →
          ((updateBytes (applyRevWrites bases tl bs) woff (Val.encodeLE w (sv.eval bases))).drop off).take 16 =
            Val.encodeLE .w128 (.v128 v) := by
        intro hD hRest
        rw [disjointRange_iff] at hD
        rw [list_slice_eq_of_getElem? (ys := applyRevWrites bases tl bs) fun j ha hb =>
          updateBytes_getElem?_of_disjoint (by rw [Val.encodeLE_length, hTlLen]; exact hB.1)
            (by rw [Val.encodeLE_length]; omega)]
        exact ih hB.2 hRest
      cases w with
      | w128 =>
          cases sv with
          | val vv =>
              cases vv with
              | v128 v0 =>
                  simp only [lookupExactLoad128] at hLk
                  split at hLk
                  · rename_i hEq
                    have hOff : woff = off := Nat.eq_of_beq_eq_true hEq
                    cases hLk; subst hOff
                    simpa [Val.encodeLE_length, SymVal.eval] using
                      updateBytes_slice_eq (bs := applyRevWrites bases tl bs) (off := woff)
                        (patch := Val.encodeLE .w128 (.v128 v))
                        (by rw [Val.encodeLE_length, hTlLen]; exact hB.1)
                  · split at hLk
                    · rename_i hD; exact hStepDisj hD hLk
                    · cases hLk
              | _ =>
                  simp only [lookupExactLoad128] at hLk
                  split at hLk
                  · rename_i hD; exact hStepDisj hD hLk
                  · cases hLk
          | _ =>
              simp only [lookupExactLoad128] at hLk
              split at hLk
              · rename_i hD; exact hStepDisj hD hLk
              · cases hLk
      | _ =>
          simp only [lookupExactLoad128] at hLk
          split at hLk
          · rename_i hD; exact hStepDisj hD hLk
          · cases hLk

private theorem symVal_eval_ptr (bases : Nat → BitVec 64) (i off : Nat) :
    (SymVal.ptr i off).eval bases = .int .w64 (bases i + BitVec.ofNat 64 off) := by
  cases off with
  | zero => simp [SymVal.eval]
  | succ _ => rfl

private theorem arm64WpFuncM_of_stepExactOp
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {F : SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal}
    {known : List (Nat × BitVec 128)} {bs : List (BitVec 8)}
    {op : Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {rw rw' : List ExactWrite}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBase0 : bases 0 = ab 0)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hBnd : bs.length ≤ 2 ^ 64)
    (hKnown : ∀ off v, lookupNat known off = some v →
      off + 16 ≤ bs.length ∧ (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v))
    (hB : writesInBounds bs.length rw = true)
    (hStep : stepExactOp symMap allocaMap bs.length known op senv rw = some (senv', rw'))
    (hCont : writesInBounds bs.length rw' = true →
      (ptsTo (ab 0) .full (applyRevWrites bases rw' bs) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (ptsTo (ab 0) .full (applyRevWrites bases rw bs) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (.orig op :: rest)
          (senv.map (SymVal.eval bases)) regs k) := by
  have hLenCur : (applyRevWrites bases rw bs).length = bs.length := applyRevWrites_length hB
  cases op with
  | pure p argVars =>
      simp only [stepExactOp, Option.map_eq_some_iff] at hStep
      rcases hStep with ⟨sv, hP, hEq⟩
      cases hEq
      have hFast : stepMlKemOpsFast symMap allocaMap [.pure p argVars] senv [] =
          some (sv :: senv, []) := by
        simp only [stepMlKemOpsFast, MlKemV5BufSim.stepMlKemOp, hP, Option.map_some,
          MlKemV5BufSim.strictHead]
        cases sv <;> rfl
      have hW := arm64WpFuncM_of_stepMlKemOpsFast (envCtx := envCtx) (cfg := cfg) (onExit := onExit)
        (Q := Q) (Qtail := Qtail) (ops := [.pure p argVars]) (rest := rest)
        (senv := senv) (senv' := sv :: senv) (sbufs := []) (sbufs' := [])
        (bases := bases) (m := []) (F := ptsTo (ab 0) .full (applyRevWrites bases rw bs) ∗ F)
        (regs := regs) (k := k)
        (fun _ _ h => nomatch h) hSym hAlloca hFast symBufsMatch_nil
        (fun m' hM' => by
          have hm : m' = [] := symBufsMatch_nil_elim hM'
          subst hm
          refine Entails.trans ?_ (hCont hB)
          change (emp ∗ _) ⊢ _; sep_perm)
      refine Entails.trans ?_ hW
      change _ ⊢ (emp ∗ _); sep_perm
  | load w addrVar =>
      cases w with
      | w128 =>
          simp only [stepExactOp] at hStep
          cases hA : symEnvGet senv addrVar with
          | ptr i off =>
              cases i with
              | zero =>
                  simp only [hA] at hStep
                  split at hStep
                  · rename_i hBle
                    simp only [Option.map_eq_some_iff] at hStep
                    rcases hStep with ⟨v, hLk, hEq⟩
                    cases hEq
                    have hEnd : off + 16 ≤ (applyRevWrites bases rw bs).length := by
                      rw [hLenCur]; exact Nat.le_of_ble_eq_true hBle
                    have hAddr : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
                        ab 0 + BitVec.ofNat 64 off := by
                      rw [MlKemV5BufSim.envGet_map_symVal, hA, symVal_eval_ptr, hBase0]
                    refine funcm_step_load_val (A := arm64V4Arch)
                      (envCtx := envCtx) (cfg := cfg) (onExit := fun o _ => onExit o) hAddr ?_
                    have hSlice := lookupExactLoad128_sound (bases := bases) hKnown hB hLk
                    have hSplit := ptsTo_split_slice (base := ab 0)
                      (bs := applyRevWrites bases rw bs) (off := off) (len := 16) hEnd
                      (by rw [hLenCur]; exact hBnd)
                    refine Entails.trans (Q := ptsTo (ab 0 + BitVec.ofNat 64 off) .full
                        (((applyRevWrites bases rw bs).drop off).take 16) ∗
                      (ptsTo (ab 0) .full ((applyRevWrites bases rw bs).take off) ∗
                       ptsTo (ab 0 + BitVec.ofNat 64 (off + 16)) .full
                         ((applyRevWrites bases rw bs).drop (off + 16)) ∗ F)) ?_ ?_
                    · rw [hSplit]; sep_perm
                    · refine wpFuncM_load_ptsTo (A := arm64V4Arch)
                        (envCtx := envCtx) (cfg := cfg) (onExit := fun o _ => onExit o)
                        (by rw [hSlice, Val.encodeLE_length]) ?_
                      rw [hSlice, val_decodeLE_encodeLE_w128]
                      refine Entails.trans ?_ (hCont hB)
                      change (_ ∗ ptsTo _ _ _) ⊢ _
                      rw [hSplit, hSlice]; sep_perm
                  · cases hStep
              | succ _ => simp [hA] at hStep
          | _ => simp [hA] at hStep
      | _ => simp [stepExactOp] at hStep
  | store w addrVar valVar =>
      simp only [stepExactOp] at hStep
      cases hA : symEnvGet senv addrVar with
      | ptr i off =>
          cases i with
          | zero =>
              simp only [hA] at hStep
              split at hStep
              · rename_i hBle
                cases hStep
                have hLe : off + w.bytes ≤ bs.length := Nat.le_of_ble_eq_true hBle
                have hEnd : off + w.bytes ≤ (applyRevWrites bases rw bs).length := by
                  rw [hLenCur]; exact hLe
                have hAddr : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
                    ab 0 + BitVec.ofNat 64 off := by
                  rw [MlKemV5BufSim.envGet_map_symVal, hA, symVal_eval_ptr, hBase0]
                have hVal : envGet (senv.map (SymVal.eval bases)) valVar =
                    (symEnvGet senv valVar).eval bases :=
                  MlKemV5BufSim.envGet_map_symVal bases senv valVar
                refine funcm_step_store_val (A := arm64V4Arch)
                  (envCtx := envCtx) (cfg := cfg) (onExit := fun o _ => onExit o) hAddr hVal ?_
                have hSplit := ptsTo_split_slice (base := ab 0)
                  (bs := applyRevWrites bases rw bs) (off := off) (len := w.bytes) hEnd
                  (by rw [hLenCur]; exact hBnd)
                refine Entails.trans (Q := ptsTo (ab 0 + BitVec.ofNat 64 off) .full
                    (((applyRevWrites bases rw bs).drop off).take w.bytes) ∗
                  (ptsTo (ab 0) .full ((applyRevWrites bases rw bs).take off) ∗
                   ptsTo (ab 0 + BitVec.ofNat 64 (off + w.bytes)) .full
                     ((applyRevWrites bases rw bs).drop (off + w.bytes)) ∗ F)) ?_ ?_
                · rw [hSplit]; sep_perm
                · refine wpFuncM_store_full (A := arm64V4Arch)
                    (envCtx := envCtx) (cfg := cfg) (onExit := fun o _ => onExit o)
                    (by rw [List.length_take, List.length_drop]; omega) ?_
                  have hB' : writesInBounds bs.length ((off, w, symEnvGet senv valVar) :: rw) = true := by
                    simp [writesInBounds, hBle, hB]
                  refine Entails.trans ?_ (hCont hB')
                  have hMerge := ptsTo_merge_slice (base := ab 0)
                    (bs := applyRevWrites bases rw bs)
                    (patch := Val.encodeLE w ((symEnvGet senv valVar).eval bases))
                    (off := off) (len := w.bytes) hEnd (by rw [hLenCur]; exact hBnd)
                    (Val.encodeLE_length w _)
                  simp only [applyRevWrites]
                  change (_ ∗ ptsTo _ _ _) ⊢ _
                  rw [← hMerge]; sep_perm
              · cases hStep
          | succ _ => simp [hA] at hStep
      | _ => simp [hA] at hStep
  | _ => simp [stepExactOp] at hStep

private theorem arm64WpFuncM_of_stepExactOps
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → Prop}
    {Q : α → SepProp} {Qtail : List Val → SepProp} {F : SepProp}
    {bases : Nat → BitVec 64} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal}
    {known : List (Nat × BitVec 128)} {bs : List (BitVec 8)}
    {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {rw rw' : List ExactWrite}
    {regs : RegEnv} {k : List Val → RegEnv → FuncM α}
    (hBase0 : bases 0 = ab 0)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hBnd : bs.length ≤ 2 ^ 64)
    (hKnown : ∀ off v, lookupNat known off = some v →
      off + 16 ≤ bs.length ∧ (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v))
    (hB : writesInBounds bs.length rw = true)
    (hStep : stepExactOps symMap allocaMap bs.length known ops senv rw = some (senv', rw'))
    (hCont : writesInBounds bs.length rw' = true →
      (ptsTo (ab 0) .full (applyRevWrites bases rw' bs) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (ptsTo (ab 0) .full (applyRevWrites bases rw bs) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k) := by
  induction ops generalizing senv rw with
  | nil =>
      simp only [stepExactOps, Option.some.injEq, Prod.mk.injEq] at hStep
      rcases hStep with ⟨rfl, rfl⟩
      exact hCont hB
  | cons op opsRest ih =>
      simp only [stepExactOps] at hStep
      cases hOne : stepExactOp symMap allocaMap bs.length known op senv rw with
      | none => simp [hOne] at hStep
      | some p =>
          rcases p with ⟨senv1, rw1⟩
          simp only [hOne] at hStep
          have hStrict : MlKemV5BufSim.strictHead senv1
              (fun s => stepExactOps symMap allocaMap bs.length known opsRest s rw1) =
              stepExactOps symMap allocaMap bs.length known opsRest senv1 rw1 := by
            cases senv1 with
            | nil => rfl
            | cons h t => cases h <;> rfl
          rw [hStrict] at hStep
          simp only [List.map_cons, List.cons_append]
          exact arm64WpFuncM_of_stepExactOp hBase0 hSym hAlloca hBnd hKnown hB hOne
            (fun hB1 => ih hB1 hStep)

private def lookupExactWrite : List ExactWrite → Nat → MemW → Option SymVal
  | [], _, _ => none
  | (woff, w', sv) :: rest, off, w =>
      if Nat.beq woff off && Nat.beq w'.bytes w.bytes then
        if w' == w then some sv else none
      else if disjointRange woff w'.bytes off w.bytes then
        lookupExactWrite rest off w
      else none

private theorem applyRevWrites_slice_of_lookup
    {bases : Nat → BitVec 64} {rw : List ExactWrite} {bs : List (BitVec 8)}
    {off : Nat} {w : MemW} {sv : SymVal}
    (hB : writesInBounds bs.length rw = true)
    (hLk : lookupExactWrite rw off w = some sv) :
    ((applyRevWrites bases rw bs).drop off).take w.bytes = Val.encodeLE w (sv.eval bases) := by
  induction rw with
  | nil => cases hLk
  | cons hd tl ih =>
      rcases hd with ⟨woff, w', sv'⟩
      simp only [writesInBounds, Bool.and_eq_true, Nat.ble_eq] at hB
      have hTlLen : (applyRevWrites bases tl bs).length = bs.length := applyRevWrites_length hB.2
      simp only [lookupExactWrite] at hLk
      split at hLk
      · rename_i hEq
        split at hLk
        · rename_i hWEq
          cases hLk
          have hOff : woff = off := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp hEq).1
          have hW : w' = w := beq_iff_eq.mp hWEq
          subst hOff; subst hW
          simp only [applyRevWrites]
          simpa [Val.encodeLE_length] using
            updateBytes_slice_eq (bs := applyRevWrites bases tl bs) (off := woff)
              (patch := Val.encodeLE w' (sv.eval bases))
              (by rw [Val.encodeLE_length, hTlLen]; exact hB.1)
        · cases hLk
      · split at hLk
        · rename_i hD
          rw [disjointRange_iff] at hD
          simp only [applyRevWrites]
          rw [list_slice_eq_of_getElem? (ys := applyRevWrites bases tl bs) fun j ha hb =>
            updateBytes_getElem?_of_disjoint (by rw [Val.encodeLE_length, hTlLen]; exact hB.1)
              (by rw [Val.encodeLE_length]; omega)]
          exact ih hB.2 hLk
        · cases hLk

private def writesDisjointFrom : List ExactWrite → Nat → Nat → Bool
  | [], _, _ => true
  | (woff, w, _) :: rest, off, len =>
      disjointRange woff w.bytes off len && writesDisjointFrom rest off len

private theorem applyRevWrites_slice_of_disjoint
    {bases : Nat → BitVec 64} {rw : List ExactWrite} {bs : List (BitVec 8)}
    {off len : Nat}
    (hB : writesInBounds bs.length rw = true)
    (hD : writesDisjointFrom rw off len = true) :
    ((applyRevWrites bases rw bs).drop off).take len = (bs.drop off).take len := by
  induction rw with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨woff, w, sv⟩
      simp only [writesInBounds, writesDisjointFrom, Bool.and_eq_true, Nat.ble_eq,
        disjointRange_iff] at hB hD
      have hTlLen : (applyRevWrites bases tl bs).length = bs.length := applyRevWrites_length hB.2
      simp only [applyRevWrites]
      rw [list_slice_eq_of_getElem? (ys := applyRevWrites bases tl bs) fun j ha hb =>
        updateBytes_getElem?_of_disjoint (by rw [Val.encodeLE_length, hTlLen]; exact hB.1)
          (by rw [Val.encodeLE_length]; omega)]
      exact ih hB.2 hD.2

private def inAnyRange (lo hi : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (a, b) :: rest => (Nat.ble a lo && Nat.ble hi b) || inAnyRange lo hi rest

private def writesContainedIn (ranges : List (Nat × Nat)) : List ExactWrite → Bool
  | [] => true
  | (woff, w, _) :: rest => inAnyRange woff (woff + w.bytes) ranges && writesContainedIn ranges rest

private theorem inAnyRange_disjoint {lo hi idx : Nat} {ranges : List (Nat × Nat)}
    (hIn : inAnyRange lo hi ranges = true)
    (hOut : ∀ r ∈ ranges, idx < r.1 ∨ r.2 ≤ idx) :
    idx < lo ∨ hi ≤ idx := by
  induction ranges with
  | nil => simp [inAnyRange] at hIn
  | cons r tl ih =>
      simp only [inAnyRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hIn
      rcases hIn with ⟨h1, h2⟩ | hTail
      · have hr := hOut r (List.Mem.head tl)
        omega
      · exact ih hTail (fun r' hr' => hOut r' (List.Mem.tail r hr'))

private theorem applyRevWrites_getElem?_outside
    {bases : Nat → BitVec 64} {rw : List ExactWrite} {bs : List (BitVec 8)}
    {ranges : List (Nat × Nat)} {idx : Nat}
    (hB : writesInBounds bs.length rw = true)
    (hC : writesContainedIn ranges rw = true)
    (hOut : ∀ r ∈ ranges, idx < r.1 ∨ r.2 ≤ idx) :
    (applyRevWrites bases rw bs)[idx]? = bs[idx]? := by
  induction rw with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨woff, w, sv⟩
      simp only [writesInBounds, writesContainedIn, Bool.and_eq_true, Nat.ble_eq] at hB hC
      have hTlLen : (applyRevWrites bases tl bs).length = bs.length := applyRevWrites_length hB.2
      have hDisj := inAnyRange_disjoint hC.1 hOut
      simp only [applyRevWrites]
      rw [updateBytes_getElem?_of_disjoint (by rw [Val.encodeLE_length, hTlLen]; exact hB.1)
        (by rw [Val.encodeLE_length]; exact hDisj)]
      exact ih hB.2 hC.2

private theorem word128OfBytesLE_drop_take16 (bs : List (BitVec 8)) (off : Nat) :
    word128OfBytesLE ((bs.drop off).take 16) 0 = word128OfBytesLE bs off :=
  (Decaps768Defs.word128OfBytesLE_eq_slice16 bs off).symm

private theorem val_encodeLE_w128_chunk {bs : List (BitVec 8)} {off : Nat}
    (hEnd : off + 16 ≤ bs.length) :
    Val.encodeLE .w128 (.v128 (word128OfBytesLE bs off)) = (bs.drop off).take 16 := by
  have hLen : ((bs.drop off).take 16).length = 16 := by
    rw [List.length_take, List.length_drop]; omega
  have hDec : Val.decodeLE .w128 ((bs.drop off).take 16) = .v128 (word128OfBytesLE bs off) := by
    change Val.v128 (word128OfBytesLE ((bs.drop off).take 16) 0) = _
    rw [word128OfBytesLE_drop_take16]
  rw [← hDec]
  exact Val.encodeLE_decodeLE .w128 hLen

private theorem coins_split32 {coins : List (BitVec 8)} (hCoins : coins.length = 32) :
    Val.encodeLE .w128 (.v128 (word128OfBytesLE coins 0)) ++
      Val.encodeLE .w128 (.v128 (word128OfBytesLE coins 16)) = coins := by
  rw [val_encodeLE_w128_chunk (by omega), val_encodeLE_w128_chunk (by omega),
    slice_append_eq (by omega)]
  simp [hCoins]

/-! ### External Call-Stepping Wrappers (`memcpy`, `memset`, `keccak2`) -/

private theorem addr_add_le {base : BitVec 64} {n off len : Nat}
    (hAb : base.toNat + n ≤ 2 ^ 64) (hEnd : off + len ≤ n) (hPos : 0 < len) :
    (base + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hOffLt : off < 2 ^ 64 := by omega
  have hOff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hOffLt
  have hAddLt : base.toNat + off < 2 ^ 64 := by omega
  have hAdd : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, hOff]; exact Nat.mod_eq_of_lt hAddLt
  omega

private theorem step_memcpy_10272
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {α : Type} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {stack atSlice : List (BitVec 8)} {k : List Val → FuncM α}
    (hMemcpy : KyberDecReencMemcpy10272Ok envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hAt : (stack.drop 14560).take 10272 = atSlice)
    (hCont : ∀ rv : Val,
      (ptsTo (ab 0) .full (updateBytes stack 4288 atSlice) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 2 1 [.int .w64 (ab 0 + 4288#64), .int .w64 (ab 0 + 14560#64), .int .w64 10272#64] k) := by
  have hAtLen : atSlice.length = 10272 := by rw [← hAt, List.length_take, List.length_drop, hLen]; omega
  have hDstLen : ((stack.drop 4288).take 10272).length = 10272 := by
    rw [List.length_take, List.length_drop, hLen]; omega
  obtain ⟨spec, hCall, hPre, hPost⟩ := hMemcpy ((stack.drop 4288).take 10272) atSlice hDstLen hAtLen
  have hSplit := ptsTo_split_two (base := ab 0) (bs := stack)
    (o1 := 4288) (l1 := 10272) (o2 := 14560) (l2 := 10272) (by omega) (by omega) (by omega)
  refine arm64WpFuncM_call (envCtx := envCtx) (cfg := cfg) (onExit := onExit) spec hCall
    (F := (ptsTo (ab 0) .full (stack.take 4288) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 10272)) .full ((stack.drop (4288 + 10272)).take (14560 - (4288 + 10272))) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (14560 + 10272)) .full (stack.drop (14560 + 10272))) ∗ F) ?_ ?_
  · rw [hSplit, hAt]
    sep_frame
    exact hPre (ab 0 + 4288#64) (ab 0 + 14560#64)
      (addr_add_le hAb (by omega) (by omega)) (addr_add_le hAb (by omega) (by omega))
  · intro rets
    sep_apply (hPost (ab 0 + 4288#64) (ab 0 + 14560#64) rets)
    refine Entails.trans (Q := ⌜∃ rv, rets = [rv]⌝ ∗
      (ptsTo (ab 0 + 4288#64) .full atSlice ∗ ptsTo (ab 0 + 14560#64) .full atSlice ∗
        (ptsTo (ab 0) .full (stack.take 4288) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (4288 + 10272)) .full ((stack.drop (4288 + 10272)).take (14560 - (4288 + 10272))) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 (14560 + 10272)) .full (stack.drop (14560 + 10272))) ∗ F))
      (by sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    have hMerge := ptsTo_merge_two (base := ab 0) (bs := stack) (p1 := atSlice) (p2 := atSlice)
      (o1 := 4288) (l1 := 10272) (o2 := 14560) (l2 := 10272) (by omega) (by omega) (by omega)
      hAtLen hAtLen
    have hEq2 : updateBytes (updateBytes stack 4288 atSlice) 14560 atSlice =
        updateBytes stack 4288 atSlice := by
      have hU1Len : (updateBytes stack 4288 atSlice).length = 34800 :=
        by rw [updateBytes_length (by omega), hLen]
      apply List.ext_getElem?
      intro j
      by_cases hj : 14560 ≤ j ∧ j < 14560 + 10272
      · have hSl := updateBytes_slice_eq (bs := updateBytes stack 4288 atSlice) (off := 14560)
          (patch := atSlice) (by rw [hU1Len, hAtLen]; omega)
        have hSl2 : ((updateBytes stack 4288 atSlice).drop 14560).take 10272 = atSlice := by
          rw [list_slice_eq_of_getElem? (ys := stack) fun i ha hb =>
            updateBytes_getElem?_of_disjoint (by rw [hLen, hAtLen]; omega) (Or.inr (by omega)), hAt]
        have hK : (j - 14560) < 10272 := by omega
        have hL := congrArg (·[j - 14560]?) hSl
        have hR := congrArg (·[j - 14560]?) hSl2
        simp only [hAtLen, List.getElem?_take, List.getElem?_drop, ite_eq_left hK] at hL hR
        rw [show 14560 + (j - 14560) = j by omega] at hL hR
        rw [hL, ← hR]
      · exact updateBytes_getElem?_of_disjoint (by rw [hU1Len, hAtLen]; omega) (by rw [hAtLen]; omega)
    rw [hEq2] at hMerge
    refine Entails.trans ?_ (hCont rv)
    rw [← hMerge]; sep_perm

private theorem step_memset_1568
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {α : Type} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {stack : List (BitVec 8)} {off : Nat} {k : List Val → FuncM α}
    (hMemset : KyberDecReencMemset1568Ok envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hEnd : off + 1568 ≤ 34800)
    (hCont : ∀ rv : Val,
      (ptsTo (ab 0) .full (updateBytes stack off (List.replicate 1568 0#8)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 0 1 [.int .w64 (ab 0 + BitVec.ofNat 64 off), .int .w64 0#64, .int .w64 1568#64] k) := by
  have hOldLen : ((stack.drop off).take 1568).length = 1568 := by
    rw [List.length_take, List.length_drop, hLen]; omega
  obtain ⟨spec, hCall, hPre, hPost⟩ := hMemset ((stack.drop off).take 1568) hOldLen
  have hSplit := ptsTo_split_slice (base := ab 0) (bs := stack) (off := off) (len := 1568)
    (by omega) (by omega)
  refine arm64WpFuncM_call (envCtx := envCtx) (cfg := cfg) (onExit := onExit) spec hCall
    (F := (ptsTo (ab 0) .full (stack.take off) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (off + 1568)) .full (stack.drop (off + 1568))) ∗ F) ?_ ?_
  · rw [hSplit]; sep_frame
    exact hPre (ab 0 + BitVec.ofNat 64 off) (addr_add_le hAb hEnd (by omega))
  · intro rets
    sep_apply (hPost (ab 0 + BitVec.ofNat 64 off) rets)
    refine Entails.trans (Q := ⌜∃ rv, rets = [rv]⌝ ∗
      (ptsTo (ab 0) .full (stack.take off) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 off) .full (List.replicate 1568 0#8) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (off + 1568)) .full (stack.drop (off + 1568))) ∗ F)
      (by sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    rw [ptsTo_merge_slice (by omega) (by omega) (List.length_replicate)]
    exact hCont rv

private theorem step_memset_2048
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {α : Type} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {stack : List (BitVec 8)} {off : Nat} {k : List Val → FuncM α}
    (hMemset : KyberDecReencMemset2048Ok envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hEnd : off + 2048 ≤ 34800)
    (hCont : ∀ rv : Val,
      (ptsTo (ab 0) .full (updateBytes stack off (List.replicate 2048 0#8)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 0 1 [.int .w64 (ab 0 + BitVec.ofNat 64 off), .int .w64 0#64, .int .w64 2048#64] k) := by
  have hOldLen : ((stack.drop off).take 2048).length = 2048 := by
    rw [List.length_take, List.length_drop, hLen]; omega
  obtain ⟨spec, hCall, hPre, hPost⟩ := hMemset ((stack.drop off).take 2048) hOldLen
  have hSplit := ptsTo_split_slice (base := ab 0) (bs := stack) (off := off) (len := 2048)
    (by omega) (by omega)
  refine arm64WpFuncM_call (envCtx := envCtx) (cfg := cfg) (onExit := onExit) spec hCall
    (F := (ptsTo (ab 0) .full (stack.take off) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (off + 2048)) .full (stack.drop (off + 2048))) ∗ F) ?_ ?_
  · rw [hSplit]; sep_frame
    exact hPre (ab 0 + BitVec.ofNat 64 off) (addr_add_le hAb hEnd (by omega))
  · intro rets
    sep_apply (hPost (ab 0 + BitVec.ofNat 64 off) rets)
    refine Entails.trans (Q := ⌜∃ rv, rets = [rv]⌝ ∗
      (ptsTo (ab 0) .full (stack.take off) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 off) .full (List.replicate 2048 0#8) ∗
       ptsTo (ab 0 + BitVec.ofNat 64 (off + 2048)) .full (stack.drop (off + 2048))) ∗ F)
      (by sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    rw [ptsTo_merge_slice (by omega) (by omega) (List.length_replicate)]
    exact hCont rv

/-! ### Generic Sorted Multi-Segment `ptsTo` Splitter (for Keccak & `BufMem` Framing) -/

private def segsSorted (cur maxLen : Nat) : List (Nat × Nat) → Bool
  | [] => Nat.ble cur maxLen
  | (o, l) :: rest => Nat.ble cur o && Nat.ble (o + l) maxLen && segsSorted (o + l) maxLen rest

private def ptsToSegs (base : BitVec 64) (bs : List (BitVec 8)) : List (Nat × Nat) → SepProp
  | [] => emp
  | (o, l) :: rest =>
      ptsTo (base + BitVec.ofNat 64 o) .full ((bs.drop o).take l) ∗ ptsToSegs base bs rest

private def ptsToGaps (base : BitVec 64) (bs : List (BitVec 8)) (cur : Nat) :
    List (Nat × Nat) → SepProp
  | [] => ptsTo (base + BitVec.ofNat 64 cur) .full (bs.drop cur)
  | (o, l) :: rest =>
      ptsTo (base + BitVec.ofNat 64 cur) .full ((bs.drop cur).take (o - cur)) ∗
      ptsToGaps base bs (o + l) rest

private theorem ptsTo_split_segs_aux (base : BitVec 64) (bs : List (BitVec 8))
    (hBnd : bs.length ≤ 2 ^ 64) :
    ∀ (segs : List (Nat × Nat)) (cur : Nat),
      segsSorted cur bs.length segs = true →
      ptsTo (base + BitVec.ofNat 64 cur) .full (bs.drop cur) =
        (ptsToSegs base bs segs ∗ ptsToGaps base bs cur segs)
  | [], cur, _ => by
      simp only [ptsToSegs, ptsToGaps]
      exact Entails.antisymm (by sep_perm) (by sep_perm)
  | (o, l) :: rest, cur, hS => by
      simp only [segsSorted, Bool.and_eq_true, Nat.ble_eq] at hS
      rcases hS with ⟨⟨hCurO, hEnd⟩, hRest⟩
      have hDropLen : (bs.drop cur).length = bs.length - cur := List.length_drop
      have hSp := ptsTo_split_slice (base := base + BitVec.ofNat 64 cur)
        (bs := bs.drop cur) (off := o - cur) (len := l)
        (by rw [hDropLen]; omega) (by rw [hDropLen]; omega)
      have hA1 : base + BitVec.ofNat 64 cur + BitVec.ofNat 64 (o - cur) =
          base + BitVec.ofNat 64 o := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1; omega
      have hA2 : base + BitVec.ofNat 64 cur + BitVec.ofNat 64 (o - cur + l) =
          base + BitVec.ofNat 64 (o + l) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1; congr 1; omega
      have hD1 : (bs.drop cur).drop (o - cur) = bs.drop o := by
        rw [List.drop_drop]; congr 1; omega
      have hD2 : (bs.drop cur).drop (o - cur + l) = bs.drop (o + l) := by
        rw [List.drop_drop]; congr 1; omega
      rw [hSp, hA1, hA2, hD1, hD2, ptsTo_split_segs_aux base bs hBnd rest (o + l) hRest]
      simp only [ptsToSegs, ptsToGaps]
      exact Entails.antisymm (by sep_perm) (by sep_perm)

private theorem ptsTo_split_segs (base : BitVec 64) (bs : List (BitVec 8))
    (segs : List (Nat × Nat)) (hBnd : bs.length ≤ 2 ^ 64)
    (hS : segsSorted 0 bs.length segs = true) :
    ptsTo base .full bs = (ptsToSegs base bs segs ∗ ptsToGaps base bs 0 segs) := by
  have h := ptsTo_split_segs_aux base bs hBnd segs 0 hS
  simpa using h

private theorem segsSorted_mem_le {maxLen : Nat} :
    ∀ (segs : List (Nat × Nat)) (cur : Nat),
      segsSorted cur maxLen segs = true →
      ∀ s ∈ segs, cur ≤ s.1
  | [], _, _, _, h => nomatch h
  | (o, l) :: rest, cur, hS, s, hs => by
      simp only [segsSorted, Bool.and_eq_true, Nat.ble_eq] at hS
      cases hs with
      | head => exact hS.1.1
      | tail _ hm =>
          have hSub := segsSorted_mem_le rest (o + l) hS.2 s hm
          omega

private theorem ptsToGaps_eq_of_outside (base : BitVec 64) {xs ys : List (BitVec 8)}
    (hLen : xs.length = ys.length) :
    ∀ (segs : List (Nat × Nat)) (cur : Nat),
      segsSorted cur xs.length segs = true →
      (∀ idx, cur ≤ idx → idx < xs.length →
        (∀ s ∈ segs, idx < s.1 ∨ s.1 + s.2 ≤ idx) → xs[idx]? = ys[idx]?) →
      ptsToGaps base xs cur segs = ptsToGaps base ys cur segs
  | [], cur, _, hOut => by
      simp only [ptsToGaps]
      congr 1
      have hEq := list_slice_eq_of_getElem? (xs := xs) (ys := ys)
        (off := cur) (len := xs.length - cur) fun j ha hb =>
          hOut j ha (by omega) (fun _ h => nomatch h)
      have hT1 : (xs.drop cur).take (xs.length - cur) = xs.drop cur :=
        List.take_of_length_le (by simp)
      have hT2 : (ys.drop cur).take (xs.length - cur) = ys.drop cur :=
        List.take_of_length_le (by simp [hLen])
      rw [hT1, hT2] at hEq; exact hEq
  | (o, l) :: rest, cur, hS, hOut => by
      simp only [segsSorted, Bool.and_eq_true, Nat.ble_eq] at hS
      rcases hS with ⟨⟨hCurO, hEnd⟩, hRest⟩
      simp only [ptsToGaps]
      have hSeg : (xs.drop cur).take (o - cur) = (ys.drop cur).take (o - cur) :=
        list_slice_eq_of_getElem? fun j ha hb =>
          hOut j ha (by omega) fun s hs => by
            cases hs with
            | head => exact Or.inl (by omega)
            | tail _ hMem =>
                have hLe := segsSorted_mem_le rest (o + l) hRest s hMem
                exact Or.inl (by omega)
      rw [hSeg, ptsToGaps_eq_of_outside base hLen rest (o + l) hRest fun j ha hb hDisj =>
        hOut j (by omega) hb fun s hs => by
          cases hs with
          | head => exact Or.inr ha
          | tail _ hm => exact hDisj s hm]

private theorem step_keccak2_distinct
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {α : Type} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {stack msg0 msg1 : List (BitVec 8)}
    {descOff p0Off p1Off out0Off out1Off : Nat} {segs : List (Nat × Nat)}
    {k : List Val → FuncM α}
    (hKeccak : KyberDecReencKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hM0Len : msg0.length = 33) (hM1Len : msg1.length = 33)
    (hDesc : (stack.drop descOff).take 32 =
      leBytes64 (ab 0 + BitVec.ofNat 64 p0Off) ++ leBytes64 33#64 ++
      leBytes64 (ab 0 + BitVec.ofNat 64 p1Off) ++ leBytes64 33#64)
    (hP0 : (stack.drop p0Off).take 33 = msg0)
    (hP1 : (stack.drop p1Off).take 33 = msg1)
    (hSorted : segsSorted 0 34800 segs = true)
    (hPerm : List.Perm segs [(descOff, 32), (p0Off, 33), (p1Off, 33), (out0Off, 128), (out1Off, 128)])
    (hOutBounds : out0Off + 128 ≤ 34800 ∧ out1Off + 128 ≤ 34800 ∧
      descOff + 32 ≤ 34800 ∧ p0Off + 33 ≤ 34800 ∧ p1Off + 33 ≤ 34800)
    (hDisjOut : out0Off + 128 ≤ out1Off ∨ out1Off + 128 ≤ out0Off)
    (hDisjDesc0 : descOff + 32 ≤ out0Off ∨ out0Off + 128 ≤ descOff)
    (hDisjDesc1 : descOff + 32 ≤ out1Off ∨ out1Off + 128 ≤ descOff)
    (hDisjP00 : p0Off + 33 ≤ out0Off ∨ out0Off + 128 ≤ p0Off)
    (hDisjP01 : p0Off + 33 ≤ out1Off ∨ out1Off + 128 ≤ p0Off)
    (hDisjP10 : p1Off + 33 ≤ out0Off ∨ out0Off + 128 ≤ p1Off)
    (hDisjP11 : p1Off + 33 ≤ out1Off ∨ out1Off + 128 ≤ p1Off)
    (hCont : ∀ rv : Val,
      (ptsTo (ab 0) .full
        (updateBytes (updateBytes stack out0Off (shake256List 128 msg0)) out1Off
          (shake256List 128 msg1)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 16 3 [.int .w64 (ab 0 + BitVec.ofNat 64 descOff),
          .int .w64 (ab 0 + BitVec.ofNat 64 out0Off), .int .w64 128#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 out1Off), .int .w64 128#64] k) := by
  have hPtsPerm : ∀ xs : List (BitVec 8),
      ptsToSegs (ab 0) xs segs =
        (ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full ((xs.drop descOff).take 32) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 p0Off) .full ((xs.drop p0Off).take 33) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 p1Off) .full ((xs.drop p1Off).take 33) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full ((xs.drop out0Off).take 128) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full ((xs.drop out1Off).take 128)) := by
    intro xs
    have hGen : ∀ {l1 l2 : List (Nat × Nat)}, List.Perm l1 l2 →
        ptsToSegs (ab 0) xs l1 = ptsToSegs (ab 0) xs l2 := by
      intro l1 l2 hp
      induction hp with
      | nil => rfl
      | cons x _ ih => simp only [ptsToSegs, ih]
      | swap x y l =>
          simp only [ptsToSegs]
          exact Entails.antisymm (by sep_perm) (by sep_perm)
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    rw [hGen hPerm]
    simp only [ptsToSegs]
    exact Entails.antisymm (by sep_perm) (by sep_perm)
  have hO0Len : ((stack.drop out0Off).take 128).length = 128 := by
    rw [List.length_take, List.length_drop, hLen]; omega
  have hO1Len : ((stack.drop out1Off).take 128).length = 128 := by
    rw [List.length_take, List.length_drop, hLen]; omega
  obtain ⟨spec, hCall, hPre, hPost⟩ := hKeccak .full .full
    (ab 0 + BitVec.ofNat 64 p0Off) (ab 0 + BitVec.ofNat 64 p1Off)
    msg0 msg1 ((stack.drop out0Off).take 128) ((stack.drop out1Off).take 128)
    hM0Len hM1Len hO0Len hO1Len
    (addr_add_le hAb hOutBounds.2.2.2.1 (by omega))
    (addr_add_le hAb hOutBounds.2.2.2.2 (by omega))
  have hSplit := ptsTo_split_segs (ab 0) stack segs (by omega) (by rw [hLen]; exact hSorted)
  refine arm64WpFuncM_call (envCtx := envCtx) (cfg := cfg) (onExit := onExit) spec hCall
    (F := ptsToGaps (ab 0) stack 0 segs ∗ F) ?_ ?_
  · rw [hSplit, hPtsPerm stack, hDesc, hP0, hP1]
    sep_frame
    exact hPre (ab 0 + BitVec.ofNat 64 descOff) (ab 0 + BitVec.ofNat 64 out0Off)
      (ab 0 + BitVec.ofNat 64 out1Off)
      (addr_add_le hAb hOutBounds.2.2.1 (by omega))
      (addr_add_le hAb hOutBounds.1 (by omega))
      (addr_add_le hAb hOutBounds.2.1 (by omega))
  · intro rets
    sep_apply (hPost (ab 0 + BitVec.ofNat 64 descOff) (ab 0 + BitVec.ofNat 64 out0Off)
      (ab 0 + BitVec.ofNat 64 out1Off) rets)
    refine Entails.trans (Q := ⌜∃ rv, rets = [rv]⌝ ∗
      ((ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full
          (leBytes64 (ab 0 + BitVec.ofNat 64 p0Off) ++ leBytes64 33#64 ++
           leBytes64 (ab 0 + BitVec.ofNat 64 p1Off) ++ leBytes64 33#64) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 p0Off) .full msg0 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 p1Off) .full msg1 ∗
        ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full (shake256List 128 msg0) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full (shake256List 128 msg1)) ∗
       ptsToGaps (ab 0) stack 0 segs ∗ F)) (by sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    let s1 := updateBytes stack out0Off (shake256List 128 msg0)
    let s2 := updateBytes s1 out1Off (shake256List 128 msg1)
    have hS0Len : (shake256List 128 msg0).length = 128 := shake256List_length 128 msg0
    have hS1Len : (shake256List 128 msg1).length = 128 := shake256List_length 128 msg1
    have hLen1 : s1.length = 34800 := by
      dsimp only [s1]; rw [updateBytes_length (by rw [hLen, hS0Len]; exact hOutBounds.1), hLen]
    have hLen2 : s2.length = 34800 := by
      dsimp only [s2]; rw [updateBytes_length (by rw [hLen1, hS1Len]; exact hOutBounds.2.1), hLen1]
    have hSplit2 := ptsTo_split_segs (ab 0) s2 segs (by omega) (by rw [hLen2]; exact hSorted)
    have hGaps : ptsToGaps (ab 0) s2 0 segs = ptsToGaps (ab 0) stack 0 segs := by
      refine ptsToGaps_eq_of_outside (ab 0) (by omega) segs 0 (by rw [hLen2]; exact hSorted) ?_
      intro idx _ _ hOut
      have hOut0 : idx < out0Off ∨ out0Off + 128 ≤ idx :=
        hOut (out0Off, 128) (hPerm.symm.subset (by simp))
      have hOut1 : idx < out1Off ∨ out1Off + 128 ≤ idx :=
        hOut (out1Off, 128) (hPerm.symm.subset (by simp))
      dsimp only [s2, s1]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLen1, hS1Len]; exact hOutBounds.2.1) (by rw [hS1Len]; exact hOut1),
          updateBytes_getElem?_of_disjoint (by rw [hLen, hS0Len]; exact hOutBounds.1) (by rw [hS0Len]; exact hOut0)]
    have hS2Desc : (s2.drop descOff).take 32 =
        leBytes64 (ab 0 + BitVec.ofNat 64 p0Off) ++ leBytes64 33#64 ++
        leBytes64 (ab 0 + BitVec.ofNat 64 p1Off) ++ leBytes64 33#64 := by
      rw [← hDesc]
      refine list_slice_eq_of_getElem? fun j ha hb => ?_
      dsimp only [s2, s1]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLen1, hS1Len]; exact hOutBounds.2.1) (by rw [hS1Len]; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLen, hS0Len]; exact hOutBounds.1) (by rw [hS0Len]; omega)]
    have hS2P0 : (s2.drop p0Off).take 33 = msg0 := by
      rw [← hP0]
      refine list_slice_eq_of_getElem? fun j ha hb => ?_
      dsimp only [s2, s1]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLen1, hS1Len]; exact hOutBounds.2.1) (by rw [hS1Len]; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLen, hS0Len]; exact hOutBounds.1) (by rw [hS0Len]; omega)]
    have hS2P1 : (s2.drop p1Off).take 33 = msg1 := by
      rw [← hP1]
      refine list_slice_eq_of_getElem? fun j ha hb => ?_
      dsimp only [s2, s1]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLen1, hS1Len]; exact hOutBounds.2.1) (by rw [hS1Len]; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLen, hS0Len]; exact hOutBounds.1) (by rw [hS0Len]; omega)]
    have hS2O0 : (s2.drop out0Off).take 128 = shake256List 128 msg0 := by
      rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb =>
        updateBytes_getElem?_of_disjoint (by rw [hLen1, hS1Len]; exact hOutBounds.2.1) (by rw [hS1Len]; omega)]
      simpa [hS0Len] using updateBytes_slice_eq (bs := stack) (off := out0Off)
        (patch := shake256List 128 msg0) (by rw [hLen, hS0Len]; exact hOutBounds.1)
    have hS2O1 : (s2.drop out1Off).take 128 = shake256List 128 msg1 := by
      simpa [hS1Len] using updateBytes_slice_eq (bs := s1) (off := out1Off)
        (patch := shake256List 128 msg1) (by rw [hLen1, hS1Len]; exact hOutBounds.2.1)
    refine Entails.trans ?_ (hCont rv)
    rw [hSplit2, hPtsPerm s2, hGaps, hS2Desc, hS2P0, hS2P1, hS2O0, hS2O1]
    sep_perm

private theorem step_keccak2_aliased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {α : Type} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {stack msg : List (BitVec 8)}
    {descOff pOff out0Off out1Off : Nat} {segs : List (Nat × Nat)}
    {k : List Val → FuncM α}
    (hKeccak : KyberDecReencKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hMLen : msg.length = 33)
    (hDesc : (stack.drop descOff).take 32 =
      leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64 ++
      leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64)
    (hP : (stack.drop pOff).take 33 = msg)
    (hSorted : segsSorted 0 34800 segs = true)
    (hPerm : List.Perm segs [(descOff, 32), (pOff, 33), (out0Off, 128), (out1Off, 128)])
    (hOutBounds : out0Off + 128 ≤ 34800 ∧ out1Off + 128 ≤ 34800 ∧
      descOff + 32 ≤ 34800 ∧ pOff + 33 ≤ 34800)
    (hDisjOut : out0Off + 128 ≤ out1Off ∨ out1Off + 128 ≤ out0Off)
    (hDisjDesc0 : descOff + 32 ≤ out0Off ∨ out0Off + 128 ≤ descOff)
    (hDisjDesc1 : descOff + 32 ≤ out1Off ∨ out1Off + 128 ≤ descOff)
    (hDisjP0 : pOff + 33 ≤ out0Off ∨ out0Off + 128 ≤ pOff)
    (hDisjP1 : pOff + 33 ≤ out1Off ∨ out1Off + 128 ≤ pOff)
    (hCont : ∀ rv : Val,
      (ptsTo (ab 0) .full
        (updateBytes (updateBytes stack out0Off (shake256List 128 msg)) out1Off
          (shake256List 128 msg)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 16 3 [.int .w64 (ab 0 + BitVec.ofNat 64 descOff),
          .int .w64 (ab 0 + BitVec.ofNat 64 out0Off), .int .w64 128#64,
          .int .w64 (ab 0 + BitVec.ofNat 64 out1Off), .int .w64 128#64] k) := by
  have hPtsPerm : ∀ xs : List (BitVec 8),
      ptsToSegs (ab 0) xs segs =
        (ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full ((xs.drop descOff).take 32) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 pOff) .full ((xs.drop pOff).take 33) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full ((xs.drop out0Off).take 128) ∗
         ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full ((xs.drop out1Off).take 128)) := by
    intro xs
    have hGen : ∀ {l1 l2 : List (Nat × Nat)}, List.Perm l1 l2 →
        ptsToSegs (ab 0) xs l1 = ptsToSegs (ab 0) xs l2 := by
      intro l1 l2 hp
      induction hp with
      | nil => rfl
      | cons x _ ih => simp only [ptsToSegs, ih]
      | swap x y l =>
          simp only [ptsToSegs]
          exact Entails.antisymm (by sep_perm) (by sep_perm)
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    rw [hGen hPerm]
    simp only [ptsToSegs]
    exact Entails.antisymm (by sep_perm) (by sep_perm)
  have hO0Len : ((stack.drop out0Off).take 128).length = 128 := by
    rw [List.length_take, List.length_drop, hLen]; omega
  have hO1Len : ((stack.drop out1Off).take 128).length = 128 := by
    rw [List.length_take, List.length_drop, hLen]; omega
  obtain ⟨spec, hCall, hPre, hPost⟩ := hKeccak (.own Qp.full.div2) (.own Qp.full.div2)
    (ab 0 + BitVec.ofNat 64 pOff) (ab 0 + BitVec.ofNat 64 pOff)
    msg msg ((stack.drop out0Off).take 128) ((stack.drop out1Off).take 128)
    hMLen hMLen hO0Len hO1Len
    (addr_add_le hAb hOutBounds.2.2.2 (by omega))
    (addr_add_le hAb hOutBounds.2.2.2 (by omega))
  have hSplit := ptsTo_split_segs (ab 0) stack segs (by omega) (by rw [hLen]; exact hSorted)
  have hHalve : ptsTo (ab 0 + BitVec.ofNat 64 pOff) .full msg =
      (ptsTo (ab 0 + BitVec.ofNat 64 pOff) (.own Qp.full.div2) msg ∗
       ptsTo (ab 0 + BitVec.ofNat 64 pOff) (.own Qp.full.div2) msg) :=
    ptsTo_halve (addr := ab 0 + BitVec.ofNat 64 pOff) (q := Qp.full) (bs := msg)
  refine arm64WpFuncM_call (envCtx := envCtx) (cfg := cfg) (onExit := onExit) spec hCall
    (F := ptsToGaps (ab 0) stack 0 segs ∗ F) ?_ ?_
  · rw [hSplit, hPtsPerm stack, hDesc, hP, hHalve]
    sep_frame
    exact hPre (ab 0 + BitVec.ofNat 64 descOff) (ab 0 + BitVec.ofNat 64 out0Off)
      (ab 0 + BitVec.ofNat 64 out1Off)
      (addr_add_le hAb hOutBounds.2.2.1 (by omega))
      (addr_add_le hAb hOutBounds.1 (by omega))
      (addr_add_le hAb hOutBounds.2.1 (by omega))
  · intro rets
    sep_apply (hPost (ab 0 + BitVec.ofNat 64 descOff) (ab 0 + BitVec.ofNat 64 out0Off)
      (ab 0 + BitVec.ofNat 64 out1Off) rets)
    refine Entails.trans (Q := ⌜∃ rv, rets = [rv]⌝ ∗
      ((ptsTo (ab 0 + BitVec.ofNat 64 descOff) .full
          (leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64 ++
           leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64) ∗
        (ptsTo (ab 0 + BitVec.ofNat 64 pOff) (.own Qp.full.div2) msg ∗
         ptsTo (ab 0 + BitVec.ofNat 64 pOff) (.own Qp.full.div2) msg) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 out0Off) .full (shake256List 128 msg) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 out1Off) .full (shake256List 128 msg)) ∗
       ptsToGaps (ab 0) stack 0 segs ∗ F)) (by sep_perm) ?_
    refine AtomSep.pure_sepConj_elim_left fun ⟨rv, hRets⟩ => ?_
    subst hRets
    rw [← hHalve]
    let s1 := updateBytes stack out0Off (shake256List 128 msg)
    let s2 := updateBytes s1 out1Off (shake256List 128 msg)
    have hSLen : (shake256List 128 msg).length = 128 := shake256List_length 128 msg
    have hLen1 : s1.length = 34800 := by
      dsimp only [s1]; rw [updateBytes_length (by rw [hLen, hSLen]; exact hOutBounds.1), hLen]
    have hLen2 : s2.length = 34800 := by
      dsimp only [s2]; rw [updateBytes_length (by rw [hLen1, hSLen]; exact hOutBounds.2.1), hLen1]
    have hSplit2 := ptsTo_split_segs (ab 0) s2 segs (by omega) (by rw [hLen2]; exact hSorted)
    have hGaps : ptsToGaps (ab 0) s2 0 segs = ptsToGaps (ab 0) stack 0 segs := by
      refine ptsToGaps_eq_of_outside (ab 0) (by omega) segs 0 (by rw [hLen2]; exact hSorted) ?_
      intro idx _ _ hOut
      have hOut0 : idx < out0Off ∨ out0Off + 128 ≤ idx :=
        hOut (out0Off, 128) (hPerm.symm.subset (by simp))
      have hOut1 : idx < out1Off ∨ out1Off + 128 ≤ idx :=
        hOut (out1Off, 128) (hPerm.symm.subset (by simp))
      dsimp only [s2, s1]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLen1, hSLen]; exact hOutBounds.2.1) (by rw [hSLen]; exact hOut1),
          updateBytes_getElem?_of_disjoint (by rw [hLen, hSLen]; exact hOutBounds.1) (by rw [hSLen]; exact hOut0)]
    have hS2Desc : (s2.drop descOff).take 32 =
        leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64 ++
        leBytes64 (ab 0 + BitVec.ofNat 64 pOff) ++ leBytes64 33#64 := by
      rw [← hDesc]
      refine list_slice_eq_of_getElem? fun j ha hb => ?_
      dsimp only [s2, s1]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLen1, hSLen]; exact hOutBounds.2.1) (by rw [hSLen]; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLen, hSLen]; exact hOutBounds.1) (by rw [hSLen]; omega)]
    have hS2P : (s2.drop pOff).take 33 = msg := by
      rw [← hP]
      refine list_slice_eq_of_getElem? fun j ha hb => ?_
      dsimp only [s2, s1]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLen1, hSLen]; exact hOutBounds.2.1) (by rw [hSLen]; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLen, hSLen]; exact hOutBounds.1) (by rw [hSLen]; omega)]
    have hS2O0 : (s2.drop out0Off).take 128 = shake256List 128 msg := by
      rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb =>
        updateBytes_getElem?_of_disjoint (by rw [hLen1, hSLen]; exact hOutBounds.2.1) (by rw [hSLen]; omega)]
      simpa [hSLen] using updateBytes_slice_eq (bs := stack) (off := out0Off)
        (patch := shake256List 128 msg) (by rw [hLen, hSLen]; exact hOutBounds.1)
    have hS2O1 : (s2.drop out1Off).take 128 = shake256List 128 msg := by
      simpa [hSLen] using updateBytes_slice_eq (bs := s1) (off := out1Off)
        (patch := shake256List 128 msg) (by rw [hLen1, hSLen]; exact hOutBounds.2.1)
    refine Entails.trans ?_ (hCont rv)
    rw [hSplit2, hPtsPerm s2, hGaps, hS2Desc, hS2P, hS2O0, hS2O1]
    sep_perm

/-! ## 3. Canonical Symbol Table & Call-Block Proofs (`b238`, `b239`, `b269`, `b270`, `b280`) -/

private def kyberDecNoiseSymMap : SymId → Option SymVal
  | 6  => some (.ptr 1 0)
  | 23 => some (.ptr 2 0)
  | 24 => some (.ptr 3 0)
  | 25 => some (.ptr 4 0)
  | 26 => some (.ptr 5 0)
  | 27 => some (.ptr 6 0)
  | 28 => some (.ptr 7 0)
  | 29 => some (.ptr 8 0)
  | 30 => some (.ptr 9 0)
  | 31 => some (.ptr 10 0)
  | 32 => some (.ptr 11 0)
  | 33 => some (.ptr 12 0)
  | 34 => some (.ptr 13 0)
  | 35 => some (.ptr 14 0)
  | 36 => some (.ptr 15 0)
  | 37 => some (.ptr 16 0)
  | 38 => some (.ptr 17 0)
  | 39 => some (.ptr 18 0)
  | 40 => some (.ptr 19 0)
  | 41 => some (.ptr 20 0)
  | 42 => some (.ptr 21 0)
  | 43 => some (.ptr 22 0)
  | 44 => some (.ptr 23 0)
  | _  => none

private def kyberDecNoiseBases (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64) : Nat → BitVec 64
  | 0  => ab 0
  | 1  => envCtx.symAddr 6
  | 2  => envCtx.symAddr 23
  | 3  => envCtx.symAddr 24
  | 4  => envCtx.symAddr 25
  | 5  => envCtx.symAddr 26
  | 6  => envCtx.symAddr 27
  | 7  => envCtx.symAddr 28
  | 8  => envCtx.symAddr 29
  | 9  => envCtx.symAddr 30
  | 10 => envCtx.symAddr 31
  | 11 => envCtx.symAddr 32
  | 12 => envCtx.symAddr 33
  | 13 => envCtx.symAddr 34
  | 14 => envCtx.symAddr 35
  | 15 => envCtx.symAddr 36
  | 16 => envCtx.symAddr 37
  | 17 => envCtx.symAddr 38
  | 18 => envCtx.symAddr 39
  | 19 => envCtx.symAddr 40
  | 20 => envCtx.symAddr 41
  | 21 => envCtx.symAddr 42
  | 22 => envCtx.symAddr 43
  | 23 => envCtx.symAddr 44
  | _  => 0#64

private def kyberDecAllocaMap : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private theorem kyberDecNoiseSymMap_ok (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64) :
    ∀ s sv, kyberDecNoiseSymMap s = some sv →
      sv.eval (kyberDecNoiseBases envCtx ab) = .int .w64 (envCtx.symAddr s) := by
  intro s sv h
  unfold kyberDecNoiseSymMap at h
  split at h <;> cases h <;> rfl

private theorem kyberDecAllocaMap_ok (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64) :
    ∀ slot sv, kyberDecAllocaMap slot = some sv →
      sv.eval (kyberDecNoiseBases envCtx ab) = .int .w64 (ab slot) := by
  intro slot sv h
  cases slot with
  | zero => cases h; rfl
  | succ _ => simp [kyberDecAllocaMap] at h

private def decBlkTree : ProofLib.Arm64.V4.IdxTree V4Block :=
  MlKemV5SymEngine.idxTreeOfList mlkemV5KyberDec_l1.blocks

private theorem decBlk_eq_tree (b : Nat) :
    mlkemV5KyberDec_l1.blocks[b]? = decBlkTree.get? b := by
  simp only [decBlkTree, MlKemV5SymEngine.get?_idxTreeOfList]

private abbrev decBlk (i : Nat) : V4Block :=
  (decBlkTree.get? i).getD ⟨[], [], .ret []⟩

private structure NoiseChunk8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def NoiseChunk8.get {α : Type} (c : NoiseChunk8 α) (k : Nat) : α :=
  match k with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | _ => c.a7

private def noiseChunksToList {α : Type} : List (NoiseChunk8 α) → List α
  | [] => []
  | c :: rest => c.a0 :: c.a1 :: c.a2 :: c.a3 :: c.a4 :: c.a5 :: c.a6 :: c.a7 :: noiseChunksToList rest

private def noiseChunksGetD {α : Type} (dflt : α) : List (NoiseChunk8 α) → Nat → Nat → α
  | [], _, _ => dflt
  | c :: _, 0, m => c.get m
  | _ :: rest, q + 1, m => noiseChunksGetD dflt rest q m

private theorem noiseChunksGetD_eq {α : Type} (dflt : α) :
    ∀ (cs : List (NoiseChunk8 α)) (j : Nat),
      noiseChunksGetD dflt cs (Nat.div j 8) (Nat.mod j 8) = (noiseChunksToList cs).getD j dflt
  | [], j => by simp [noiseChunksGetD, noiseChunksToList]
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
        exact noiseChunksGetD_eq dflt rest k

private inductive NoiseChunkEnv (α : Type) where
  | c0 (r : List (NoiseChunk8 α))
  | c1 (a0 : α) (r : List (NoiseChunk8 α))
  | c2 (a0 a1 : α) (r : List (NoiseChunk8 α))
  | c3 (a0 a1 a2 : α) (r : List (NoiseChunk8 α))
  | c4 (a0 a1 a2 a3 : α) (r : List (NoiseChunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (r : List (NoiseChunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : List (NoiseChunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : List (NoiseChunk8 α))

private def NoiseChunkEnv.push {α : Type} (e : NoiseChunkEnv α) (v : α) : NoiseChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def NoiseChunkEnv.pushList {α : Type} (e : NoiseChunkEnv α) : List α → NoiseChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def NoiseChunkEnv.ofArgs {α : Type} (args : List α) : NoiseChunkEnv α :=
  (NoiseChunkEnv.c0 []).pushList args

private def NoiseChunkEnv.getD {α : Type} (e : NoiseChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => noiseChunksGetD dflt r (Nat.div i 8) (Nat.mod i 8)
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => noiseChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => noiseChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => noiseChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => noiseChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => noiseChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => noiseChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => noiseChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)

private def NoiseChunkEnv.toList {α : Type} : NoiseChunkEnv α → List α
  | .c0 r => noiseChunksToList r
  | .c1 a0 r => a0 :: noiseChunksToList r
  | .c2 a0 a1 r => a0 :: a1 :: noiseChunksToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: noiseChunksToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: noiseChunksToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: noiseChunksToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: noiseChunksToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: noiseChunksToList r

private theorem NoiseChunkEnv.toList_push {α : Type} (e : NoiseChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by cases e <;> rfl

private theorem NoiseChunkEnv.toList_pushList {α : Type} :
    ∀ (e : NoiseChunkEnv α) (vs : List α), (e.pushList vs).toList = vs.reverse ++ e.toList
  | _, [] => rfl
  | e, v :: vs => by simp [NoiseChunkEnv.pushList, toList_pushList, toList_push, List.reverse_cons, List.append_assoc]

private theorem NoiseChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (NoiseChunkEnv.ofArgs args).toList = args.reverse := by
  rw [NoiseChunkEnv.ofArgs, toList_pushList]; exact List.append_nil _

private theorem NoiseChunkEnv.getD_eq {α : Type} (e : NoiseChunkEnv α) (i : Nat) (dflt : α) :
    e.getD i dflt = e.toList.getD i dflt := by
  cases e with
  | c0 _ => exact noiseChunksGetD_eq dflt _ i
  | c1 _ _ => rcases i with _ | j <;> first | rfl | exact noiseChunksGetD_eq dflt _ j
  | c2 _ _ _ => rcases i with _ | _ | j <;> first | rfl | exact noiseChunksGetD_eq dflt _ j
  | c3 _ _ _ _ => rcases i with _ | _ | _ | j <;> first | rfl | exact noiseChunksGetD_eq dflt _ j
  | c4 _ _ _ _ _ => rcases i with _ | _ | _ | _ | j <;> first | rfl | exact noiseChunksGetD_eq dflt _ j
  | c5 _ _ _ _ _ _ => rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact noiseChunksGetD_eq dflt _ j
  | c6 _ _ _ _ _ _ _ => rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact noiseChunksGetD_eq dflt _ j
  | c7 _ _ _ _ _ _ _ _ => rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact noiseChunksGetD_eq dflt _ j

private def noiseEnvGetFE (fe : NoiseChunkEnv SymVal) (v : VarId) : SymVal :=
  fe.getD v (.val (.int .w64 0#64))

private theorem noiseEnvGetFE_eq {fe : NoiseChunkEnv SymVal} {senv : List SymVal}
    (hE : fe.toList = senv) (v : VarId) : noiseEnvGetFE fe v = symEnvGet senv v := by
  rw [← hE]; exact fe.getD_eq v (.val (.int .w64 0#64))

private theorem noiseEnvGet_toList (fe : NoiseChunkEnv SymVal) :
    symEnvGet fe.toList = noiseEnvGetFE fe :=
  funext fun v => (noiseEnvGetFE_eq rfl v).symm

private theorem noiseEnvGet_toList_apply (fe : NoiseChunkEnv SymVal) (v : VarId) :
    symEnvGet fe.toList v = noiseEnvGetFE fe v :=
  (noiseEnvGetFE_eq rfl v).symm

private theorem opt_bind_map {α β γ : Type} (o : Option α) (f : α → β) (g : β → Option γ) :
    (o.map f).bind g = o.bind (fun a => g (f a)) := by cases o <;> rfl

private def strictNoiseSymVal {β : Type} (sv : SymVal) (k : SymVal → β) : β :=
  match sv with
  | .val v => k (.val v) | .ptr i o => k (.ptr i o)
  | .ptrPage i o => k (.ptrPage i o) | .ptrPageOff i o => k (.ptrPageOff i o)

private def strictNoiseSymValList {β : Type} : List SymVal → (List SymVal → β) → β
  | [], k => k []
  | sv :: rest, k => strictNoiseSymVal sv fun sv' => strictNoiseSymValList rest fun rest' => k (sv' :: rest')

private theorem strictNoiseSymValList_eq {β : Type} (l : List SymVal) (k : List SymVal → β) :
    strictNoiseSymValList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons sv rest ih => dsimp only [strictNoiseSymValList]; cases sv <;> exact ih _

private def strictNoiseFE {β : Type} (fe : NoiseChunkEnv SymVal) (k : NoiseChunkEnv SymVal → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r)
  | .c2 a0 a1 r => k (.c2 a0 a1 r) | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r) | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictNoiseFE_eq {β : Type} (fe : NoiseChunkEnv SymVal) (k : NoiseChunkEnv SymVal → β) :
    strictNoiseFE fe k = k fe := by cases fe <;> rfl

private theorem noiseStrictSymBufs_eq {β : Type} (l : List SymBuf) (k : List SymBuf → β) :
    MlKemV5BufSim.strictSymBufs l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons sb rs ih =>
      dsimp only [MlKemV5BufSim.strictSymBufs]
      have hB : ∀ (b : SymBuf) (k' : SymBuf → β), MlKemV5BufSim.strictSymBuf b k' = k' b := by
        intro b k'; cases b; dsimp only [MlKemV5BufSim.strictSymBuf]
        have hL : ∀ {γ : Type} (xs : List γ) (k'' : List γ → β), MlKemV5BufSim.strictList xs k'' = k'' xs := by
          intro γ xs; induction xs with
          | nil => intro _; rfl
          | cons x xs ihx => intro k''; exact ihx (fun xs' => k'' (x :: xs'))
        rw [hL, hL]
      rw [hB, ih]

private def stepMlKemOpFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (fe : NoiseChunkEnv SymVal) (sbufs : List SymBuf) :
    Option (NoiseChunkEnv SymVal × List SymBuf) :=
  match op with
  | .pure p argVars =>
      (stepMlKemPure symMap allocaMap p (argVars.map (noiseEnvGetFE fe))).map fun sv => (fe.push sv, sbufs)
  | .assert condVar =>
      match noiseEnvGetFE fe condVar with | .val (.bool true) => some (fe, sbufs) | _ => none
  | .isaRaw id argVars =>
      (MlKemV5BufSim.extractVals (argVars.map (noiseEnvGetFE fe))).bind fun vals =>
        (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), sbufs)
  | .load w addrVar =>
      match noiseEnvGetFE fe addrVar with
      | .ptr i off =>
          (sbufs[i]?).bind fun sb => (MlKemV5BufSim.symBufLoad sb w off).map fun v => (fe.push (.val v), sbufs)
      | _ => none
  | .store w addrVar valVar =>
      match noiseEnvGetFE fe addrVar with
      | .ptr i off =>
          (sbufs[i]?).bind fun sb =>
            (MlKemV5BufSim.symBufStore sb w off (noiseEnvGetFE fe valVar)).map fun sb' => (fe, sbufs.set i sb')
      | _ => none
  | _ => none

private def stepMlKemOpsFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → NoiseChunkEnv SymVal → List SymBuf → Option (NoiseChunkEnv SymVal × List SymBuf)
  | [], fe, sbufs => some (fe, sbufs)
  | op :: rest, fe, sbufs =>
      match stepMlKemOpFE symMap allocaMap op fe sbufs with
      | none => none
      | some (fe', sbufs') =>
          match op with
          | .store _ _ _ => MlKemV5BufSim.strictSymBufs sbufs' fun sbufs'' =>
              stepMlKemOpsFE symMap allocaMap rest fe' sbufs''
          | _ => strictNoiseFE fe' fun fe'' =>
              stepMlKemOpsFE symMap allocaMap rest fe'' sbufs'

private def stepBlockBrFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf) :
    Option (BlockId × List SymVal × List SymBuf) :=
  match decBlkTree.get? b with
  | some blk =>
      match blk.term with
      | .br nextBlk nextArgs =>
          match stepMlKemOpsFE symMap allocaMap blk.ops (NoiseChunkEnv.ofArgs sargs) sbufs with
          | none => none
          | some (fe', sbufs') =>
              strictNoiseSymValList (nextArgs.map (noiseEnvGetFE fe')) fun a' =>
                MlKemV5BufSim.strictSymBufs sbufs' fun b' => some (nextBlk, a', b')
      | _ => none
  | none => none

private def runBrChainFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    Nat → BlockId → List SymVal → List SymBuf → Option (BlockId × List SymVal × List SymBuf)
  | 0, b, sargs, sbufs => some (b, sargs, sbufs)
  | n + 1, b, sargs, sbufs =>
      match stepBlockBrFE symMap allocaMap b sargs sbufs with
      | none => none
      | some (b', a', s') => runBrChainFE symMap allocaMap n b' a' s'

private theorem stepMlKemOpFE_map_toList
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (fe : NoiseChunkEnv SymVal) (sbufs : List SymBuf) :
    MlKemV5BufSim.stepMlKemOp symMap allocaMap op fe.toList sbufs =
      (stepMlKemOpFE symMap allocaMap op fe sbufs).map fun p => (p.1.toList, p.2) := by
  have hMap : ∀ vs : List VarId, vs.map (symEnvGet fe.toList) = vs.map (noiseEnvGetFE fe) := fun vs =>
    List.map_congr_left fun v _ => noiseEnvGet_toList_apply fe v
  cases op with
  | pure p argVars =>
      simp only [MlKemV5BufSim.stepMlKemOp, stepMlKemOpFE, hMap]
      cases stepMlKemPure symMap allocaMap p (argVars.map (noiseEnvGetFE fe)) with
      | none => rfl
      | some sv => simp only [Option.map_some, NoiseChunkEnv.toList_push]
  | assert condVar =>
      simp only [MlKemV5BufSim.stepMlKemOp, stepMlKemOpFE, noiseEnvGet_toList_apply]
      cases noiseEnvGetFE fe condVar with
      | val v => cases v with
        | bool b => cases b <;> rfl
        | _ => rfl
      | _ => rfl
  | isaRaw id argVars =>
      simp only [MlKemV5BufSim.stepMlKemOp, stepMlKemOpFE, hMap]
      cases MlKemV5BufSim.extractVals (argVars.map (noiseEnvGetFE fe)) with
      | none => rfl
      | some vals =>
          dsimp only [Option.bind]
          cases MlKemV5BufSim.evalMlKemRaw id vals with
          | none => rfl
          | some outs => simp only [Option.map_some, NoiseChunkEnv.toList_pushList, List.map_reverse]
  | load w addrVar =>
      simp only [MlKemV5BufSim.stepMlKemOp, stepMlKemOpFE, noiseEnvGet_toList_apply]
      cases noiseEnvGetFE fe addrVar with
      | ptr i off =>
          dsimp only
          cases sbufs[i]? with
          | none => rfl
          | some sb =>
              dsimp only [Option.bind, Option.map]
              cases MlKemV5BufSim.symBufLoad sb w off with
              | none => rfl
              | some v => simp only [NoiseChunkEnv.toList_push]
      | _ => rfl
  | store w addrVar valVar =>
      simp only [MlKemV5BufSim.stepMlKemOp, stepMlKemOpFE, noiseEnvGet_toList_apply]
      cases noiseEnvGetFE fe addrVar with
      | ptr i off =>
          dsimp only
          cases sbufs[i]? with
          | none => rfl
          | some sb =>
              dsimp only [Option.bind, Option.map]
              cases MlKemV5BufSim.symBufStore sb w off (noiseEnvGetFE fe valVar) with
              | none => rfl
              | some sb' => rfl
      | _ => rfl
  | _ => rfl

private theorem stepMlKemOpsFast_eq_FE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    ∀ (ops : List Op) (fe : NoiseChunkEnv SymVal) (sbufs : List SymBuf),
      stepMlKemOpsFast symMap allocaMap ops fe.toList sbufs =
        (stepMlKemOpsFE symMap allocaMap ops fe sbufs).map fun p => (p.1.toList, p.2)
  | [], _, _ => rfl
  | op :: rest, fe, sbufs => by
      rw [MlKemV5BufSim.stepMlKemOpsFast_eq]
      dsimp only [stepMlKemOps, stepMlKemOpsFE]
      rw [stepMlKemOpFE_map_toList]
      cases stepMlKemOpFE symMap allocaMap op fe sbufs with
      | none => rfl
      | some p =>
          rcases p with ⟨fe1, sb1⟩
          dsimp only [Option.map, Option.bind]
          rw [← MlKemV5BufSim.stepMlKemOpsFast_eq]
          cases op with
          | store _ _ _ =>
              dsimp only; rw [noiseStrictSymBufs_eq]
              exact stepMlKemOpsFast_eq_FE symMap allocaMap rest fe1 sb1
          | _ =>
              dsimp only; rw [strictNoiseFE_eq]
              exact stepMlKemOpsFast_eq_FE symMap allocaMap rest fe1 sb1

private theorem stepMlKemOpsFast_ofArgs_eq_FE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (sargs : List SymVal) (sbufs : List SymBuf) :
    stepMlKemOpsFast symMap allocaMap ops sargs.reverse sbufs =
      (stepMlKemOpsFE symMap allocaMap ops (NoiseChunkEnv.ofArgs sargs) sbufs).map fun p => (p.1.toList, p.2) := by
  rw [← NoiseChunkEnv.toList_ofArgs sargs]
  exact stepMlKemOpsFast_eq_FE symMap allocaMap ops (NoiseChunkEnv.ofArgs sargs) sbufs

private theorem runBrChain_eq_FE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    ∀ (n : Nat) (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf),
      runBrChain mlkemV5KyberDec_l1 symMap allocaMap n b sargs sbufs =
        runBrChainFE symMap allocaMap n b sargs sbufs
  | 0, _, _, _ => rfl
  | n + 1, b, sargs, sbufs => by
      dsimp only [runBrChain, runBrChainFE, MlKemV5BufSim.stepBlockBrFast, stepBlockBrFE]
      rw [decBlk_eq_tree]
      cases decBlkTree.get? b with
      | none => rfl
      | some blk =>
          dsimp only
          cases blk.term with
          | br nb na =>
              dsimp only
              rw [stepMlKemOpsFast_ofArgs_eq_FE]
              cases stepMlKemOpsFE symMap allocaMap blk.ops (NoiseChunkEnv.ofArgs sargs) sbufs with
              | none => dsimp only [Option.map, Option.bind]
              | some p =>
                  rcases p with ⟨fe', sb'⟩
                  dsimp only [Option.map, Option.bind]
                  rw [strictNoiseSymValList_eq, noiseStrictSymBufs_eq, noiseEnvGet_toList]
                  exact runBrChain_eq_FE symMap allocaMap n nb (na.map (noiseEnvGetFE fe')) sb'
          | _ => dsimp only [Option.map, Option.bind]

private theorem arm64WpPromotedBlock_step_kept
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {P : SepProp} {bid : BlockId} {blk : V4Block} {args : List Val} {regs : RegEnv}
    (hBlk : mlkemV5KyberDec_l1.blocks[bid]? = some blk)
    (hStep : P ⊢ arm64WpFuncM envCtx cfg onExit
      (fun out => match out with
        | .jump nb nvs nrs =>
            arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
              post tailPost nb nvs nrs
        | .ret vals _ =>
            |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberDec_l1.allocas (keptAllocaPlan 34800) ab ∗ post vals))
      (fun vals =>
        |==> (planKeptRes arm64V4Arch.logic mlkemV5KyberDec_l1.allocas (keptAllocaPlan 34800) ab ∗ tailPost vals))
      (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (blk.ops.map .orig) args.reverse regs
        (fun e r => evalPromotedTerm blk.term e r))) :
    P ⊢ arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
      post tailPost bid args regs := by
  refine Entails.trans ?_ (arm64WpPromotedBlock_step kyberDecV5_reencNoise_keptPlan_valid)
  obtain ⟨hLt, hEqBlk⟩ := List.getElem?_eq_some_iff.mp hBlk
  have hStepEq := evalPromotedBlockStep_eq (fn := mlkemV5KyberDec_l1)
    (plan := keptAllocaPlan 34800) envCtx.symAddr ab cfg.tlsBase bid hLt args regs
  rw [hEqBlk] at hStepEq
  have hOpsEq : (promoteBlock (keptAllocaPlan 34800) bid blk).ops = blk.ops.map .orig := by
    simp only [promoteBlock, keptAllocaPlan, promoteOps_empty]
  rw [hStepEq, hOpsEq]
  exact hStep

private theorem list_split_at_call {ops : List Op} {n : Nat} {op : Op}
    (hLt : n < ops.length) (hAt : ops[n] = op) :
    ops.map PromotedOp.orig =
      (ops.take n).map PromotedOp.orig ++ .orig op :: (ops.drop (n + 1)).map PromotedOp.orig := by
  have hEq : ops = ops.take n ++ op :: ops.drop (n + 1) := by
    rw [← hAt, ← List.drop_eq_getElem_cons hLt, List.take_append_drop]
  conv_lhs => rw [hEq]
  simp only [List.map_append, List.map_cons]

private theorem known_coins_ok {bs coins : List (BitVec 8)} {off : Nat}
    (hLen : bs.length = 34800) (hEnd : off + 32 ≤ 34800)
    (hCoinsLen : coins.length = 32) (hCoins : (bs.drop off).take 32 = coins) :
    ∀ k v, lookupNat [(off, word128OfBytesLE coins 0), (off + 16, word128OfBytesLE coins 16)] k = some v →
      k + 16 ≤ bs.length ∧ (bs.drop k).take 16 = Val.encodeLE .w128 (.v128 v) := by
  intro k v hLk
  simp only [lookupNat] at hLk
  split at hLk
  · rename_i h1
    have hk : off = k := Nat.eq_of_beq_eq_true h1
    cases hLk; subst hk
    refine ⟨by omega, ?_⟩
    rw [val_encodeLE_w128_chunk (by omega), ← hCoins, slice_of_slice (by omega), Nat.add_zero]
  · split at hLk
    · rename_i h2
      have hk : off + 16 = k := Nat.eq_of_beq_eq_true h2
      cases hLk; subst hk
      refine ⟨by omega, ?_⟩
      rw [val_encodeLE_w128_chunk (by omega), ← hCoins, slice_of_slice (by omega)]
    · cases hLk

private theorem list_split_at_call_opt {ops : List Op} {n : Nat} {op : Op}
    (hAt : ops[n]? = some op) :
    ops.map PromotedOp.orig =
      (ops.take n).map PromotedOp.orig ++ .orig op :: (ops.drop (n + 1)).map PromotedOp.orig := by
  obtain ⟨hLt, hEq⟩ := List.getElem?_eq_some_iff.mp hAt
  exact list_split_at_call hLt hEq

private theorem list_split_at_call_drop {ops : List Op} {k n m : Nat} {op : Op}
    (hm : k + n + 1 = m) (hAt : ops[k + n]? = some op) :
    (ops.drop k).map PromotedOp.orig =
      ((ops.drop k).take n).map PromotedOp.orig ++
        .orig op :: (ops.drop m).map PromotedOp.orig := by
  have hAt' : (ops.drop k)[n]? = some op := by rw [List.getElem?_drop]; exact hAt
  have h := list_split_at_call_opt hAt'
  rw [List.drop_drop, show k + (n + 1) = m by omega] at h
  exact h

private theorem b238_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins atSlice : List (BitVec 8)}
    (hMemcpy : KyberDecReencMemcpy10272Ok envCtx)
    (hMemset1568 : KyberDecReencMemset1568Ok envCtx)
    (hMemset2048 : KyberDecReencMemset2048Ok envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 2656).take 32 = coins)
    (hAtLen : atSlice.length = 10272)
    (hAt : (stack.drop 14560).take 10272 = atSlice)
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 34800 →
      (stack1.drop 4288).take 10272 = atSlice →
      (stack1.drop 24832).take 1568 = List.replicate 1568 0#8 →
      (stack1.drop 26400).take 32 = coins →
      (stack1.drop 28496).take 33 = coins ++ [0#8] →
      (stack1.drop 28529).take 33 = coins ++ [1#8] →
      (stack1.drop 28562).take 33 = coins ++ [2#8] →
      (stack1.drop 28595).take 33 = coins ++ [3#8] →
      (∀ idx < 34800,
        ¬ (4288 ≤ idx ∧ idx < 14560) →
        ¬ (14608 ≤ idx ∧ idx < 14688) →
        ¬ (24832 ≤ idx ∧ idx < 26433) →
        ¬ (26448 ≤ idx ∧ idx < 28628) →
        stack1[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 239
          ([.ptr 0 30576, .ptr 0 33664, .val (.int .w64 128#64), .ptr 0 28496, .ptr 0 28529,
            .ptr 0 14560, .val (.int .w64 33#64), .ptr 0 28595, .ptr 0 26448, .ptr 0 34864,
            .val (.v128 0#128), .ptr 0 28562, .ptr 0 34016, .val (.int .w64 128#64)].map
              (SymVal.eval (kyberDecNoiseBases envCtx ab)))
          regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 238 (kyberDecB238Args (ab 0)) regs := by
  let bases := kyberDecNoiseBases envCtx ab
  have hCoinsSplit := coins_split32 hCoinsLen
  have hKnownCoins := fun (bs : List (BitVec 8)) (hL : bs.length = 34800)
      (hC : (bs.drop 2656).take 32 = coins) =>
    known_coins_ok hL (by omega) hCoinsLen hC
  generalize word128OfBytesLE coins 0 = c0 at hCoinsSplit hKnownCoins
  generalize word128OfBytesLE coins 16 = c1 at hCoinsSplit hKnownCoins
  -- Single-pass symbolic execution of all 4 chunks of b238 (evaluates blocks[238]? ONCE!)
  have hSim : ∀ (rv1 rv2 rv3 : Val),
      (mlkemV5KyberDec_l1.blocks[238]?).bind (fun blk =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 []
        (blk.ops.take 11) [.ptr 0 34864, .ptr 0 28496] []).bind fun (e1, w1) =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 []
        ((blk.ops.drop 12).take 9) (.val rv1 :: e1) []).bind fun (e2, w2) =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 [(2656, c0), (2672, c1)]
        ((blk.ops.drop 22).take 31) (.val rv2 :: e2) []).bind fun (e3, w3) =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 [(26400, c0), (26416, c1)]
        (blk.ops.drop 54) (.val rv3 :: e3) []).bind fun (e4, w4) =>
      some (
        (blk.ops[11]?, blk.ops[21]?, blk.ops[53]?, blk.term),
        (w1, w2, [5, 3, 7].map (symEnvGet e1), [0, 4, 2].map (symEnvGet e2), [11, 22, 9].map (symEnvGet e3)),
        (lookupExactWrite w3 26400 .w128, lookupExactWrite w3 26416 .w128,
          writesContainedIn [(26400, 26433)] w3,
          writesContainedIn [(14608, 14688), (28496, 28628)] w4,
          writesDisjointFrom w4 26400 32),
        (lookupExactWrite w4 28496 .w128, lookupExactWrite w4 28512 .w128, lookupExactWrite w4 28528 .w8,
         lookupExactWrite w4 28529 .w128, lookupExactWrite w4 28545 .w128, lookupExactWrite w4 28561 .w8,
         lookupExactWrite w4 28562 .w128, lookupExactWrite w4 28578 .w128, lookupExactWrite w4 28594 .w8,
         lookupExactWrite w4 28595 .w128, lookupExactWrite w4 28611 .w128, lookupExactWrite w4 28627 .w8),
        [46, 42, 35, 22, 19, 107, 48, 11, 69, 118, 37, 15, 40, 28].map (symEnvGet e4)
      )) = some (
        (some (.call 2 1 [5, 3, 7]), some (.call 0 1 [0, 4, 2]), some (.call 0 1 [11, 22, 9]),
          .br 239 [46, 42, 35, 22, 19, 107, 48, 11, 69, 118, 37, 15, 40, 28]),
        ([], [],
          [.ptr 0 4288, .ptr 0 14560, .val (.int .w64 10272#64)],
          [.ptr 0 24832, .val (.int .w64 0#64), .val (.int .w64 1568#64)],
          [.ptr 0 26448, .val (.int .w64 0#64), .val (.int .w64 2048#64)]),
        (some (.val (.v128 c0)), some (.val (.v128 c1)), true, true, true),
        (some (.val (.v128 c0)), some (.val (.v128 c1)), some (.val (.int .w8 0#8)),
         some (.val (.v128 c0)), some (.val (.v128 c1)), some (.val (.int .w8 1#8)),
         some (.val (.v128 c0)), some (.val (.v128 c1)), some (.val (.int .w8 2#8)),
         some (.val (.v128 c0)), some (.val (.v128 c1)), some (.val (.int .w8 3#8))),
        [.ptr 0 30576, .ptr 0 33664, .val (.int .w64 128#64), .ptr 0 28496, .ptr 0 28529,
          .ptr 0 14560, .val (.int .w64 33#64), .ptr 0 28595, .ptr 0 26448, .ptr 0 34864,
          .val (.v128 0#128), .ptr 0 28562, .ptr 0 34016, .val (.int .w64 128#64)]
      ) := fun _ _ _ => rfl
  -- Unpack chunk 1 via dummy rv1=rv2=rv3=0; wait: rv1..rv3 enter after each call!
  -- Actually unpack with `rv1, rv2, rv3` as they become available!
  rcases Option.bind_eq_some_iff.mp (hSim (.int .w64 0#64) (.int .w64 0#64) (.int .w64 0#64))
    with ⟨blk, hBlk, hSim0⟩
  refine arm64WpPromotedBlock_step_kept hBlk ?_
  have hArgs0 : (kyberDecB238Args (ab 0)).reverse =
      ([SymVal.ptr 0 34864, SymVal.ptr 0 28496]).map (SymVal.eval bases) := rfl
  rw [hArgs0]
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨e1, w1⟩, hS1, hSim0⟩
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨_, _⟩, _, hSim0⟩
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨_, _⟩, _, hSim0⟩
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨_, _⟩, _, hEq0⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq0
  rcases hEq0 with ⟨⟨hAt11, hAt21, hAt53, hTerm238⟩, ⟨hW1Nil, _, hC1Sym, _, _⟩, _, _, _⟩
  rw [list_split_at_call_opt hAt11]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := stack)
    (known := []) (rw := []) (senv' := e1) (rw' := w1) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (by intro _ _ h; cases h) rfl (by rw [hLen]; exact hS1) ?_
  intro _
  rw [hW1Nil]; dsimp only [applyRevWrites]
  have hC1Args : envGetList (e1.map (SymVal.eval bases)) [5, 3, 7] =
      [.int .w64 (ab 0 + 4288#64), .int .w64 (ab 0 + 14560#64), .int .w64 10272#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC1Sym]; rfl
  refine funcm_step_call_val (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hC1Args ?_
  refine step_memcpy_10272 hMemcpy hAb hLen hAt ?_
  intro rv1
  let sA := updateBytes stack 4288 atSlice
  have hLenA : sA.length = 34800 := by rw [updateBytes_length (by omega), hLen]
  -- Chunk 2 using hSim rv1
  have hSim1 := hSim rv1 (.int .w64 0#64) (.int .w64 0#64)
  simp only [hBlk, hS1, Option.bind_some] at hSim1
  rcases Option.bind_eq_some_iff.mp hSim1 with ⟨⟨e2, w2⟩, hS2, hSim1'⟩
  rcases Option.bind_eq_some_iff.mp hSim1' with ⟨⟨_, _⟩, _, hSim1'⟩
  rcases Option.bind_eq_some_iff.mp hSim1' with ⟨⟨_, _⟩, _, hEq1⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq1
  rcases hEq1 with ⟨_, ⟨_, hW2Nil, _, hC2Sym, _⟩, _, _, _⟩
  rw [list_split_at_call_drop (k := 12) (n := 9) (m := 22) rfl hAt21]
  have hEnv1 : ([rv1].reverse ++ e1.map (SymVal.eval bases)) =
      ((.val rv1 :: e1).map (SymVal.eval bases)) := rfl
  rw [hEnv1]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := sA)
    (known := []) (rw := []) (senv' := e2) (rw' := w2) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (by intro _ _ h; cases h) rfl (by rw [hLenA]; exact hS2) ?_
  intro _
  rw [hW2Nil]; dsimp only [applyRevWrites]
  have hC2Args : envGetList (e2.map (SymVal.eval bases)) [0, 4, 2] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 24832), .int .w64 0#64, .int .w64 1568#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC2Sym]; rfl
  refine funcm_step_call_val (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hC2Args ?_
  refine step_memset_1568 hMemset1568 hAb hLenA (by omega) ?_
  intro rv2
  let sB := updateBytes sA 24832 (List.replicate 1568 0#8)
  have hLenB : sB.length = 34800 := by
    rw [updateBytes_length (by rw [hLenA, List.length_replicate]; omega), hLenA]
  have hCoinsB : (sB.drop 2656).take 32 = coins := by
    rw [← hCoins]
    exact list_slice_eq_of_getElem? fun j ha hb => by
      dsimp only [sB, sA]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLenA, List.length_replicate]; omega) (Or.inl (by omega)),
          updateBytes_getElem?_of_disjoint (by rw [hLen, hAtLen]; omega) (Or.inl (by omega))]
  -- Chunk 3 using hSim rv1 rv2
  have hSim2 := hSim rv1 rv2 (.int .w64 0#64)
  simp only [hBlk, hS1, hS2, Option.bind_some] at hSim2
  rcases Option.bind_eq_some_iff.mp hSim2 with ⟨⟨e3, w3⟩, hS3, hSim2'⟩
  rcases Option.bind_eq_some_iff.mp hSim2' with ⟨⟨_, _⟩, _, hEq2⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq2
  rcases hEq2 with ⟨_, ⟨_, _, _, _, hC3Sym⟩, ⟨hLk3_0, hLk3_1, hContR3, _, _⟩, _, _⟩
  rw [list_split_at_call_drop (k := 22) (n := 31) (m := 54) rfl hAt53]
  have hEnv2 : ([rv2].reverse ++ e2.map (SymVal.eval bases)) =
      ((.val rv2 :: e2).map (SymVal.eval bases)) := rfl
  rw [hEnv2]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := sB)
    (known := [(2656, c0), (2672, c1)]) (rw := []) (senv' := e3) (rw' := w3) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (hKnownCoins sB hLenB hCoinsB) rfl (by rw [hLenB]; exact hS3) ?_
  intro hB3
  let sC := applyRevWrites bases w3 sB
  have hLenC : sC.length = 34800 := by rw [applyRevWrites_length hB3, hLenB]
  have hC3Args : envGetList (e3.map (SymVal.eval bases)) [11, 22, 9] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 26448), .int .w64 0#64, .int .w64 2048#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC3Sym]; rfl
  refine funcm_step_call_val (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hC3Args ?_
  refine step_memset_2048 hMemset2048 hAb hLenC (by omega) ?_
  intro rv3
  let sD := updateBytes sC 26448 (List.replicate 2048 0#8)
  have hLenD : sD.length = 34800 := by
    rw [updateBytes_length (by rw [hLenC, List.length_replicate]; omega), hLenC]
  have hCoinsC0 : (sC.drop 26400).take 16 = Val.encodeLE .w128 (.v128 c0) :=
    applyRevWrites_slice_of_lookup hB3 hLk3_0
  have hCoinsC1 : (sC.drop 26416).take 16 = Val.encodeLE .w128 (.v128 c1) :=
    applyRevWrites_slice_of_lookup hB3 hLk3_1
  have hCoinsC : (sC.drop 26400).take 32 = coins := by
    rw [show (32 : Nat) = 16 + 16 from rfl, ← slice_append_eq (by omega),
      hCoinsC0, hCoinsC1, hCoinsSplit]
  have hCoinsD0 : (sD.drop 26400).take 16 = Val.encodeLE .w128 (.v128 c0) := by
    rw [← hCoinsC0]
    exact list_slice_eq_of_getElem? fun j ha hb =>
      updateBytes_getElem?_of_disjoint (by rw [hLenC, List.length_replicate]; omega) (Or.inl (by omega))
  have hCoinsD1 : (sD.drop 26416).take 16 = Val.encodeLE .w128 (.v128 c1) := by
    rw [← hCoinsC1]
    exact list_slice_eq_of_getElem? fun j ha hb =>
      updateBytes_getElem?_of_disjoint (by rw [hLenC, List.length_replicate]; omega) (Or.inl (by omega))
  have hCoinsD : (sD.drop 26400).take 32 = coins := by
    rw [← hCoinsC]
    exact list_slice_eq_of_getElem? fun j ha hb =>
      updateBytes_getElem?_of_disjoint (by rw [hLenC, List.length_replicate]; omega) (Or.inl (by omega))
  -- Chunk 4 using hSim rv1 rv2 rv3
  have hSim3 := hSim rv1 rv2 rv3
  simp only [hBlk, hS1, hS2, hS3, Option.bind_some] at hSim3
  rcases Option.bind_eq_some_iff.mp hSim3 with ⟨⟨e4, w4⟩, hS4, hEq3⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq3
  rcases hEq3 with ⟨_, _, ⟨_, _, _, hContR4, hDisjC4⟩,
    ⟨hL0a, hL0b, hL0t, hL1a, hL1b, hL1t, hL2a, hL2b, hL2t, hL3a, hL3b, hL3t⟩, hBrSym⟩
  have hEnv3 : ([rv3].reverse ++ e3.map (SymVal.eval bases)) =
      ((.val rv3 :: e3).map (SymVal.eval bases)) := rfl
  rw [hEnv3]
  have hSp4 : (blk.ops.drop 54).map PromotedOp.orig = (blk.ops.drop 54).map .orig ++ [] := by simp
  rw [hSp4]
  have hKnownD : ∀ k v, lookupNat [(26400, c0), (26416, c1)] k = some v →
      k + 16 ≤ sD.length ∧ (sD.drop k).take 16 = Val.encodeLE .w128 (.v128 v) := by
    intro k v hLk; simp only [lookupNat] at hLk
    split at hLk
    · rename_i h; have hk : 26400 = k := Nat.eq_of_beq_eq_true h; cases hLk; subst hk; exact ⟨by omega, hCoinsD0⟩
    · split at hLk
      · rename_i h; have hk : 26416 = k := Nat.eq_of_beq_eq_true h; cases hLk; subst hk; exact ⟨by omega, hCoinsD1⟩
      · cases hLk
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := sD)
    (known := [(26400, c0), (26416, c1)]) (rw := []) (senv' := e4) (rw' := w4) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) hKnownD rfl (by rw [hLenD]; exact hS4) ?_
  intro hB4
  let s1 := applyRevWrites bases w4 sD
  have hLen1 : s1.length = 34800 := by rw [applyRevWrites_length hB4, hLenD]
  rw [hTerm238]
  have hBrArgs : envGetList (e4.map (SymVal.eval bases))
      [46, 42, 35, 22, 19, 107, 48, 11, 69, 118, 37, 15, 40, 28] =
      ([.ptr 0 30576, .ptr 0 33664, .val (.int .w64 128#64), .ptr 0 28496, .ptr 0 28529,
        .ptr 0 14560, .val (.int .w64 33#64), .ptr 0 28595, .ptr 0 26448, .ptr 0 34864,
        .val (.v128 0#128), .ptr 0 28562, .ptr 0 34016, .val (.int .w64 128#64)].map
          (SymVal.eval bases)) := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hBrSym]
  refine funcm_step_term_br (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hBrArgs ?_
  have hPres : ∀ idx < 34800,
      ¬ (4288 ≤ idx ∧ idx < 14560) → ¬ (14608 ≤ idx ∧ idx < 14688) →
      ¬ (24832 ≤ idx ∧ idx < 26433) → ¬ (26448 ≤ idx ∧ idx < 28628) →
      s1[idx]? = stack[idx]? := by
    intro idx hLt h1 h2 h3 h4
    dsimp only [s1, sD, sC, sB, sA]
    rw [applyRevWrites_getElem?_outside hB4 hContR4 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
        updateBytes_getElem?_of_disjoint (by rw [hLenC, List.length_replicate]; omega) (by rw [List.length_replicate]; omega),
        applyRevWrites_getElem?_outside hB3 hContR3 (by intro r hr; simp at hr; subst hr; omega),
        updateBytes_getElem?_of_disjoint (by rw [hLenA, List.length_replicate]; omega) (by rw [List.length_replicate]; omega),
        updateBytes_getElem?_of_disjoint (by rw [hLen, hAtLen]; omega) (by rw [hAtLen]; omega)]
  have hAt1 : (s1.drop 4288).take 10272 = atSlice := by
    rw [list_slice_eq_of_getElem? (ys := sA) fun j ha hb => by
      dsimp only [s1, sD, sC, sB]
      rw [applyRevWrites_getElem?_outside hB4 hContR4 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenC, List.length_replicate]; omega) (by rw [List.length_replicate]; omega),
          applyRevWrites_getElem?_outside hB3 hContR3 (by intro r hr; simp at hr; subst hr; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenA, List.length_replicate]; omega) (by rw [List.length_replicate]; omega)]]
    simpa [hAtLen] using updateBytes_slice_eq (bs := stack) (off := 4288) (patch := atSlice) (by omega)
  have hCt1 : (s1.drop 24832).take 1568 = List.replicate 1568 0#8 := by
    rw [list_slice_eq_of_getElem? (ys := sB) fun j ha hb => by
      dsimp only [s1, sD, sC]
      rw [applyRevWrites_getElem?_outside hB4 hContR4 (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenC, List.length_replicate]; omega) (by rw [List.length_replicate]; omega),
          applyRevWrites_getElem?_outside hB3 hContR3 (by intro r hr; simp at hr; subst hr; omega)]]
    have hSl := updateBytes_slice_eq (bs := sA) (off := 24832)
      (patch := List.replicate 1568 0#8) (by rw [hLenA, List.length_replicate]; omega)
    rw [List.length_replicate] at hSl; exact hSl
  have hCoins1 : (s1.drop 26400).take 32 = coins := by
    rw [← hCoinsD]
    exact applyRevWrites_slice_of_disjoint hB4 hDisjC4
  have hMkC : ∀ (off : Nat) (tag : BitVec 8),
      off + 33 ≤ 34800 →
      lookupExactWrite w4 off .w128 = some (.val (.v128 c0)) →
      lookupExactWrite w4 (off + 16) .w128 = some (.val (.v128 c1)) →
      lookupExactWrite w4 (off + 32) .w8 = some (.val (.int .w8 tag)) →
      (s1.drop off).take 33 = coins ++ [tag] := by
    intro off tag hEnd hL0 hL1 hLt
    have h0 := applyRevWrites_slice_of_lookup (bases := bases) hB4 hL0
    have h1 := applyRevWrites_slice_of_lookup (bases := bases) hB4 hL1
    have h2 := applyRevWrites_slice_of_lookup (bases := bases) hB4 hLt
    have h32 : (s1.drop off).take 32 = coins := by
      rw [show (32 : Nat) = 16 + 16 from rfl, ← slice_append_eq (by omega), h0, h1]
      exact hCoinsSplit
    rw [show (33 : Nat) = 32 + 1 from rfl, ← slice_append_eq (by omega), h32, h2]
    rfl
  exact hCont s1 hLen1 hAt1 hCt1 hCoins1
    (hMkC 28496 0#8 (by omega) hL0a hL0b hL0t)
    (hMkC 28529 1#8 (by omega) hL1a hL1b hL1t)
    (hMkC 28562 2#8 (by omega) hL2a hL2b hL2t)
    (hMkC 28595 3#8 (by omega) hL3a hL3b hL3t)
    hPres

private theorem applyRevWrites_desc32
    {bases : Nat → BitVec 64} {ab0 : BitVec 64} {rw : List ExactWrite} {bs : List (BitVec 8)}
    {descOff p0Off p1Off : Nat}
    (hBase0 : bases 0 = ab0)
    (hLen : bs.length = 34800) (hEnd : descOff + 32 ≤ 34800)
    (hB : writesInBounds bs.length rw = true)
    (h0 : lookupExactWrite rw descOff .w64 = some (.ptr 0 p0Off))
    (h1 : lookupExactWrite rw (descOff + 8) .w64 = some (.val (.int .w64 33#64)))
    (h2 : lookupExactWrite rw (descOff + 16) .w64 = some (.ptr 0 p1Off))
    (h3 : lookupExactWrite rw (descOff + 24) .w64 = some (.val (.int .w64 33#64))) :
    ((applyRevWrites bases rw bs).drop descOff).take 32 =
      leBytes64 (ab0 + BitVec.ofNat 64 p0Off) ++ leBytes64 33#64 ++
      leBytes64 (ab0 + BitVec.ofNat 64 p1Off) ++ leBytes64 33#64 := by
  have hLenA : (applyRevWrites bases rw bs).length = 34800 := by
    rw [applyRevWrites_length hB, hLen]
  have s0 := applyRevWrites_slice_of_lookup (bases := bases) hB h0
  have s1 := applyRevWrites_slice_of_lookup (bases := bases) hB h1
  have s2 := applyRevWrites_slice_of_lookup (bases := bases) hB h2
  have s3 := applyRevWrites_slice_of_lookup (bases := bases) hB h3
  rw [symVal_eval_ptr, hBase0] at s0 s2
  have h16a : ((applyRevWrites bases rw bs).drop descOff).take 16 =
      leBytes64 (ab0 + BitVec.ofNat 64 p0Off) ++ leBytes64 33#64 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ← slice_append_eq (by omega), s0, s1]; rfl
  have h16b : ((applyRevWrites bases rw bs).drop (descOff + 16)).take 16 =
      leBytes64 (ab0 + BitVec.ofNat 64 p1Off) ++ leBytes64 33#64 := by
    rw [show (16 : Nat) = 8 + 8 from rfl, ← slice_append_eq (by omega), s2]
    rw [show descOff + 16 + 8 = descOff + 24 by omega, s3]; rfl
  rw [show (32 : Nat) = 16 + 16 from rfl, ← slice_append_eq (by omega), h16a, h16b,
    ← List.append_assoc]

private theorem known_cons_ok {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    {rest : List (Nat × BitVec 128)}
    (hHead : off + 16 ≤ bs.length ∧ (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v))
    (hRest : ∀ k w, lookupNat rest k = some w →
      k + 16 ≤ bs.length ∧ (bs.drop k).take 16 = Val.encodeLE .w128 (.v128 w)) :
    ∀ k w, lookupNat ((off, v) :: rest) k = some w →
      k + 16 ≤ bs.length ∧ (bs.drop k).take 16 = Val.encodeLE .w128 (.v128 w) := by
  intro k w hLk
  simp only [lookupNat] at hLk
  split at hLk
  · rename_i hEq
    have hk : off = k := Nat.eq_of_beq_eq_true hEq
    cases hLk; subst hk; exact hHead
  · exact hRest k w hLk

private theorem chunk16_of_slice128 {bs sh : List (BitVec 8)} {baseOff j : Nat}
    (hLen : bs.length = 34800) (hEnd : baseOff + 128 ≤ 34800)
    (hShLen : sh.length = 128) (hSl : (bs.drop baseOff).take 128 = sh) (hj : j < 8) :
    baseOff + 16 * j + 16 ≤ bs.length ∧
      (bs.drop (baseOff + 16 * j)).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE sh (16 * j))) := by
  refine ⟨by omega, ?_⟩
  rw [val_encodeLE_w128_chunk (by omega), ← hSl, slice_of_slice (by omega)]

private theorem b239_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    (hKeccak : KyberDecReencKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hCoinsLen : coins.length = 32)
    (hC0 : (stack.drop 28496).take 33 = coins ++ [0#8])
    (hC1 : (stack.drop 28529).take 33 = coins ++ [1#8])
    (hC2 : (stack.drop 28562).take 33 = coins ++ [2#8])
    (hC3 : (stack.drop 28595).take 33 = coins ++ [3#8])
    (hCont : ∀ stack2 : List (BitVec 8),
      let sh0 := shake256List 128 (coins ++ [0#8])
      let sh1 := shake256List 128 (coins ++ [1#8])
      let sh2 := shake256List 128 (coins ++ [2#8])
      let sh3 := shake256List 128 (coins ++ [3#8])
      stack2.length = 34800 →
      (stack2.drop 33664).take 128 = sh0 →
      (stack2.drop 34016).take 128 = sh1 →
      (stack2.drop 33136).take 128 = sh2 →
      (stack2.drop 14560).take 128 = sh3 →
      (stack2.drop 30592).take 16 = (sh0.drop 16).take 16 →
      (stack2.drop 30640).take 16 = (sh0.drop 64).take 16 →
      (stack2.drop 30672).take 16 = (sh0.drop 96).take 16 →
      (∀ idx < 34800,
        ¬ (14560 ≤ idx ∧ idx < 14688) →
        ¬ (30576 ≤ idx ∧ idx < 30688) →
        ¬ (33136 ≤ idx ∧ idx < 33264) →
        ¬ (33664 ≤ idx ∧ idx < 33792) →
        ¬ (34016 ≤ idx ∧ idx < 34144) →
        stack2[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack2 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 240
          ([.ptrPage 4 0, .ptrPage 5 0, .ptr 0 14560, .ptrPage 11 0, .ptr 0 26448,
            .ptr 0 34864, .val (.v128 (word128OfBytesLE sh0 80)), .ptrPage 12 0,
            .val (.v128 (word128OfBytesLE sh0 112)), .ptrPage 2 0, .ptrPage 3 0,
            .ptrPage 6 0, .ptrPage 7 0, .ptrPage 8 0, .ptrPage 9 0, .ptrPage 10 0].map
              (SymVal.eval (kyberDecNoiseBases envCtx ab)))
          regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 239
        ([.ptr 0 30576, .ptr 0 33664, .val (.int .w64 128#64), .ptr 0 28496, .ptr 0 28529,
          .ptr 0 14560, .val (.int .w64 33#64), .ptr 0 28595, .ptr 0 26448, .ptr 0 34864,
          .val (.v128 0#128), .ptr 0 28562, .ptr 0 34016, .val (.int .w64 128#64)].map
            (SymVal.eval (kyberDecNoiseBases envCtx ab)))
        regs := by
  let bases := kyberDecNoiseBases envCtx ab
  let sh0 := shake256List 128 (coins ++ [0#8])
  let sh1 := shake256List 128 (coins ++ [1#8])
  let sh2 := shake256List 128 (coins ++ [2#8])
  let sh3 := shake256List 128 (coins ++ [3#8])
  have hSh0L : sh0.length = 128 := shake256List_length 128 _
  have hSh1L : sh1.length = 128 := shake256List_length 128 _
  have hSh2L : sh2.length = 128 := shake256List_length 128 _
  have hSh3L : sh3.length = 128 := shake256List_length 128 _
  have hCh1 : Val.encodeLE .w128 (.v128 (word128OfBytesLE sh0 16)) = (sh0.drop 16).take 16 :=
    val_encodeLE_w128_chunk (by omega)
  have hCh4 : Val.encodeLE .w128 (.v128 (word128OfBytesLE sh0 64)) = (sh0.drop 64).take 16 :=
    val_encodeLE_w128_chunk (by omega)
  have hCh6 : Val.encodeLE .w128 (.v128 (word128OfBytesLE sh0 96)) = (sh0.drop 96).take 16 :=
    val_encodeLE_w128_chunk (by omega)
  have hKnownSh0 : ∀ bs : List (BitVec 8), bs.length = 34800 → (bs.drop 33664).take 128 = sh0 →
      ∀ k w, lookupNat [(33680, word128OfBytesLE sh0 16), (33728, word128OfBytesLE sh0 64),
        (33744, word128OfBytesLE sh0 80), (33760, word128OfBytesLE sh0 96),
        (33776, word128OfBytesLE sh0 112)] k = some w →
        k + 16 ≤ bs.length ∧ (bs.drop k).take 16 = Val.encodeLE .w128 (.v128 w) := by
    intro bs hL hS
    exact known_cons_ok (chunk16_of_slice128 (j := 1) hL (by omega) hSh0L hS (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 4) hL (by omega) hSh0L hS (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 5) hL (by omega) hSh0L hS (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 6) hL (by omega) hSh0L hS (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 7) hL (by omega) hSh0L hS (by omega)) <|
      (by intro _ _ h; cases h)
  generalize hW5 : word128OfBytesLE sh0 80 = w5 at hKnownSh0
  generalize hW7 : word128OfBytesLE sh0 112 = w7 at hKnownSh0
  generalize word128OfBytesLE sh0 16 = w1 at hKnownSh0 hCh1
  generalize word128OfBytesLE sh0 64 = w4 at hKnownSh0 hCh4
  generalize word128OfBytesLE sh0 96 = w6 at hKnownSh0 hCh6
  let sargs239 : List SymVal :=
    [.ptr 0 30576, .ptr 0 33664, .val (.int .w64 128#64), .ptr 0 28496, .ptr 0 28529,
     .ptr 0 14560, .val (.int .w64 33#64), .ptr 0 28595, .ptr 0 26448, .ptr 0 34864,
     .val (.v128 0#128), .ptr 0 28562, .ptr 0 34016, .val (.int .w64 128#64)]
  have hSim : ∀ (rv1 rv2 : Val),
      (mlkemV5KyberDec_l1.blocks[239]?).bind (fun blk =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 []
        (blk.ops.take 62) sargs239.reverse []).bind fun (e1, wr1) =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 []
        ((blk.ops.drop 63).take 21) (.val rv1 :: e1) []).bind fun (e2, wr2) =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800
        [(33680, w1), (33728, w4), (33744, w5), (33760, w6), (33776, w7)]
        (blk.ops.drop 85) (.val rv2 :: e2) []).bind fun (e3, wr3) =>
      some (
        (blk.ops[62]?, blk.ops[84]?, blk.term),
        ([44, 43, 42, 32, 31].map (symEnvGet e1), [12, 10, 6, 8, 4].map (symEnvGet e2)),
        (lookupExactWrite wr1 30576 .w64, lookupExactWrite wr1 30584 .w64,
         lookupExactWrite wr1 30592 .w64, lookupExactWrite wr1 30600 .w64,
         writesContainedIn [(14560, 14608), (30576, 30608), (33136, 33264), (33664, 33792), (34016, 34144)] wr1),
        (lookupExactWrite wr2 30576 .w64, lookupExactWrite wr2 30584 .w64,
         lookupExactWrite wr2 30592 .w64, lookupExactWrite wr2 30600 .w64,
         writesContainedIn [(30576, 30608)] wr2),
        (lookupExactWrite wr3 30592 .w128, lookupExactWrite wr3 30640 .w128,
         lookupExactWrite wr3 30672 .w128,
         writesContainedIn [(30592, 30608), (30640, 30656), (30672, 30688)] wr3),
        [35, 32, 104, 6, 101, 100, 1, 3, 9, 41, 38, 29, 23, 20, 17, 14].map (symEnvGet e3)
      )) = some (
        (some (.call 16 3 [44, 43, 42, 32, 31]), some (.call 16 3 [12, 10, 6, 8, 4]),
          .br 240 [35, 32, 104, 6, 101, 100, 1, 3, 9, 41, 38, 29, 23, 20, 17, 14]),
        ([.ptr 0 30576, .ptr 0 33664, .val (.int .w64 128#64), .ptr 0 34016, .val (.int .w64 128#64)],
         [.ptr 0 30576, .ptr 0 33136, .val (.int .w64 128#64), .ptr 0 14560, .val (.int .w64 128#64)]),
        (some (.ptr 0 28496), some (.val (.int .w64 33#64)), some (.ptr 0 28529),
         some (.val (.int .w64 33#64)), true),
        (some (.ptr 0 28562), some (.val (.int .w64 33#64)), some (.ptr 0 28595),
         some (.val (.int .w64 33#64)), true),
        (some (.val (.v128 w1)), some (.val (.v128 w4)), some (.val (.v128 w6)), true),
        [.ptrPage 4 0, .ptrPage 5 0, .ptr 0 14560, .ptrPage 11 0, .ptr 0 26448,
          .ptr 0 34864, .val (.v128 w5), .ptrPage 12 0, .val (.v128 w7),
          .ptrPage 2 0, .ptrPage 3 0, .ptrPage 6 0, .ptrPage 7 0,
          .ptrPage 8 0, .ptrPage 9 0, .ptrPage 10 0]
      ) := fun _ _ => rfl
  rcases Option.bind_eq_some_iff.mp (hSim (.int .w64 0#64) (.int .w64 0#64)) with ⟨blk, hBlk, hSim0⟩
  refine arm64WpPromotedBlock_step_kept hBlk ?_
  have hRev : (sargs239.map (SymVal.eval bases)).reverse = sargs239.reverse.map (SymVal.eval bases) :=
    (List.map_reverse).symm
  rw [hRev]
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨e1, wr1⟩, hS1, hSim0⟩
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨_, _⟩, _, hSim0⟩
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨_, _⟩, _, hEq0⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq0
  rcases hEq0 with ⟨⟨hAt62, hAt84, hTerm239⟩, ⟨hC1Sym, _⟩, ⟨hD1a, hD1b, hD1c, hD1d, hCont1⟩, _, _, _⟩
  rw [list_split_at_call_opt hAt62]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := stack)
    (known := []) (rw := []) (senv' := e1) (rw' := wr1) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (by intro _ _ h; cases h) rfl (by rw [hLen]; exact hS1) ?_
  intro hB1
  let sA := applyRevWrites bases wr1 stack
  have hLenA : sA.length = 34800 := by rw [applyRevWrites_length hB1, hLen]
  have hC1Args : envGetList (e1.map (SymVal.eval bases)) [44, 43, 42, 32, 31] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 30576), .int .w64 (ab 0 + BitVec.ofNat 64 33664),
       .int .w64 128#64, .int .w64 (ab 0 + BitVec.ofNat 64 34016), .int .w64 128#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC1Sym]; rfl
  refine funcm_step_call_val (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hC1Args ?_
  have hPres1 : ∀ off len, (∀ j, off ≤ j → j < off + len →
      (∀ r ∈ [(14560, 14608), (30576, 30608), (33136, 33264), (33664, 33792), (34016, 34144)],
        j < r.1 ∨ r.2 ≤ j)) → (sA.drop off).take len = (stack.drop off).take len := fun off len h =>
    list_slice_eq_of_getElem? fun j ha hb => applyRevWrites_getElem?_outside hB1 hCont1 (h j ha hb)
  refine step_keccak2_distinct (msg0 := coins ++ [0#8]) (msg1 := coins ++ [1#8])
    hKeccak hAb hLenA
    (by rw [List.length_append, hCoinsLen]; rfl) (by rw [List.length_append, hCoinsLen]; rfl)
    (applyRevWrites_desc32 rfl hLen (by omega) hB1 hD1a hD1b hD1c hD1d)
    (by rw [hPres1 28496 33 (by intro j ha hb r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl <;> omega), hC0])
    (by rw [hPres1 28529 33 (by intro j ha hb r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl <;> omega), hC1])
    (segs := [(28496, 33), (28529, 33), (30576, 32), (33664, 128), (34016, 128)])
    rfl (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  intro rv1
  let sB := updateBytes (updateBytes sA 33664 sh0) 34016 sh1
  have hLenB1 : (updateBytes sA 33664 sh0).length = 34800 := by
    rw [updateBytes_length (by omega), hLenA]
  have hLenB : sB.length = 34800 := by rw [updateBytes_length (by omega), hLenB1]
  -- Chunk 2 using hSim rv1
  have hSim1 := hSim rv1 (.int .w64 0#64)
  simp only [hBlk, hS1, Option.bind_some] at hSim1
  rcases Option.bind_eq_some_iff.mp hSim1 with ⟨⟨e2, wr2⟩, hS2, hSim1'⟩
  rcases Option.bind_eq_some_iff.mp hSim1' with ⟨⟨_, _⟩, _, hEq1⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq1
  rcases hEq1 with ⟨_, ⟨_, hC2Sym⟩, _, ⟨hD2a, hD2b, hD2c, hD2d, hCont2⟩, _, _⟩
  rw [list_split_at_call_drop (k := 63) (n := 21) (m := 85) rfl hAt84]
  have hEnv1 : ([rv1].reverse ++ e1.map (SymVal.eval bases)) =
      ((.val rv1 :: e1).map (SymVal.eval bases)) := rfl
  rw [hEnv1]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := sB)
    (known := []) (rw := []) (senv' := e2) (rw' := wr2) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (by intro _ _ h; cases h) rfl (by rw [hLenB]; exact hS2) ?_
  intro hB2
  let sC := applyRevWrites bases wr2 sB
  have hLenC : sC.length = 34800 := by rw [applyRevWrites_length hB2, hLenB]
  have hC2Args : envGetList (e2.map (SymVal.eval bases)) [12, 10, 6, 8, 4] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 30576), .int .w64 (ab 0 + BitVec.ofNat 64 33136),
       .int .w64 128#64, .int .w64 (ab 0 + BitVec.ofNat 64 14560), .int .w64 128#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC2Sym]; rfl
  refine funcm_step_call_val (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hC2Args ?_
  have hC2_C : (sC.drop 28562).take 33 = coins ++ [2#8] := by
    rw [← hC2]; exact list_slice_eq_of_getElem? fun j ha hb => by
      dsimp only [sC, sB, sA]
      rw [applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; subst hr; omega),
          updateBytes_getElem?_of_disjoint (by omega) (by omega),
          updateBytes_getElem?_of_disjoint (by omega) (by omega),
          applyRevWrites_getElem?_outside hB1 hCont1 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl <;> omega)]
  have hC3_C : (sC.drop 28595).take 33 = coins ++ [3#8] := by
    rw [← hC3]; exact list_slice_eq_of_getElem? fun j ha hb => by
      dsimp only [sC, sB, sA]
      rw [applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; subst hr; omega),
          updateBytes_getElem?_of_disjoint (by omega) (by omega),
          updateBytes_getElem?_of_disjoint (by omega) (by omega),
          applyRevWrites_getElem?_outside hB1 hCont1 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl <;> omega)]
  refine step_keccak2_distinct (msg0 := coins ++ [2#8]) (msg1 := coins ++ [3#8])
    hKeccak hAb hLenC
    (by rw [List.length_append, hCoinsLen]; rfl) (by rw [List.length_append, hCoinsLen]; rfl)
    (applyRevWrites_desc32 rfl hLenB (by omega) hB2 hD2a hD2b hD2c hD2d)
    hC2_C hC3_C
    (segs := [(14560, 128), (28562, 33), (28595, 33), (30576, 32), (33136, 128)])
    rfl (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  intro rv2
  let sD := updateBytes (updateBytes sC 33136 sh2) 14560 sh3
  have hLenD1 : (updateBytes sC 33136 sh2).length = 34800 := by
    rw [updateBytes_length (by omega), hLenC]
  have hLenD : sD.length = 34800 := by rw [updateBytes_length (by omega), hLenD1]
  have hSh0D : (sD.drop 33664).take 128 = sh0 := by
    rw [list_slice_eq_of_getElem? (ys := updateBytes sA 33664 sh0) fun j ha hb => by
      dsimp only [sD, sC, sB]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLenD1, hSh3L]; omega) (by rw [hSh3L]; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenC, hSh2L]; omega) (by rw [hSh2L]; omega),
          applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; subst hr; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenB1, hSh1L]; omega) (by rw [hSh1L]; omega)]]
    simpa [hSh0L] using updateBytes_slice_eq (bs := sA) (off := 33664) (patch := sh0) (by omega)
  -- Chunk 3 using hSim rv1 rv2
  have hSim2 := hSim rv1 rv2
  simp only [hBlk, hS1, hS2, Option.bind_some] at hSim2
  rcases Option.bind_eq_some_iff.mp hSim2 with ⟨⟨e3, wr3⟩, hS3, hEq2⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq2
  rcases hEq2 with ⟨_, _, _, _, ⟨hL1, hL4, hL6, hCont3⟩, hBrSym⟩
  have hEnv2 : ([rv2].reverse ++ e2.map (SymVal.eval bases)) =
      ((.val rv2 :: e2).map (SymVal.eval bases)) := rfl
  rw [hEnv2]
  have hSp3 : (blk.ops.drop 85).map PromotedOp.orig = (blk.ops.drop 85).map .orig ++ [] := by simp
  rw [hSp3]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := sD)
    (known := [(33680, w1), (33728, w4), (33744, w5), (33760, w6), (33776, w7)])
    (rw := []) (senv' := e3) (rw' := wr3) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (hKnownSh0 sD hLenD hSh0D) rfl (by rw [hLenD]; exact hS3) ?_
  intro hB3
  let s2 := applyRevWrites bases wr3 sD
  have hLen2 : s2.length = 34800 := by rw [applyRevWrites_length hB3, hLenD]
  rw [hTerm239]
  have hBrArgs : envGetList (e3.map (SymVal.eval bases))
      [35, 32, 104, 6, 101, 100, 1, 3, 9, 41, 38, 29, 23, 20, 17, 14] =
      ([.ptrPage 4 0, .ptrPage 5 0, .ptr 0 14560, .ptrPage 11 0, .ptr 0 26448,
        .ptr 0 34864, .val (.v128 w5), .ptrPage 12 0, .val (.v128 w7),
        .ptrPage 2 0, .ptrPage 3 0, .ptrPage 6 0, .ptrPage 7 0,
        .ptrPage 8 0, .ptrPage 9 0, .ptrPage 10 0].map (SymVal.eval bases)) := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hBrSym]
  refine funcm_step_term_br (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hBrArgs ?_
  have hSh0_2 : (s2.drop 33664).take 128 = sh0 := by
    rw [← hSh0D]
    exact list_slice_eq_of_getElem? fun j ha hb =>
      applyRevWrites_getElem?_outside hB3 hCont3 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega)
  have hSh1_2 : (s2.drop 34016).take 128 = sh1 := by
    rw [list_slice_eq_of_getElem? (ys := sB) fun j ha hb => by
      dsimp only [s2, sD, sC]
      rw [applyRevWrites_getElem?_outside hB3 hCont3 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega),
          updateBytes_getElem?_of_disjoint (by omega) (by omega),
          updateBytes_getElem?_of_disjoint (by omega) (by omega),
          applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; subst hr; omega)]]
    simpa [hSh1L] using updateBytes_slice_eq (bs := updateBytes sA 33664 sh0) (off := 34016) (patch := sh1) (by omega)
  have hSh2_2 : (s2.drop 33136).take 128 = sh2 := by
    rw [list_slice_eq_of_getElem? (ys := updateBytes sC 33136 sh2) fun j ha hb => by
      dsimp only [s2, sD]
      rw [applyRevWrites_getElem?_outside hB3 hCont3 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega),
          updateBytes_getElem?_of_disjoint (by omega) (by omega)]]
    simpa [hSh2L] using updateBytes_slice_eq (bs := sC) (off := 33136) (patch := sh2) (by omega)
  have hSh3_2 : (s2.drop 14560).take 128 = sh3 := by
    rw [list_slice_eq_of_getElem? (ys := sD) fun j ha hb =>
      applyRevWrites_getElem?_outside hB3 hCont3 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega)]
    simpa [hSh3L] using updateBytes_slice_eq (bs := updateBytes sC 33136 sh2) (off := 14560) (patch := sh3) (by omega)
  have hP1 : (s2.drop 30592).take 16 = (sh0.drop 16).take 16 := by
    rw [← hCh1]; exact applyRevWrites_slice_of_lookup hB3 hL1
  have hP4 : (s2.drop 30640).take 16 = (sh0.drop 64).take 16 := by
    rw [← hCh4]; exact applyRevWrites_slice_of_lookup hB3 hL4
  have hP6 : (s2.drop 30672).take 16 = (sh0.drop 96).take 16 := by
    rw [← hCh6]; exact applyRevWrites_slice_of_lookup hB3 hL6
  have hPres : ∀ idx < 34800,
      ¬ (14560 ≤ idx ∧ idx < 14688) → ¬ (30576 ≤ idx ∧ idx < 30688) →
      ¬ (33136 ≤ idx ∧ idx < 33264) → ¬ (33664 ≤ idx ∧ idx < 33792) →
      ¬ (34016 ≤ idx ∧ idx < 34144) → s2[idx]? = stack[idx]? := by
    intro idx hLt h1 h2 h3 h4 h5
    dsimp only [s2, sD, sC, sB, sA]
    rw [applyRevWrites_getElem?_outside hB3 hCont3 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega),
        updateBytes_getElem?_of_disjoint (by omega) (by omega),
        updateBytes_getElem?_of_disjoint (by omega) (by omega),
        applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; subst hr; omega),
        updateBytes_getElem?_of_disjoint (by omega) (by omega),
        updateBytes_getElem?_of_disjoint (by omega) (by omega),
        applyRevWrites_getElem?_outside hB1 hCont1 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl|rfl <;> omega)]
  have hCont' := hCont s2 hLen2 hSh0_2 hSh1_2 hSh2_2 hSh3_2 hP1 hP4 hP6 hPres
  rw [hW5, hW7] at hCont'
  exact hCont'

private theorem slice128_eq_of_chunks8 {bs sh : List (BitVec 8)} {off : Nat}
    (hLen : bs.length = 34800) (hEnd : off + 128 ≤ 34800) (hShLen : sh.length = 128)
    (h0 : (bs.drop off).take 16 = (sh.drop 0).take 16)
    (h1 : (bs.drop (off + 16)).take 16 = (sh.drop 16).take 16)
    (h2 : (bs.drop (off + 32)).take 16 = (sh.drop 32).take 16)
    (h3 : (bs.drop (off + 48)).take 16 = (sh.drop 48).take 16)
    (h4 : (bs.drop (off + 64)).take 16 = (sh.drop 64).take 16)
    (h5 : (bs.drop (off + 80)).take 16 = (sh.drop 80).take 16)
    (h6 : (bs.drop (off + 96)).take 16 = (sh.drop 96).take 16)
    (h7 : (bs.drop (off + 112)).take 16 = (sh.drop 112).take 16) :
    (bs.drop off).take 128 = sh := by
  have h01 : (bs.drop off).take 32 = (sh.drop 0).take 32 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, ← slice_append_eq (by omega), h0, h1,
        slice_append_eq (by omega)]
  have h23 : (bs.drop (off + 32)).take 32 = (sh.drop 32).take 32 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, ← slice_append_eq (by omega), h2,
        show off + 32 + 16 = off + 48 by omega, h3, slice_append_eq (by omega)]
  have h45 : (bs.drop (off + 64)).take 32 = (sh.drop 64).take 32 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, ← slice_append_eq (by omega), h4,
        show off + 64 + 16 = off + 80 by omega, h5, slice_append_eq (by omega)]
  have h67 : (bs.drop (off + 96)).take 32 = (sh.drop 96).take 32 := by
    rw [show (32 : Nat) = 16 + 16 from rfl, ← slice_append_eq (by omega), h6,
        show off + 96 + 16 = off + 112 by omega, h7, slice_append_eq (by omega)]
  have h03 : (bs.drop off).take 64 = (sh.drop 0).take 64 := by
    rw [show (64 : Nat) = 32 + 32 from rfl, ← slice_append_eq (by omega), h01, h23,
        slice_append_eq (by omega)]
  have h47 : (bs.drop (off + 64)).take 64 = (sh.drop 64).take 64 := by
    rw [show (64 : Nat) = 32 + 32 from rfl, ← slice_append_eq (by omega), h45,
        show off + 64 + 32 = off + 96 by omega, h67, slice_append_eq (by omega)]
  rw [show (128 : Nat) = 64 + 64 from rfl, ← slice_append_eq (by omega), h03, h47,
      slice_append_eq (by omega)]
  simp [hShLen]

private theorem b269_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    (hMemset2048 : KyberDecReencMemset2048Ok envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 26400).take 32 = coins)
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 34800 →
      (stack1.drop 33136).take 33 = coins ++ [4#8] →
      (stack1.drop 33169).take 33 = coins ++ [5#8] →
      (stack1.drop 33202).take 33 = coins ++ [6#8] →
      (stack1.drop 33235).take 33 = coins ++ [7#8] →
      (∀ idx < 34800,
        ¬ (14560 ≤ idx ∧ idx < 14688) →
        ¬ (28496 ≤ idx ∧ idx < 30544) →
        ¬ (33136 ≤ idx ∧ idx < 33268) →
        ¬ (33696 ≤ idx ∧ idx < 33792) →
        ¬ (34592 ≤ idx ∧ idx < 34720) →
        stack1[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 270
          ([.ptr 0 30576, .ptr 0 34592, .val (.int .w64 128#64), .ptr 0 33136, .ptr 0 33169,
            .ptr 0 28496, .val (.int .w64 33#64), .ptr 0 33235, .ptr 0 34864,
            .val (.v128 0#128), .ptr 0 33202, .ptr 0 33664, .val (.int .w64 128#64)].map
              (SymVal.eval (kyberDecNoiseBases envCtx ab)))
          regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 269 [.int .w64 (ab 0 + 34864#64)] regs := by
  let bases := kyberDecNoiseBases envCtx ab
  have hCoinsSplit := coins_split32 hCoinsLen
  have hKnownCoins := fun (bs : List (BitVec 8)) (hL : bs.length = 34800)
      (hC : (bs.drop 26400).take 32 = coins) =>
    known_coins_ok hL (by omega) hCoinsLen hC
  generalize word128OfBytesLE coins 0 = c0 at hCoinsSplit hKnownCoins
  generalize word128OfBytesLE coins 16 = c1 at hCoinsSplit hKnownCoins
  have hSim : ∀ (rv1 : Val),
      (mlkemV5KyberDec_l1.blocks[269]?).bind (fun blk =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 []
        (blk.ops.take 12) [.ptr 0 34864] []).bind fun (e1, w1) =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 [(26400, c0), (26416, c1)]
        (blk.ops.drop 13) (.val rv1 :: e1) []).bind fun (e2, w2) =>
      some (
        (blk.ops[12]?, blk.term),
        (w1, [3, 7, 5].map (symEnvGet e1)),
        writesContainedIn [(14560, 14688), (33136, 33268), (33696, 33792), (34592, 34720)] w2,
        (lookupExactWrite w2 33136 .w128, lookupExactWrite w2 33152 .w128, lookupExactWrite w2 33168 .w8,
         lookupExactWrite w2 33169 .w128, lookupExactWrite w2 33185 .w128, lookupExactWrite w2 33201 .w8,
         lookupExactWrite w2 33202 .w128, lookupExactWrite w2 33218 .w128, lookupExactWrite w2 33234 .w8,
         lookupExactWrite w2 33235 .w128, lookupExactWrite w2 33251 .w128, lookupExactWrite w2 33267 .w8),
        [61, 57, 51, 35, 23, 89, 63, 27, 101, 46, 29, 55, 49].map (symEnvGet e2)
      )) = some (
        (some (.call 0 1 [3, 7, 5]),
          .br 270 [61, 57, 51, 35, 23, 89, 63, 27, 101, 46, 29, 55, 49]),
        ([], [.ptr 0 28496, .val (.int .w64 0#64), .val (.int .w64 2048#64)]),
        true,
        (some (.val (.v128 c0)), some (.val (.v128 c1)), some (.val (.int .w8 4#8)),
         some (.val (.v128 c0)), some (.val (.v128 c1)), some (.val (.int .w8 5#8)),
         some (.val (.v128 c0)), some (.val (.v128 c1)), some (.val (.int .w8 6#8)),
         some (.val (.v128 c0)), some (.val (.v128 c1)), some (.val (.int .w8 7#8))),
        [.ptr 0 30576, .ptr 0 34592, .val (.int .w64 128#64), .ptr 0 33136, .ptr 0 33169,
          .ptr 0 28496, .val (.int .w64 33#64), .ptr 0 33235, .ptr 0 34864,
          .val (.v128 0#128), .ptr 0 33202, .ptr 0 33664, .val (.int .w64 128#64)]
      ) := fun _ => rfl
  rcases Option.bind_eq_some_iff.mp (hSim (.int .w64 0#64)) with ⟨blk, hBlk, hSim0⟩
  refine arm64WpPromotedBlock_step_kept hBlk ?_
  have hArgs0 : ([Val.int .w64 (ab 0 + 34864#64)]).reverse =
      ([SymVal.ptr 0 34864]).map (SymVal.eval bases) := rfl
  rw [hArgs0]
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨e1, w1⟩, hS1, hSim0⟩
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨_, _⟩, _, hEq0⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq0
  rcases hEq0 with ⟨⟨hAt12, hTerm269⟩, ⟨hW1Nil, hC1Sym⟩, _, _, _⟩
  rw [list_split_at_call_opt hAt12]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := stack)
    (known := []) (rw := []) (senv' := e1) (rw' := w1) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (by intro _ _ h; cases h) rfl (by rw [hLen]; exact hS1) ?_
  intro _
  rw [hW1Nil]; dsimp only [applyRevWrites]
  have hC1Args : envGetList (e1.map (SymVal.eval bases)) [3, 7, 5] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 28496), .int .w64 0#64, .int .w64 2048#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC1Sym]; rfl
  refine funcm_step_call_val (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hC1Args ?_
  refine step_memset_2048 hMemset2048 hAb hLen (by omega) ?_
  intro rv1
  let sA := updateBytes stack 28496 (List.replicate 2048 0#8)
  have hLenA : sA.length = 34800 := by
    rw [updateBytes_length (by rw [hLen, List.length_replicate]; omega), hLen]
  have hCoinsA : (sA.drop 26400).take 32 = coins := by
    rw [← hCoins]
    exact list_slice_eq_of_getElem? fun j ha hb =>
      updateBytes_getElem?_of_disjoint (by rw [hLen, List.length_replicate]; omega) (Or.inl (by omega))
  have hSim1 := hSim rv1
  simp only [hBlk, hS1, Option.bind_some] at hSim1
  rcases Option.bind_eq_some_iff.mp hSim1 with ⟨⟨e2, w2⟩, hS2, hEq1⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq1
  rcases hEq1 with ⟨_, _, hCont2,
    ⟨hL4a, hL4b, hL4t, hL5a, hL5b, hL5t, hL6a, hL6b, hL6t, hL7a, hL7b, hL7t⟩, hBrSym⟩
  have hEnv1 : ([rv1].reverse ++ e1.map (SymVal.eval bases)) =
      ((.val rv1 :: e1).map (SymVal.eval bases)) := rfl
  rw [hEnv1]
  have hSp2 : (blk.ops.drop 13).map PromotedOp.orig = (blk.ops.drop 13).map .orig ++ [] := by simp
  rw [hSp2]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := sA)
    (known := [(26400, c0), (26416, c1)]) (rw := []) (senv' := e2) (rw' := w2) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (hKnownCoins sA hLenA hCoinsA) rfl (by rw [hLenA]; exact hS2) ?_
  intro hB2
  let s1 := applyRevWrites bases w2 sA
  have hLen1 : s1.length = 34800 := by rw [applyRevWrites_length hB2, hLenA]
  rw [hTerm269]
  have hBrArgs : envGetList (e2.map (SymVal.eval bases))
      [61, 57, 51, 35, 23, 89, 63, 27, 101, 46, 29, 55, 49] =
      ([.ptr 0 30576, .ptr 0 34592, .val (.int .w64 128#64), .ptr 0 33136, .ptr 0 33169,
        .ptr 0 28496, .val (.int .w64 33#64), .ptr 0 33235, .ptr 0 34864,
        .val (.v128 0#128), .ptr 0 33202, .ptr 0 33664, .val (.int .w64 128#64)].map
          (SymVal.eval bases)) := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hBrSym]
  refine funcm_step_term_br (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hBrArgs ?_
  have hPres : ∀ idx < 34800,
      ¬ (14560 ≤ idx ∧ idx < 14688) → ¬ (28496 ≤ idx ∧ idx < 30544) →
      ¬ (33136 ≤ idx ∧ idx < 33268) → ¬ (33696 ≤ idx ∧ idx < 33792) →
      ¬ (34592 ≤ idx ∧ idx < 34720) → s1[idx]? = stack[idx]? := by
    intro idx hLt h1 h2 h3 h4 h5
    dsimp only [s1, sA]
    rw [applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl|rfl <;> omega),
        updateBytes_getElem?_of_disjoint (by rw [hLen, List.length_replicate]; omega) (by rw [List.length_replicate]; omega)]
  have hMkC : ∀ (off : Nat) (tag : BitVec 8), off + 33 ≤ 34800 →
      lookupExactWrite w2 off .w128 = some (.val (.v128 c0)) →
      lookupExactWrite w2 (off + 16) .w128 = some (.val (.v128 c1)) →
      lookupExactWrite w2 (off + 32) .w8 = some (.val (.int .w8 tag)) →
      (s1.drop off).take 33 = coins ++ [tag] := by
    intro off tag hEnd hL0 hL1 hLt
    have h0 := applyRevWrites_slice_of_lookup (bases := bases) hB2 hL0
    have h1 := applyRevWrites_slice_of_lookup (bases := bases) hB2 hL1
    have h2 := applyRevWrites_slice_of_lookup (bases := bases) hB2 hLt
    have h32 : (s1.drop off).take 32 = coins := by
      rw [show (32 : Nat) = 16 + 16 from rfl, ← slice_append_eq (by omega), h0, h1]
      exact hCoinsSplit
    rw [show (33 : Nat) = 32 + 1 from rfl, ← slice_append_eq (by omega), h32, h2]; rfl
  exact hCont s1 hLen1
    (hMkC 33136 4#8 (by omega) hL4a hL4b hL4t)
    (hMkC 33169 5#8 (by omega) hL5a hL5b hL5t)
    (hMkC 33202 6#8 (by omega) hL6a hL6b hL6t)
    (hMkC 33235 7#8 (by omega) hL7a hL7b hL7t)
    hPres

private theorem b270_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    (hKeccak : KyberDecReencKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hCoinsLen : coins.length = 32)
    (hC4 : (stack.drop 33136).take 33 = coins ++ [4#8])
    (hC5 : (stack.drop 33169).take 33 = coins ++ [5#8])
    (hC6 : (stack.drop 33202).take 33 = coins ++ [6#8])
    (hC7 : (stack.drop 33235).take 33 = coins ++ [7#8])
    (hCont : ∀ stack2 : List (BitVec 8),
      let sh4 := shake256List 128 (coins ++ [4#8])
      let sh5 := shake256List 128 (coins ++ [5#8])
      let sh6 := shake256List 128 (coins ++ [6#8])
      let sh7 := shake256List 128 (coins ++ [7#8])
      stack2.length = 34800 →
      (stack2.drop 30576).take 128 = sh4 →
      (stack2.drop 30704).take 16 = (sh5.drop 0).take 16 →
      (stack2.drop 30720).take 16 = (sh5.drop 16).take 16 →
      (stack2.drop 30768).take 16 = (sh5.drop 64).take 16 →
      (stack2.drop 30784).take 16 = (sh5.drop 80).take 16 →
      (stack2.drop 30800).take 16 = (sh5.drop 96).take 16 →
      (stack2.drop 30816).take 16 = (sh5.drop 112).take 16 →
      (stack2.drop 34016).take 128 = sh6 →
      (stack2.drop 14560).take 128 = sh7 →
      (∀ idx < 34800,
        ¬ (14560 ≤ idx ∧ idx < 14688) →
        ¬ (30576 ≤ idx ∧ idx < 30832) →
        ¬ (33664 ≤ idx ∧ idx < 33792) →
        ¬ (34016 ≤ idx ∧ idx < 34144) →
        ¬ (34592 ≤ idx ∧ idx < 34720) →
        stack2[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack2 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 271
          ([.val (.int .w64 0#64), .ptr 0 30576, .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
            .val (.v128 (word128OfBytesLE sh5 48)),
            .val (.v128 (word128OfBytesLE sh7 64)),
            .val (.v128 (word128OfBytesLE sh5 32))].map
              (SymVal.eval (kyberDecNoiseBases envCtx ab)))
          regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 270
        ([.ptr 0 30576, .ptr 0 34592, .val (.int .w64 128#64), .ptr 0 33136, .ptr 0 33169,
          .ptr 0 28496, .val (.int .w64 33#64), .ptr 0 33235, .ptr 0 34864,
          .val (.v128 0#128), .ptr 0 33202, .ptr 0 33664, .val (.int .w64 128#64)].map
            (SymVal.eval (kyberDecNoiseBases envCtx ab)))
        regs := by
  let bases := kyberDecNoiseBases envCtx ab
  let sh4 := shake256List 128 (coins ++ [4#8])
  let sh5 := shake256List 128 (coins ++ [5#8])
  let sh6 := shake256List 128 (coins ++ [6#8])
  let sh7 := shake256List 128 (coins ++ [7#8])
  have hSh4L : sh4.length = 128 := shake256List_length 128 _
  have hSh5L : sh5.length = 128 := shake256List_length 128 _
  have hSh6L : sh6.length = 128 := shake256List_length 128 _
  have hSh7L : sh7.length = 128 := shake256List_length 128 _
  have hCh4 : ∀ j < 8, Val.encodeLE .w128 (.v128 (word128OfBytesLE sh4 (16 * j))) = (sh4.drop (16 * j)).take 16 :=
    fun j hj => val_encodeLE_w128_chunk (by omega)
  have hCh5 : ∀ j < 8, Val.encodeLE .w128 (.v128 (word128OfBytesLE sh5 (16 * j))) = (sh5.drop (16 * j)).take 16 :=
    fun j hj => val_encodeLE_w128_chunk (by omega)
  have hCh4_0 := hCh4 0 (by omega); have hCh4_1 := hCh4 1 (by omega)
  have hCh4_2 := hCh4 2 (by omega); have hCh4_3 := hCh4 3 (by omega)
  have hCh4_4 := hCh4 4 (by omega); have hCh4_5 := hCh4 5 (by omega)
  have hCh4_6 := hCh4 6 (by omega); have hCh4_7 := hCh4 7 (by omega)
  have hCh5_0 := hCh5 0 (by omega); have hCh5_1 := hCh5 1 (by omega)
  have hCh5_4 := hCh5 4 (by omega); have hCh5_5 := hCh5 5 (by omega)
  have hCh5_6 := hCh5 6 (by omega); have hCh5_7 := hCh5 7 (by omega)
  have hKnownAll : ∀ bs : List (BitVec 8), bs.length = 34800 →
      (bs.drop 34592).take 128 = sh4 → (bs.drop 33664).take 128 = sh5 → (bs.drop 14560).take 128 = sh7 →
      ∀ k w, lookupNat
        [(34592, word128OfBytesLE sh4 0), (34608, word128OfBytesLE sh4 16),
         (34624, word128OfBytesLE sh4 32), (34640, word128OfBytesLE sh4 48),
         (34656, word128OfBytesLE sh4 64), (34672, word128OfBytesLE sh4 80),
         (34688, word128OfBytesLE sh4 96), (34704, word128OfBytesLE sh4 112),
         (33664, word128OfBytesLE sh5 0), (33680, word128OfBytesLE sh5 16),
         (33696, word128OfBytesLE sh5 32), (33712, word128OfBytesLE sh5 48),
         (33728, word128OfBytesLE sh5 64), (33744, word128OfBytesLE sh5 80),
         (33760, word128OfBytesLE sh5 96), (33776, word128OfBytesLE sh5 112),
         (14624, word128OfBytesLE sh7 64)] k = some w →
        k + 16 ≤ bs.length ∧ (bs.drop k).take 16 = Val.encodeLE .w128 (.v128 w) := by
    intro bs hL hS4 hS5 hS7
    exact known_cons_ok (chunk16_of_slice128 (j := 0) hL (by omega) hSh4L hS4 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 1) hL (by omega) hSh4L hS4 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 2) hL (by omega) hSh4L hS4 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 3) hL (by omega) hSh4L hS4 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 4) hL (by omega) hSh4L hS4 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 5) hL (by omega) hSh4L hS4 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 6) hL (by omega) hSh4L hS4 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 7) hL (by omega) hSh4L hS4 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 0) hL (by omega) hSh5L hS5 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 1) hL (by omega) hSh5L hS5 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 2) hL (by omega) hSh5L hS5 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 3) hL (by omega) hSh5L hS5 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 4) hL (by omega) hSh5L hS5 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 5) hL (by omega) hSh5L hS5 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 6) hL (by omega) hSh5L hS5 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 7) hL (by omega) hSh5L hS5 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 4) hL (by omega) hSh7L hS7 (by omega)) <|
      (by intro _ _ h; cases h)
  generalize hU5_2 : word128OfBytesLE sh5 32 = u5_2 at hKnownAll
  generalize hU5_3 : word128OfBytesLE sh5 48 = u5_3 at hKnownAll
  generalize hU7_4 : word128OfBytesLE sh7 64 = u7_4 at hKnownAll
  generalize word128OfBytesLE sh4 0 = u4_0 at hKnownAll hCh4_0
  generalize word128OfBytesLE sh4 16 = u4_1 at hKnownAll hCh4_1
  generalize word128OfBytesLE sh4 32 = u4_2 at hKnownAll hCh4_2
  generalize word128OfBytesLE sh4 48 = u4_3 at hKnownAll hCh4_3
  generalize word128OfBytesLE sh4 64 = u4_4 at hKnownAll hCh4_4
  generalize word128OfBytesLE sh4 80 = u4_5 at hKnownAll hCh4_5
  generalize word128OfBytesLE sh4 96 = u4_6 at hKnownAll hCh4_6
  generalize word128OfBytesLE sh4 112 = u4_7 at hKnownAll hCh4_7
  generalize word128OfBytesLE sh5 0 = u5_0 at hKnownAll hCh5_0
  generalize word128OfBytesLE sh5 16 = u5_1 at hKnownAll hCh5_1
  generalize word128OfBytesLE sh5 64 = u5_4 at hKnownAll hCh5_4
  generalize word128OfBytesLE sh5 80 = u5_5 at hKnownAll hCh5_5
  generalize word128OfBytesLE sh5 96 = u5_6 at hKnownAll hCh5_6
  generalize word128OfBytesLE sh5 112 = u5_7 at hKnownAll hCh5_7
  let sargs270 : List SymVal :=
    [.ptr 0 30576, .ptr 0 34592, .val (.int .w64 128#64), .ptr 0 33136, .ptr 0 33169,
     .ptr 0 28496, .val (.int .w64 33#64), .ptr 0 33235, .ptr 0 34864,
     .val (.v128 0#128), .ptr 0 33202, .ptr 0 33664, .val (.int .w64 128#64)]
  let knownAll :=
    [(34592, u4_0), (34608, u4_1), (34624, u4_2), (34640, u4_3),
     (34656, u4_4), (34672, u4_5), (34688, u4_6), (34704, u4_7),
     (33664, u5_0), (33680, u5_1), (33696, u5_2), (33712, u5_3),
     (33728, u5_4), (33744, u5_5), (33760, u5_6), (33776, u5_7),
     (14624, u7_4)]
  have hSim : ∀ (rv1 rv2 : Val),
      (mlkemV5KyberDec_l1.blocks[270]?).bind (fun blk =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 []
        (blk.ops.take 28) sargs270.reverse []).bind fun (e1, wr1) =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 []
        ((blk.ops.drop 29).take 24) (.val rv1 :: e1) []).bind fun (e2, wr2) =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 knownAll
        (blk.ops.drop 54) (.val rv2 :: e2) []).bind fun (e3, wr3) =>
      some (
        (blk.ops[28]?, blk.ops[53]?, blk.term),
        ([26, 25, 24, 15, 14].map (symEnvGet e1), [14, 12, 7, 9, 5].map (symEnvGet e2)),
        (lookupExactWrite wr1 30576 .w64, lookupExactWrite wr1 30584 .w64,
         lookupExactWrite wr1 30592 .w64, lookupExactWrite wr1 30600 .w64,
         writesContainedIn [(30576, 30608), (33664, 33696), (34016, 34144)] wr1),
        (lookupExactWrite wr2 30576 .w64, lookupExactWrite wr2 30584 .w64,
         lookupExactWrite wr2 30592 .w64, lookupExactWrite wr2 30600 .w64,
         writesContainedIn [(30576, 30608)] wr2),
        ((lookupExactWrite wr3 30576 .w128, lookupExactWrite wr3 30592 .w128,
          lookupExactWrite wr3 30608 .w128, lookupExactWrite wr3 30624 .w128,
          lookupExactWrite wr3 30640 .w128, lookupExactWrite wr3 30656 .w128,
          lookupExactWrite wr3 30672 .w128, lookupExactWrite wr3 30688 .w128),
         (lookupExactWrite wr3 30704 .w128, lookupExactWrite wr3 30720 .w128,
          lookupExactWrite wr3 30768 .w128, lookupExactWrite wr3 30784 .w128,
          lookupExactWrite wr3 30800 .w128, lookupExactWrite wr3 30816 .w128),
         writesContainedIn [(30576, 30832)] wr3),
        [42, 37, 97, 55, 94, 1, 45, 4].map (symEnvGet e3)
      )) = some (
        (some (.call 16 3 [26, 25, 24, 15, 14]), some (.call 16 3 [14, 12, 7, 9, 5]),
          .br 271 [42, 37, 97, 55, 94, 1, 45, 4]),
        ([.ptr 0 30576, .ptr 0 34592, .val (.int .w64 128#64), .ptr 0 33664, .val (.int .w64 128#64)],
         [.ptr 0 30576, .ptr 0 34016, .val (.int .w64 128#64), .ptr 0 14560, .val (.int .w64 128#64)]),
        (some (.ptr 0 33136), some (.val (.int .w64 33#64)), some (.ptr 0 33169),
         some (.val (.int .w64 33#64)), true),
        (some (.ptr 0 33202), some (.val (.int .w64 33#64)), some (.ptr 0 33235),
         some (.val (.int .w64 33#64)), true),
        ((some (.val (.v128 u4_0)), some (.val (.v128 u4_1)),
          some (.val (.v128 u4_2)), some (.val (.v128 u4_3)),
          some (.val (.v128 u4_4)), some (.val (.v128 u4_5)),
          some (.val (.v128 u4_6)), some (.val (.v128 u4_7))),
         (some (.val (.v128 u5_0)), some (.val (.v128 u5_1)),
          some (.val (.v128 u5_4)), some (.val (.v128 u5_5)),
          some (.val (.v128 u5_6)), some (.val (.v128 u5_7))),
         true),
        [.val (.int .w64 0#64), .ptr 0 30576, .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
         .val (.v128 u5_3), .val (.v128 u7_4), .val (.v128 u5_2)]
      ) := fun _ _ => rfl
  rcases Option.bind_eq_some_iff.mp (hSim (.int .w64 0#64) (.int .w64 0#64)) with ⟨blk, hBlk, hSim0⟩
  refine arm64WpPromotedBlock_step_kept hBlk ?_
  have hRev : (sargs270.map (SymVal.eval bases)).reverse = sargs270.reverse.map (SymVal.eval bases) :=
    (List.map_reverse).symm
  rw [hRev]
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨e1, wr1⟩, hS1, hSim0⟩
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨_, _⟩, _, hSim0⟩
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨_, _⟩, _, hEq0⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq0
  rcases hEq0 with ⟨⟨hAt28, hAt53, hTerm270⟩, ⟨hC1Sym, _⟩, ⟨hD1a, hD1b, hD1c, hD1d, hCont1⟩, _, _, _⟩
  rw [list_split_at_call_opt hAt28]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := stack)
    (known := []) (rw := []) (senv' := e1) (rw' := wr1) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (by intro _ _ h; cases h) rfl (by rw [hLen]; exact hS1) ?_
  intro hB1
  let sA := applyRevWrites bases wr1 stack
  have hLenA : sA.length = 34800 := by rw [applyRevWrites_length hB1, hLen]
  have hC1Args : envGetList (e1.map (SymVal.eval bases)) [26, 25, 24, 15, 14] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 30576), .int .w64 (ab 0 + BitVec.ofNat 64 34592),
       .int .w64 128#64, .int .w64 (ab 0 + BitVec.ofNat 64 33664), .int .w64 128#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC1Sym]; rfl
  refine funcm_step_call_val (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hC1Args ?_
  have hPres1 : ∀ off len, (∀ j, off ≤ j → j < off + len →
      (∀ r ∈ [(30576, 30608), (33664, 33696), (34016, 34144)], j < r.1 ∨ r.2 ≤ j)) →
      (sA.drop off).take len = (stack.drop off).take len := fun off len h =>
    list_slice_eq_of_getElem? fun j ha hb => applyRevWrites_getElem?_outside hB1 hCont1 (h j ha hb)
  refine step_keccak2_distinct (msg0 := coins ++ [4#8]) (msg1 := coins ++ [5#8])
    hKeccak hAb hLenA
    (by rw [List.length_append, hCoinsLen]; rfl) (by rw [List.length_append, hCoinsLen]; rfl)
    (applyRevWrites_desc32 rfl hLen (by omega) hB1 hD1a hD1b hD1c hD1d)
    (by rw [hPres1 33136 33 (by intro j ha hb r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega), hC4])
    (by rw [hPres1 33169 33 (by intro j ha hb r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega), hC5])
    (segs := [(30576, 32), (33136, 33), (33169, 33), (33664, 128), (34592, 128)])
    rfl (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  intro rv1
  let sB := updateBytes (updateBytes sA 34592 sh4) 33664 sh5
  have hLenB1 : (updateBytes sA 34592 sh4).length = 34800 := by rw [updateBytes_length (by omega), hLenA]
  have hLenB : sB.length = 34800 := by rw [updateBytes_length (by omega), hLenB1]
  have hSim1 := hSim rv1 (.int .w64 0#64)
  simp only [hBlk, hS1, Option.bind_some] at hSim1
  rcases Option.bind_eq_some_iff.mp hSim1 with ⟨⟨e2, wr2⟩, hS2, hSim1'⟩
  rcases Option.bind_eq_some_iff.mp hSim1' with ⟨⟨_, _⟩, _, hEq1⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq1
  rcases hEq1 with ⟨_, ⟨_, hC2Sym⟩, _, ⟨hD2a, hD2b, hD2c, hD2d, hCont2⟩, _, _⟩
  rw [list_split_at_call_drop (k := 29) (n := 24) (m := 54) rfl hAt53]
  have hEnv1 : ([rv1].reverse ++ e1.map (SymVal.eval bases)) =
      ((.val rv1 :: e1).map (SymVal.eval bases)) := rfl
  rw [hEnv1]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := sB)
    (known := []) (rw := []) (senv' := e2) (rw' := wr2) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (by intro _ _ h; cases h) rfl (by rw [hLenB]; exact hS2) ?_
  intro hB2
  let sC := applyRevWrites bases wr2 sB
  have hLenC : sC.length = 34800 := by rw [applyRevWrites_length hB2, hLenB]
  have hC2Args : envGetList (e2.map (SymVal.eval bases)) [14, 12, 7, 9, 5] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 30576), .int .w64 (ab 0 + BitVec.ofNat 64 34016),
       .int .w64 128#64, .int .w64 (ab 0 + BitVec.ofNat 64 14560), .int .w64 128#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC2Sym]; rfl
  refine funcm_step_call_val (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hC2Args ?_
  have hC6_C : (sC.drop 33202).take 33 = coins ++ [6#8] := by
    rw [← hC6]; exact list_slice_eq_of_getElem? fun j ha hb => by
      dsimp only [sC, sB, sA]
      rw [applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; subst hr; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenB1, hSh5L]; omega) (by rw [hSh5L]; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenA, hSh4L]; omega) (by rw [hSh4L]; omega),
          applyRevWrites_getElem?_outside hB1 hCont1 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega)]
  have hC7_C : (sC.drop 33235).take 33 = coins ++ [7#8] := by
    rw [← hC7]; exact list_slice_eq_of_getElem? fun j ha hb => by
      dsimp only [sC, sB, sA]
      rw [applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; subst hr; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenB1, hSh5L]; omega) (by rw [hSh5L]; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenA, hSh4L]; omega) (by rw [hSh4L]; omega),
          applyRevWrites_getElem?_outside hB1 hCont1 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega)]
  refine step_keccak2_distinct (msg0 := coins ++ [6#8]) (msg1 := coins ++ [7#8])
    hKeccak hAb hLenC
    (by rw [List.length_append, hCoinsLen]; rfl) (by rw [List.length_append, hCoinsLen]; rfl)
    (applyRevWrites_desc32 rfl hLenB (by omega) hB2 hD2a hD2b hD2c hD2d)
    hC6_C hC7_C
    (segs := [(14560, 128), (30576, 32), (33202, 33), (33235, 33), (34016, 128)])
    rfl (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  intro rv2
  let sD := updateBytes (updateBytes sC 34016 sh6) 14560 sh7
  have hLenD1 : (updateBytes sC 34016 sh6).length = 34800 := by rw [updateBytes_length (by omega), hLenC]
  have hLenD : sD.length = 34800 := by rw [updateBytes_length (by omega), hLenD1]
  have hSh4D : (sD.drop 34592).take 128 = sh4 := by
    rw [list_slice_eq_of_getElem? (ys := updateBytes sA 34592 sh4) fun j ha hb => by
      dsimp only [sD, sC, sB]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLenD1, hSh7L]; omega) (by rw [hSh7L]; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenC, hSh6L]; omega) (by rw [hSh6L]; omega),
          applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; subst hr; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenB1, hSh5L]; omega) (by rw [hSh5L]; omega)]]
    simpa [hSh4L] using updateBytes_slice_eq (bs := sA) (off := 34592) (patch := sh4) (by omega)
  have hSh5D : (sD.drop 33664).take 128 = sh5 := by
    rw [list_slice_eq_of_getElem? (ys := sB) fun j ha hb => by
      dsimp only [sD, sC]
      rw [updateBytes_getElem?_of_disjoint (by rw [hLenD1, hSh7L]; omega) (by rw [hSh7L]; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenC, hSh6L]; omega) (by rw [hSh6L]; omega),
          applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; subst hr; omega)]]
    simpa [hSh5L] using updateBytes_slice_eq (bs := updateBytes sA 34592 sh4) (off := 33664) (patch := sh5) (by omega)
  have hSh7D : (sD.drop 14560).take 128 = sh7 := by
    simpa [hSh7L] using updateBytes_slice_eq (bs := updateBytes sC 34016 sh6) (off := 14560) (patch := sh7) (by omega)
  have hSim2 := hSim rv1 rv2
  simp only [hBlk, hS1, hS2, Option.bind_some] at hSim2
  rcases Option.bind_eq_some_iff.mp hSim2 with ⟨⟨e3, wr3⟩, hS3, hEq2⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq2
  rcases hEq2 with ⟨_, _, _, _,
    ⟨⟨h4_0, h4_1, h4_2, h4_3, h4_4, h4_5, h4_6, h4_7⟩,
     ⟨h5_0, h5_1, h5_4, h5_5, h5_6, h5_7⟩, hCont3⟩, hBrSym⟩
  have hEnv2 : ([rv2].reverse ++ e2.map (SymVal.eval bases)) =
      ((.val rv2 :: e2).map (SymVal.eval bases)) := rfl
  rw [hEnv2]
  have hSp3 : (blk.ops.drop 54).map PromotedOp.orig = (blk.ops.drop 54).map .orig ++ [] := by simp
  rw [hSp3]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := sD)
    (known := knownAll) (rw := []) (senv' := e3) (rw' := wr3) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (hKnownAll sD hLenD hSh4D hSh5D hSh7D) rfl (by rw [hLenD]; exact hS3) ?_
  intro hB3
  let s2 := applyRevWrites bases wr3 sD
  have hLen2 : s2.length = 34800 := by rw [applyRevWrites_length hB3, hLenD]
  rw [hTerm270]
  have hBrArgs : envGetList (e3.map (SymVal.eval bases)) [42, 37, 97, 55, 94, 1, 45, 4] =
      ([.val (.int .w64 0#64), .ptr 0 30576, .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
        .val (.v128 u5_3), .val (.v128 u7_4), .val (.v128 u5_2)].map (SymVal.eval bases)) := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hBrSym]
  refine funcm_step_term_br (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hBrArgs ?_
  have hSh4_out : (s2.drop 30576).take 128 = sh4 :=
    slice128_eq_of_chunks8 hLen2 (by omega) hSh4L
      (by rw [← hCh4_0]; exact applyRevWrites_slice_of_lookup hB3 h4_0)
      (by rw [← hCh4_1]; exact applyRevWrites_slice_of_lookup hB3 h4_1)
      (by rw [← hCh4_2]; exact applyRevWrites_slice_of_lookup hB3 h4_2)
      (by rw [← hCh4_3]; exact applyRevWrites_slice_of_lookup hB3 h4_3)
      (by rw [← hCh4_4]; exact applyRevWrites_slice_of_lookup hB3 h4_4)
      (by rw [← hCh4_5]; exact applyRevWrites_slice_of_lookup hB3 h4_5)
      (by rw [← hCh4_6]; exact applyRevWrites_slice_of_lookup hB3 h4_6)
      (by rw [← hCh4_7]; exact applyRevWrites_slice_of_lookup hB3 h4_7)
  have hSh6_2 : (s2.drop 34016).take 128 = sh6 := by
    rw [list_slice_eq_of_getElem? (ys := updateBytes sC 34016 sh6) fun j ha hb => by
      dsimp only [s2, sD]
      rw [applyRevWrites_getElem?_outside hB3 hCont3 (by intro r hr; simp at hr; subst hr; omega),
          updateBytes_getElem?_of_disjoint (by rw [hLenD1, hSh7L]; omega) (by rw [hSh7L]; omega)]]
    simpa [hSh6L] using updateBytes_slice_eq (bs := sC) (off := 34016) (patch := sh6) (by omega)
  have hSh7_2 : (s2.drop 14560).take 128 = sh7 := by
    rw [← hSh7D]
    exact list_slice_eq_of_getElem? fun j ha hb =>
      applyRevWrites_getElem?_outside hB3 hCont3 (by intro r hr; simp at hr; subst hr; omega)
  have hPres : ∀ idx < 34800,
      ¬ (14560 ≤ idx ∧ idx < 14688) → ¬ (30576 ≤ idx ∧ idx < 30832) →
      ¬ (33664 ≤ idx ∧ idx < 33792) → ¬ (34016 ≤ idx ∧ idx < 34144) →
      ¬ (34592 ≤ idx ∧ idx < 34720) → s2[idx]? = stack[idx]? := by
    intro idx hLt h1 h2 h3 h4 h5
    dsimp only [s2, sD, sC, sB, sA]
    rw [applyRevWrites_getElem?_outside hB3 hCont3 (by intro r hr; simp at hr; subst hr; omega),
        updateBytes_getElem?_of_disjoint (by rw [hLenD1, hSh7L]; omega) (by rw [hSh7L]; omega),
        updateBytes_getElem?_of_disjoint (by rw [hLenC, hSh6L]; omega) (by rw [hSh6L]; omega),
        applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; subst hr; omega),
        updateBytes_getElem?_of_disjoint (by rw [hLenB1, hSh5L]; omega) (by rw [hSh5L]; omega),
        updateBytes_getElem?_of_disjoint (by rw [hLenA, hSh4L]; omega) (by rw [hSh4L]; omega),
        applyRevWrites_getElem?_outside hB1 hCont1 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega)]
  have hCont' := hCont s2 hLen2 hSh4_out
    (by rw [← hCh5_0]; exact applyRevWrites_slice_of_lookup hB3 h5_0)
    (by rw [← hCh5_1]; exact applyRevWrites_slice_of_lookup hB3 h5_1)
    (by rw [← hCh5_4]; exact applyRevWrites_slice_of_lookup hB3 h5_4)
    (by rw [← hCh5_5]; exact applyRevWrites_slice_of_lookup hB3 h5_5)
    (by rw [← hCh5_6]; exact applyRevWrites_slice_of_lookup hB3 h5_6)
    (by rw [← hCh5_7]; exact applyRevWrites_slice_of_lookup hB3 h5_7)
    hSh6_2 hSh7_2 hPres
  rw [hU5_3, hU7_4, hU5_2] at hCont'
  exact hCont'

private theorem b280_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    (hKeccak : KyberDecReencKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hLen : stack.length = 34800)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 26400).take 32 = coins)
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 34800 →
      (stack1.drop 34592).take 128 = shake256List 128 (coins ++ [8#8]) →
      (∀ idx < 34800,
        ¬ (14560 ≤ idx ∧ idx < 14688) →
        ¬ (14928 ≤ idx ∧ idx < 15072) →
        ¬ (26432 ≤ idx ∧ idx < 26433) →
        ¬ (30576 ≤ idx ∧ idx < 30704) →
        ¬ (33136 ≤ idx ∧ idx < 33168) →
        ¬ (34592 ≤ idx ∧ idx < 34720) →
        stack1[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
          post tailPost 281
          ([.val (.int .w64 0#64), .ptr 0 34592, .ptr 0 14560, .ptr 0 34864,
            .val (.v128 0#128)].map (SymVal.eval (kyberDecNoiseBases envCtx ab)))
          regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1 (keptAllocaPlan 34800)
        post tailPost 280 [.int .w64 (ab 0 + 34864#64)] regs := by
  let bases := kyberDecNoiseBases envCtx ab
  let sh8 := shake256List 128 (coins ++ [8#8])
  have hSh8L : sh8.length = 128 := shake256List_length 128 _
  have hCh8 : ∀ j < 8, Val.encodeLE .w128 (.v128 (word128OfBytesLE sh8 (16 * j))) = (sh8.drop (16 * j)).take 16 :=
    fun j hj => val_encodeLE_w128_chunk (by omega)
  have hCh8_0 := hCh8 0 (by omega); have hCh8_1 := hCh8 1 (by omega)
  have hCh8_2 := hCh8 2 (by omega); have hCh8_3 := hCh8 3 (by omega)
  have hCh8_4 := hCh8 4 (by omega); have hCh8_5 := hCh8 5 (by omega)
  have hCh8_6 := hCh8 6 (by omega); have hCh8_7 := hCh8 7 (by omega)
  have hKnownSh8 : ∀ bs : List (BitVec 8), bs.length = 34800 → (bs.drop 30576).take 128 = sh8 →
      ∀ k w, lookupNat
        [(30576, word128OfBytesLE sh8 0), (30592, word128OfBytesLE sh8 16),
         (30608, word128OfBytesLE sh8 32), (30624, word128OfBytesLE sh8 48),
         (30640, word128OfBytesLE sh8 64), (30656, word128OfBytesLE sh8 80),
         (30672, word128OfBytesLE sh8 96), (30688, word128OfBytesLE sh8 112)] k = some w →
        k + 16 ≤ bs.length ∧ (bs.drop k).take 16 = Val.encodeLE .w128 (.v128 w) := by
    intro bs hL hS8
    exact known_cons_ok (chunk16_of_slice128 (j := 0) hL (by omega) hSh8L hS8 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 1) hL (by omega) hSh8L hS8 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 2) hL (by omega) hSh8L hS8 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 3) hL (by omega) hSh8L hS8 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 4) hL (by omega) hSh8L hS8 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 5) hL (by omega) hSh8L hS8 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 6) hL (by omega) hSh8L hS8 (by omega)) <|
      known_cons_ok (chunk16_of_slice128 (j := 7) hL (by omega) hSh8L hS8 (by omega)) <|
      (by intro _ _ h; cases h)
  generalize word128OfBytesLE sh8 0 = u0 at hKnownSh8 hCh8_0
  generalize word128OfBytesLE sh8 16 = u1 at hKnownSh8 hCh8_1
  generalize word128OfBytesLE sh8 32 = u2 at hKnownSh8 hCh8_2
  generalize word128OfBytesLE sh8 48 = u3 at hKnownSh8 hCh8_3
  generalize word128OfBytesLE sh8 64 = u4 at hKnownSh8 hCh8_4
  generalize word128OfBytesLE sh8 80 = u5 at hKnownSh8 hCh8_5
  generalize word128OfBytesLE sh8 96 = u6 at hKnownSh8 hCh8_6
  generalize word128OfBytesLE sh8 112 = u7 at hKnownSh8 hCh8_7
  let knownSh8 := [(30576, u0), (30592, u1), (30608, u2), (30624, u3),
                   (30640, u4), (30656, u5), (30672, u6), (30688, u7)]
  have hSim : ∀ (rv1 : Val),
      (mlkemV5KyberDec_l1.blocks[280]?).bind (fun blk =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 []
        (blk.ops.take 63) [.ptr 0 34864] []).bind fun (e1, wr1) =>
      (stepExactOps kyberDecNoiseSymMap kyberDecAllocaMap 34800 knownSh8
        (blk.ops.drop 64) (.val rv1 :: e1) []).bind fun (e2, wr2) =>
      some (
        (blk.ops[63]?, blk.term),
        [27, 22, 15, 17, 13].map (symEnvGet e1),
        (lookupExactWrite wr1 33136 .w64, lookupExactWrite wr1 33144 .w64,
         lookupExactWrite wr1 33152 .w64, lookupExactWrite wr1 33160 .w64,
         lookupExactWrite wr1 26432 .w8,
         writesContainedIn [(26432, 26433), (30576, 30704), (33136, 33168)] wr1),
        ((lookupExactWrite wr2 34592 .w128, lookupExactWrite wr2 34608 .w128,
          lookupExactWrite wr2 34624 .w128, lookupExactWrite wr2 34640 .w128,
          lookupExactWrite wr2 34656 .w128, lookupExactWrite wr2 34672 .w128,
          lookupExactWrite wr2 34688 .w128, lookupExactWrite wr2 34704 .w128),
         writesContainedIn [(14928, 15072), (34592, 34720)] wr2),
        [30, 28, 50, 91, 10].map (symEnvGet e2)
      )) = some (
        (some (.call 16 3 [27, 22, 15, 17, 13]), .br 281 [30, 28, 50, 91, 10]),
        [.ptr 0 33136, .ptr 0 30576, .val (.int .w64 128#64), .ptr 0 14560, .val (.int .w64 128#64)],
        (some (.ptr 0 26400), some (.val (.int .w64 33#64)), some (.ptr 0 26400),
         some (.val (.int .w64 33#64)), some (.val (.int .w8 8#8)), true),
        ((some (.val (.v128 u0)), some (.val (.v128 u1)),
          some (.val (.v128 u2)), some (.val (.v128 u3)),
          some (.val (.v128 u4)), some (.val (.v128 u5)),
          some (.val (.v128 u6)), some (.val (.v128 u7))), true),
        [.val (.int .w64 0#64), .ptr 0 34592, .ptr 0 14560, .ptr 0 34864, .val (.v128 0#128)]
      ) := fun _ => rfl
  rcases Option.bind_eq_some_iff.mp (hSim (.int .w64 0#64)) with ⟨blk, hBlk, hSim0⟩
  refine arm64WpPromotedBlock_step_kept hBlk ?_
  have hArgs0 : ([Val.int .w64 (ab 0 + 34864#64)]).reverse =
      ([SymVal.ptr 0 34864]).map (SymVal.eval bases) := rfl
  rw [hArgs0]
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨e1, wr1⟩, hS1, hSim0⟩
  rcases Option.bind_eq_some_iff.mp hSim0 with ⟨⟨_, _⟩, _, hEq0⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq0
  rcases hEq0 with ⟨⟨hAt63, hTerm280⟩, hC1Sym, ⟨hDa, hDb, hDc, hDd, hTag8, hCont1⟩, _, _⟩
  rw [list_split_at_call_opt hAt63]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := stack)
    (known := []) (rw := []) (senv' := e1) (rw' := wr1) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (by intro _ _ h; cases h) rfl (by rw [hLen]; exact hS1) ?_
  intro hB1
  let sA := applyRevWrites bases wr1 stack
  have hLenA : sA.length = 34800 := by rw [applyRevWrites_length hB1, hLen]
  have hC1Args : envGetList (e1.map (SymVal.eval bases)) [27, 22, 15, 17, 13] =
      [.int .w64 (ab 0 + BitVec.ofNat 64 33136), .int .w64 (ab 0 + BitVec.ofNat 64 30576),
       .int .w64 128#64, .int .w64 (ab 0 + BitVec.ofNat 64 14560), .int .w64 128#64] := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hC1Sym]; rfl
  refine funcm_step_call_val (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hC1Args ?_
  have hC8_A : (sA.drop 26400).take 33 = coins ++ [8#8] := by
    have h32 : (sA.drop 26400).take 32 = coins := by
      rw [← hCoins]
      exact list_slice_eq_of_getElem? fun j ha hb =>
        applyRevWrites_getElem?_outside hB1 hCont1 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega)
    have h1 := applyRevWrites_slice_of_lookup (bases := bases) hB1 hTag8
    rw [show (33 : Nat) = 32 + 1 from rfl, ← slice_append_eq (by omega), h32, h1]; rfl
  refine step_keccak2_aliased (msg := coins ++ [8#8]) hKeccak hAb hLenA
    (by rw [List.length_append, hCoinsLen]; rfl)
    (applyRevWrites_desc32 rfl hLen (by omega) hB1 hDa hDb hDc hDd)
    hC8_A
    (segs := [(14560, 128), (26400, 33), (30576, 128), (33136, 32)])
    rfl (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
  intro rv1
  let sB := updateBytes (updateBytes sA 30576 sh8) 14560 sh8
  have hLenB1 : (updateBytes sA 30576 sh8).length = 34800 := by rw [updateBytes_length (by omega), hLenA]
  have hLenB : sB.length = 34800 := by rw [updateBytes_length (by omega), hLenB1]
  have hSh8B : (sB.drop 30576).take 128 = sh8 := by
    rw [list_slice_eq_of_getElem? (ys := updateBytes sA 30576 sh8) fun j ha hb =>
      updateBytes_getElem?_of_disjoint (by rw [hLenB1, hSh8L]; omega) (by rw [hSh8L]; omega)]
    simpa [hSh8L] using updateBytes_slice_eq (bs := sA) (off := 30576) (patch := sh8) (by omega)
  have hSim1 := hSim rv1
  simp only [hBlk, hS1, Option.bind_some] at hSim1
  rcases Option.bind_eq_some_iff.mp hSim1 with ⟨⟨e2, wr2⟩, hS2, hEq1⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq1
  rcases hEq1 with ⟨_, _, _, ⟨⟨h8_0, h8_1, h8_2, h8_3, h8_4, h8_5, h8_6, h8_7⟩, hCont2⟩, hBrSym⟩
  have hEnv1 : ([rv1].reverse ++ e1.map (SymVal.eval bases)) =
      ((.val rv1 :: e1).map (SymVal.eval bases)) := rfl
  rw [hEnv1]
  have hSp2 : (blk.ops.drop 64).map PromotedOp.orig = (blk.ops.drop 64).map .orig ++ [] := by simp
  rw [hSp2]
  refine arm64WpFuncM_of_stepExactOps (ab := ab) (bases := bases) (bs := sB)
    (known := knownSh8) (rw := []) (senv' := e2) (rw' := wr2) rfl
    (kyberDecNoiseSymMap_ok envCtx ab) (kyberDecAllocaMap_ok envCtx ab)
    (by omega) (hKnownSh8 sB hLenB hSh8B) rfl (by rw [hLenB]; exact hS2) ?_
  intro hB2
  let s1 := applyRevWrites bases wr2 sB
  have hLen1 : s1.length = 34800 := by rw [applyRevWrites_length hB2, hLenB]
  rw [hTerm280]
  have hBrArgs : envGetList (e2.map (SymVal.eval bases)) [30, 28, 50, 91, 10] =
      ([.val (.int .w64 0#64), .ptr 0 34592, .ptr 0 14560, .ptr 0 34864, .val (.v128 0#128)].map
        (SymVal.eval bases)) := by
    rw [MlKemV5BufSim.envGetList_map_symVal, hBrSym]
  refine funcm_step_term_br (A := arm64V4Arch) (envCtx := envCtx) (cfg := cfg)
    (onExit := fun o _ => onExit o) hBrArgs ?_
  have hSh8_out : (s1.drop 34592).take 128 = sh8 :=
    slice128_eq_of_chunks8 hLen1 (by omega) hSh8L
      (by rw [← hCh8_0]; exact applyRevWrites_slice_of_lookup hB2 h8_0)
      (by rw [← hCh8_1]; exact applyRevWrites_slice_of_lookup hB2 h8_1)
      (by rw [← hCh8_2]; exact applyRevWrites_slice_of_lookup hB2 h8_2)
      (by rw [← hCh8_3]; exact applyRevWrites_slice_of_lookup hB2 h8_3)
      (by rw [← hCh8_4]; exact applyRevWrites_slice_of_lookup hB2 h8_4)
      (by rw [← hCh8_5]; exact applyRevWrites_slice_of_lookup hB2 h8_5)
      (by rw [← hCh8_6]; exact applyRevWrites_slice_of_lookup hB2 h8_6)
      (by rw [← hCh8_7]; exact applyRevWrites_slice_of_lookup hB2 h8_7)
  have hPres : ∀ idx < 34800,
      ¬ (14560 ≤ idx ∧ idx < 14688) → ¬ (14928 ≤ idx ∧ idx < 15072) →
      ¬ (26432 ≤ idx ∧ idx < 26433) → ¬ (30576 ≤ idx ∧ idx < 30704) →
      ¬ (33136 ≤ idx ∧ idx < 33168) → ¬ (34592 ≤ idx ∧ idx < 34720) →
      s1[idx]? = stack[idx]? := by
    intro idx hLt h1 h2 h3 h4 h5 h6
    dsimp only [s1, sB, sA]
    rw [applyRevWrites_getElem?_outside hB2 hCont2 (by intro r hr; simp at hr; rcases hr with rfl|rfl <;> omega),
        updateBytes_getElem?_of_disjoint (by rw [hLenB1, hSh8L]; omega) (by rw [hSh8L]; omega),
        updateBytes_getElem?_of_disjoint (by rw [hLenA, hSh8L]; omega) (by rw [hSh8L]; omega),
        applyRevWrites_getElem?_outside hB1 hCont1 (by intro r hr; simp at hr; rcases hr with rfl|rfl|rfl <;> omega)]
  exact hCont s1 hLen1 hSh8_out hPres

/-! ## Section 4: Shared `BufReaches` / `Poly16` / CBD2 Bridges & Island B2 (`b281..b287` → `b288`) -/

private theorem init_chunk16_noConst {base : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {f : Nat → BitVec 128} (hB : bs.length ≤ 2 ^ 64)
    (hC : ∀ k, 16 * k + 16 ≤ bs.length →
      (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k))) :
    SymBuf.Matches { base := base, len := bs.length, dq := dq, chunk16 := some f }
      (.init base dq bs) :=
  ⟨bs, rfl, rfl, hB, fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ k h _ hLt => (by cases h; exact hC k hLt)⟩

private theorem lookupNat_none_of_all {α : Type} :
    ∀ (l : List (Nat × α)) (key : Nat),
      l.all (fun p => !Nat.beq p.1 key) = true → lookupNat l key = none
  | [], _, _ => rfl
  | (k, v) :: rest, key, hAll => by
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hAll
      simp only [lookupNat, hAll.1, Bool.false_eq_true, ↓reduceIte]
      exact lookupNat_none_of_all rest key hAll.2

private theorem stack_getElem?_eq_of_chunk16
    {sb : SymBuf} {base : BitVec 64} {dq : Dfrac} {stack stack' : List (BitVec 8)}
    {f : Nat → BitVec 128} {idx : Nat}
    (hM : sb.Matches (.init base dq stack'))
    (hCh : sb.chunk16 = some f)
    (hOrig : ∀ k, 16 * k + 16 ≤ sb.len →
      (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k)))
    (hMod16 : sb.len % 16 = 0)
    (hIdx : idx < sb.len)
    (hMiss : lookupNat sb.cache16 (16 * (idx / 16)) = none) :
    stack'[idx]? = stack[idx]? := by
  have hkLt : 16 * (idx / 16) + 16 ≤ sb.len := by omega
  have hNew := hM.get_chunk16 hCh hMiss hkLt
  have hOld := hOrig (idx / 16) hkLt
  have hEq : (stack'.drop (16 * (idx / 16))).take 16 = (stack.drop (16 * (idx / 16))).take 16 :=
    hNew.trans hOld.symm
  have hAt := congrArg (fun l => l[idx % 16]?) hEq
  have hR : idx % 16 < 16 := Nat.mod_lt _ (by omega)
  simp only [List.getElem?_take_of_lt hR, List.getElem?_drop] at hAt
  have hRe : 16 * (idx / 16) + idx % 16 = idx := by omega
  simpa [hRe] using hAt

private theorem slice16_eq_of_get_cache16
    {sb : SymBuf} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hM : sb.Matches (.init base dq bs)) (hLk : lookupNat sb.cache16 off = some v) :
    (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 v) :=
  (hM.get_cache16 hLk).2.2

private theorem pairSlotsBytes_chunk16 :
    ∀ (n : Nat) (f : Nat → BitVec 128 × BitVec 128) (k : Nat), k < 2 * n →
      ((Encaps2Defs.pairSlotsBytes n f).drop (16 * k)).take 16 =
        Val.encodeLE .w128 (.v128 (if k % 2 = 0 then (f (k / 2)).1 else (f (k / 2)).2))
  | 0, _, _, hk => by omega
  | n + 1, f, k, hk => by
      dsimp only [Encaps2Defs.pairSlotsBytes]
      have hL1 : (leBytes128 (f 0).1).length = 16 := AtomSep.length_leBytes128 _
      have hL2 : (leBytes128 (f 0).2).length = 16 := AtomSep.length_leBytes128 _
      by_cases hk0 : k = 0
      · subst hk0
        rw [List.append_assoc]
        simp [hL1, Val.encodeLE]
      · by_cases hk1 : k = 1
        · subst hk1
          rw [List.append_assoc, List.drop_append, hL1,
              List.drop_eq_nil_of_le (by omega), List.nil_append]
          simp [hL2, Val.encodeLE]
        · have hk2 : k ≥ 2 := by omega
          rw [List.append_assoc, List.drop_append, hL1,
              List.drop_eq_nil_of_le (by omega), List.nil_append,
              List.drop_append, hL2,
              List.drop_eq_nil_of_le (by omega), List.nil_append]
          have hSub : 16 * k - 16 - 16 = 16 * (k - 2) := by omega
          rw [hSub]
          have hIH := pairSlotsBytes_chunk16 n (fun i => f (i + 1)) (k - 2) (by omega)
          have hMod : (k - 2) % 2 = k % 2 := by omega
          have hDiv : (k - 2) / 2 + 1 = k / 2 := by omega
          simpa [hMod, hDiv] using hIH

private theorem encaps2_poly16ToBytes_chunk16 (p : Poly16) (k : Fin 32) :
    ((Encaps2Defs.poly16ToBytes p).drop (16 * k.val)).take 16 =
      Val.encodeLE .w128 (.v128 (PolyVec128 p k)) := by
  have h := pairSlotsBytes_chunk16 16
    (fun c => (PolyVec128 p ⟨(2 * c) % 32, by omega⟩,
               PolyVec128 p ⟨(2 * c + 1) % 32, by omega⟩))
    k.val (by omega)
  dsimp only [Encaps2Defs.poly16ToBytes]
  rw [h]
  by_cases he : k.val % 2 = 0
  · simp only [he, ↓reduceIte]
    have hIdx : (⟨(2 * (k.val / 2)) % 32, by omega⟩ : Fin 32) = k := by
      ext; dsimp; omega
    rw [hIdx]
  · simp only [he, ↓reduceIte]
    have hIdx : (⟨(2 * (k.val / 2) + 1) % 32, by omega⟩ : Fin 32) = k := by
      ext; dsimp; omega
    rw [hIdx]

private theorem poly16ToBytes_eq_of_chunks32 {bs : List (BitVec 8)} {p : Poly16}
    (hLen : bs.length = 512)
    (hChunks : ∀ k : Fin 32,
      (bs.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (PolyVec128 p k))) :
    bs = Encaps2Defs.poly16ToBytes p := by
  apply List.ext_getElem?
  intro idx
  by_cases hLt : idx < 512
  · let k : Fin 32 := ⟨idx / 16, by omega⟩
    have hEq := (hChunks k).trans (encaps2_poly16ToBytes_chunk16 p k).symm
    have hAt := congrArg (fun l => l[idx % 16]?) hEq
    have hR : idx % 16 < 16 := Nat.mod_lt _ (by omega)
    simp only [List.getElem?_take_of_lt hR, List.getElem?_drop] at hAt
    have hRe : 16 * k.val + idx % 16 = idx := by dsimp [k]; omega
    simpa [hRe] using hAt
  · rw [List.getElem?_eq_none (by omega),
        List.getElem?_eq_none (by rw [Encaps2Defs.poly16ToBytes_length]; omega)]

private theorem poly16_slice_eq_of_stack_chunks32 {stack : List (BitVec 8)} {off : Nat} {p : Poly16}
    (hLen : stack.length = 34800) (hEnd : off + 512 ≤ 34800)
    (hChunks : ∀ k : Fin 32,
      (stack.drop (off + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 p k))) :
    (stack.drop off).take 512 = Encaps2Defs.poly16ToBytes p := by
  refine poly16ToBytes_eq_of_chunks32 (by rw [List.length_take, List.length_drop, hLen]; omega) ?_
  intro k
  rw [slice_of_slice (by omega)]
  exact hChunks k

/-- The 22 `.rodata` CBD2/NTT constants spilled to stack `[2208..2560)` (`k = 138..159`) in
    `b240..b242`, expressed with `libcrux_ml_kem_cst16_off460..5b0Atom.bytes` so `hwCbd2OutVec`
    matches definitionally. -/
private def decCbd2CstChunk (k : Nat) : Option (BitVec 128) :=
  match k with
  | 138 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5b0Atom.bytes 0)
  | 139 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5a0Atom.bytes 0)
  | 140 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off590Atom.bytes 0)
  | 141 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off580Atom.bytes 0)
  | 142 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off570Atom.bytes 0)
  | 143 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off560Atom.bytes 0)
  | 144 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off550Atom.bytes 0)
  | 145 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off540Atom.bytes 0)
  | 146 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off530Atom.bytes 0)
  | 147 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off520Atom.bytes 0)
  | 148 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off510Atom.bytes 0)
  | 149 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off500Atom.bytes 0)
  | 150 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4f0Atom.bytes 0)
  | 151 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4d0Atom.bytes 0)
  | 152 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4a0Atom.bytes 0)
  | 153 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0)
  | 154 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0)
  | 155 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0)
  | 156 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0)
  | 157 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4e0Atom.bytes 0)
  | 158 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4c0Atom.bytes 0)
  | 159 => some (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
  | _ => none

/-- Invariant asserting that stack `[2208..2560)` holds all 22 CBD2/NTT shuffle constants. -/
private def stackHasDecCbd2Csts (stack : List (BitVec 8)) : Prop :=
  ∀ k v, decCbd2CstChunk k = some v →
    (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 v)

private theorem decCbd2CstChunk_bounds {k : Nat} {v : BitVec 128}
    (hC : decCbd2CstChunk k = some v) : 138 ≤ k ∧ k ≤ 159 := by
  unfold decCbd2CstChunk at hC
  split at hC <;> first | omega | cases hC

private theorem stackHasDecCbd2Csts_of_pres {s1 s2 : List (BitVec 8)}
    (hCsts : stackHasDecCbd2Csts s1)
    (hPres : ∀ idx, 2208 ≤ idx → idx < 2560 → s2[idx]? = s1[idx]?) :
    stackHasDecCbd2Csts s2 := by
  intro k v hC
  have hk := decCbd2CstChunk_bounds hC
  rw [← hCsts k v hC]
  exact list_slice_eq_of_getElem? fun j ha hb => hPres j (by omega) (by omega)

/-- Pure `CBD2` 64-byte half parameterized directly over 4 opaque `BitVec 128` input chunks
    (definitionally equal to `Decaps768ReencNoiseCbdPure.hwCbd2OutVec`). -/
private theorem simdDeinterleave4_16b_eq_bytes (bs64 : List (BitVec 8)) (sIdx : Fin 4) :
    MlKemV5SimdBridgesWave4.simdDeinterleave4_16b sIdx
        (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
        (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) =
      AsmCore.simdDeinterleaveReg true 0#2 4 sIdx.val
        (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
        (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) := by
  apply LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.ext_lane16
  intro j
  have hL : ∀ (v : BitVec 128),
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16 v j =
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 v ⟨2 * j.val + 1, by omega⟩ ++
        LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 v ⟨2 * j.val, by omega⟩ := by
    intro v
    apply BitVec.eq_of_getLsbD_eq
    intro k hkLt
    simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    by_cases hk : k < 8
    · simp only [hk, ↓reduceIte, hkLt, decide_true, Bool.true_and]; congr 1; omega
    · simp only [hk, ↓reduceIte, hkLt, show k - 8 < 8 by omega, decide_true, Bool.true_and]; congr 1; omega
  rw [hL, hL]
  have h8 : ∀ (e : Fin 16),
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8
        (MlKemV5SimdBridgesWave4.simdDeinterleave4_16b sIdx
          (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48)) e =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8
        (AsmCore.simdDeinterleaveReg true 0#2 4 sIdx.val
          (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
          (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48)) e := by
    intro e
    rw [MlKemV5SimdBridgesWave4.lane8_simdDeinterleave4_16b,
        Decaps768ReencNoiseBase.lane8_simdDeinterleaveReg_ld4 bs64 sIdx.val sIdx.isLt e]
    split
    · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; dsimp only; congr 1; omega
    · split
      · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; dsimp only; congr 1; omega
      · split
        · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; dsimp only; congr 1; omega
        · rw [Decaps768ReencNoiseBase.lane8_word128OfBytesLE]; dsimp only; congr 1; omega
  rw [h8, h8]

private def hwCbd2PartA_fromEO (e0 o0 e1 o1 e2 o2 e3 o3 : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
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

private def hwCbd2OutVec_fromEO (e0 o0 e1 o1 e2 o2 e3 o3 : BitVec 128) (m : Fin 16) : BitVec 128 :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA_fromEO e0 o0 e1 o1 e2 o2 e3 o3
  Decaps768ReencNoiseCbdPure.hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m

private def hwCbd2PartA_fromT (t1 t2 t3 t4 : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  let w4_7 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0)
  let w0_3 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0)
  let w12_15 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0)
  let w8_11 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0)
  let m55 := 0x55555555555555555555555555555555#128
  hwCbd2PartA_fromEO
    (simdUshr4s w0_3 1 &&& m55) (w0_3 &&& m55)
    (simdUshr4s w4_7 1 &&& m55) (w4_7 &&& m55)
    (simdUshr4s w8_11 1 &&& m55) (w8_11 &&& m55)
    (simdUshr4s w12_15 1 &&& m55) (w12_15 &&& m55)

private def hwCbd2PartA_vecs (c0 c1 c2 c3 : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 :=
  hwCbd2PartA_fromT
    (AsmCore.simdDeinterleaveReg true 0#2 4 0 c0 c1 c2 c3)
    (AsmCore.simdDeinterleaveReg true 0#2 4 1 c0 c1 c2 c3)
    (AsmCore.simdDeinterleaveReg true 0#2 4 2 c0 c1 c2 c3)
    (AsmCore.simdDeinterleaveReg true 0#2 4 3 c0 c1 c2 c3)

private def hwCbd2OutVec_vecs (c0 c1 c2 c3 : BitVec 128) (m : Fin 16) : BitVec 128 :=
  let (lo0, hi0, ah0, lo1, hi1, ah1) := hwCbd2PartA_vecs c0 c1 c2 c3
  Decaps768ReencNoiseCbdPure.hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m

private theorem hwCbd2OutVec_eq_vecs (bs64 : List (BitVec 8)) (m : Fin 16) :
    Decaps768ReencNoiseCbdPure.hwCbd2OutVec bs64 m =
      hwCbd2OutVec_vecs (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
        (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) m := rfl

private theorem word128OfBytesLE_take64 {sh : List (BitVec 8)} {j : Nat}
    (hLen : sh.length = 128) (hj : j < 4) :
    word128OfBytesLE (sh.take 64) (16 * j) = word128OfBytesLE sh (16 * j) := by
  have h1 := val_encodeLE_w128_chunk (bs := sh.take 64) (off := 16 * j)
    (by rw [List.length_take, hLen]; omega)
  have h2 := val_encodeLE_w128_chunk (bs := sh) (off := 16 * j) (by omega)
  have hSl : ((sh.take 64).drop (16 * j)).take 16 = (sh.drop (16 * j)).take 16 := by
    have := slice_of_slice (bs := sh) (o1 := 0) (l1 := 64) (o2 := 16 * j) (l2 := 16) (by omega)
    simpa using this
  rw [hSl, ← h2] at h1
  have hDec := congrArg (fun bs => word128OfBytesLE bs 0) h1
  simpa [Val.encodeLE, AtomSep.word128OfBytesLE_leBytes128] using hDec

private theorem word128OfBytesLE_drop64 {sh : List (BitVec 8)} {j : Nat}
    (hLen : sh.length = 128) (hj : j < 4) :
    word128OfBytesLE (sh.drop 64) (16 * j) = word128OfBytesLE sh (64 + 16 * j) := by
  have h1 := val_encodeLE_w128_chunk (bs := sh.drop 64) (off := 16 * j)
    (by rw [List.length_drop, hLen]; omega)
  have h2 := val_encodeLE_w128_chunk (bs := sh) (off := 64 + 16 * j) (by omega)
  have hSl : ((sh.drop 64).drop (16 * j)).take 16 = (sh.drop (64 + 16 * j)).take 16 := by
    rw [List.drop_drop]
  rw [hSl, ← h2] at h1
  have hDec := congrArg (fun bs => word128OfBytesLE bs 0) h1
  simpa [Val.encodeLE, AtomSep.word128OfBytesLE_leBytes128] using hDec

/-- Lift single-buffer `BufReaches` on `stack` (under `Mem2RegPlan.empty`) to
    `arm64WpPromotedBlock` under `keptAllocaPlan 34800`. -/
private theorem arm64WpPromotedBlock_of_stack_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {b nb : BlockId} {args nextArgs : List Val} {regs : RegEnv}
    {stack : List (BitVec 8)} {P : List (BitVec 8) → Prop}
    (hReach : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ stack' : List (BitVec 8),
        out = .jump nb nextArgs regs ∧
        m' = [.init (ab 0) .full stack'] ∧ P stack')
      b args regs [.init (ab 0) .full stack] arm64BufRawSem)
    (hCont : ∀ stack' : List (BitVec 8), P stack' →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost nb nextArgs regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost b args regs := by
  have hM0 : (ptsTo (ab 0) .full stack ∗ F) =
      (interpBufMem arm64V4Arch.logic [.init (ab 0) .full stack] ∗ F) := by
    simp [interpBufMem, interpBufCell]
  rw [hM0]
  refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencNoise_keptPlan_valid
    (bufReaches_keptAllocaPlan hReach) ?_ ?_
  · intro nb' nvs' nrs' m' ⟨stack', hOut, hM', hP⟩
    cases hOut; subst hM'
    simpa [interpBufMem, interpBufCell] using hCont stack' hP
  · intro _ _ _ ⟨_, hOut, _⟩; cases hOut

private theorem runBrChain_preserves_bases
    {fn : V4Fn} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {bases : Nat → BitVec 64} :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List SymVal} {sbufs sbufsEnd : List SymBuf},
      runBrChain fn symMap allocaMap n b sargs sbufs = some (bEnd, sargsEnd, sbufsEnd) →
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      (∀ i sb, sbufsEnd[i]? = some sb → sb.base = bases i)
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
        rcases hStep with ⟨⟨senv', sbufs'⟩, hOps, hEq⟩; cases hEq
        exact runBrChain_preserves_bases n hRest
          (MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hOps hB)

private theorem stepMlKemOp_preserves_chunk16_or_none
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {op : Op} {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    {idx : Nat} {f : Nat → BitVec 128}
    (hOp : MlKemV5BufSim.stepMlKemOp symMap allocaMap op senv sbufs = some (senv', sbufs'))
    (hPre : ∀ sb, sbufs[idx]? = some sb → sb.chunk16 = some f ∨ sb.chunk16 = none) :
    ∀ sb', sbufs'[idx]? = some sb' → sb'.chunk16 = some f ∨ sb'.chunk16 = none := by
  cases op with
  | store w addrVar valVar =>
      intro sb' hGet'
      dsimp only [MlKemV5BufSim.stepMlKemOp] at hOp
      cases hAddr : symEnvGet senv addrVar with
      | ptr j off =>
          rw [hAddr] at hOp; simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hOp
          rcases hOp with ⟨sbOld, hG, sbNew, hSt, hEq⟩
          cases hEq
          by_cases hEqIdx : idx = j
          · subst hEqIdx
            have hLt : idx < sbufs.length := by
              by_contra hGe
              rw [List.getElem?_eq_none (Nat.not_lt.mp hGe)] at hG; cases hG
            rw [List.getElem?_set_self hLt] at hGet'; cases hGet'
            have hOld := hPre sbOld hG
            dsimp only [MlKemV5BufSim.symBufStore] at hSt
            split at hSt
            · split at hSt
              · split at hSt
                · cases hSt; exact hOld
                · cases hSt; exact Or.inr rfl
              · split at hSt
                · cases hSt; exact Or.inr rfl
                · cases hSt; exact Or.inr rfl
              · cases hSt; exact Or.inr rfl
            · cases hSt
          · rw [List.getElem?_set_ne (Ne.symm hEqIdx)] at hGet'
            exact hPre sb' hGet'
      | _ => rw [hAddr] at hOp; cases hOp
  | pure _ _ =>
      dsimp only [MlKemV5BufSim.stepMlKemOp] at hOp
      simp only [Option.map_eq_some_iff] at hOp
      rcases hOp with ⟨_, _, hEq⟩; cases hEq; exact hPre
  | assert _ =>
      dsimp only [MlKemV5BufSim.stepMlKemOp] at hOp
      split at hOp <;> cases hOp; exact hPre
  | load _ _ =>
      dsimp only [MlKemV5BufSim.stepMlKemOp] at hOp
      cases hA : symEnvGet senv _ <;> rw [hA] at hOp <;> try cases hOp
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hOp
      rcases hOp with ⟨_, _, _, _, hEq⟩; cases hEq; exact hPre
  | isaRaw _ _ =>
      dsimp only [MlKemV5BufSim.stepMlKemOp] at hOp
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hOp
      rcases hOp with ⟨_, _, _, _, hEq⟩; cases hEq; exact hPre
  | _ => cases hOp

private theorem stepMlKemOps_preserves_chunk16_or_none
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {idx : Nat} {f : Nat → BitVec 128} :
    ∀ (ops : List Op) {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf},
      stepMlKemOps symMap allocaMap ops senv sbufs = some (senv', sbufs') →
      (∀ sb, sbufs[idx]? = some sb → sb.chunk16 = some f ∨ sb.chunk16 = none) →
      (∀ sb', sbufs'[idx]? = some sb' → sb'.chunk16 = some f ∨ sb'.chunk16 = none)
  | [], _, _, _, _, hStep, hPre => by cases hStep; exact hPre
  | op :: rest, _, _, _, _, hStep, hPre => by
      simp only [stepMlKemOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨e1, b1⟩, hOp, hRest⟩
      exact stepMlKemOps_preserves_chunk16_or_none rest hRest
        (stepMlKemOp_preserves_chunk16_or_none hOp hPre)

private theorem stepMlKemOpsFast_preserves_chunk16_or_none
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {idx : Nat} {f : Nat → BitVec 128}
    (ops : List Op) {senv senv' : List SymVal} {sbufs sbufs' : List SymBuf}
    (hStep : stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (senv', sbufs'))
    (hPre : ∀ sb, sbufs[idx]? = some sb → sb.chunk16 = some f ∨ sb.chunk16 = none) :
    ∀ sb', sbufs'[idx]? = some sb' → sb'.chunk16 = some f ∨ sb'.chunk16 = none := by
  rw [MlKemV5BufSim.stepMlKemOpsFast_eq] at hStep
  exact stepMlKemOps_preserves_chunk16_or_none ops hStep hPre

private theorem runBrChain_preserves_chunk16_or_none
    {fn : V4Fn} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {idx : Nat} {f : Nat → BitVec 128} :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List SymVal} {sbufs sbufsEnd : List SymBuf},
      runBrChain fn symMap allocaMap n b sargs sbufs = some (bEnd, sargsEnd, sbufsEnd) →
      (∀ sb, sbufs[idx]? = some sb → sb.chunk16 = some f ∨ sb.chunk16 = none) →
      (∀ sb', sbufsEnd[idx]? = some sb' → sb'.chunk16 = some f ∨ sb'.chunk16 = none)
  | 0, _, _, _, _, _, _, hRun, hPre => by cases hRun; exact hPre
  | n + 1, b, _, sargs, _, sbufs, _, hRun, hPre => by
      simp only [runBrChain, Option.bind_eq_some_iff] at hRun
      rcases hRun with ⟨⟨b1, sargs1, sbufs1⟩, hStep, hRest⟩
      dsimp only [MlKemV5BufSim.stepBlockBrFast] at hStep
      cases hBlk : fn.blocks[b]? with
      | none => rw [hBlk] at hStep; cases hStep
      | some blk =>
        rw [hBlk] at hStep; dsimp only at hStep
        cases hTerm : blk.term <;> rw [hTerm] at hStep <;> try cases hStep
        simp only [Option.map_eq_some_iff] at hStep
        rcases hStep with ⟨⟨senv', sbufs'⟩, hOps, hEq⟩; cases hEq
        exact runBrChain_preserves_chunk16_or_none n hRest
          (stepMlKemOpsFast_preserves_chunk16_or_none blk.ops hOps hPre)

private theorem chunk16_eq_some_of_or_none {o : Option (Nat → BitVec 128)} {f : Nat → BitVec 128}
    (hOr : o = some f ∨ o = none) (hSome : o.isSome = true) : o = some f := by
  rcases hOr with h | h
  · exact h
  · rw [h] at hSome; cases hSome

/-- Helper chunk function for stack `34800` B with CBD2 constants at `[2208..2560)` and 8 explicit
    16-byte input chunks starting at `16 * inK0`. -/
private def cbd2StackChunkFn (stack : List (BitVec 8)) (inK0 : Nat)
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 128) (k : Nat) : BitVec 128 :=
  match decCbd2CstChunk k with
  | some v => v
  | none =>
      if k == inK0 then c0
      else if k == inK0 + 1 then c1
      else if k == inK0 + 2 then c2
      else if k == inK0 + 3 then c3
      else if k == inK0 + 4 then c4
      else if k == inK0 + 5 then c5
      else if k == inK0 + 6 then c6
      else if k == inK0 + 7 then c7
      else word128OfBytesLE stack (16 * k)

private theorem cbd2StackChunkFn_ok {stack sh : List (BitVec 8)} {inK0 : Nat}
    (hLen : stack.length = 34800)
    (hCsts : stackHasDecCbd2Csts stack)
    (hShLen : sh.length = 128)
    (hInEnd : 16 * inK0 + 128 ≤ 34800)
    (hSh : (stack.drop (16 * inK0)).take 128 = sh) :
    ∀ k, 16 * k + 16 ≤ stack.length →
      (stack.drop (16 * k)).take 16 =
        Val.encodeLE .w128 (.v128 (cbd2StackChunkFn stack inK0
          (word128OfBytesLE sh 0) (word128OfBytesLE sh 16)
          (word128OfBytesLE sh 32) (word128OfBytesLE sh 48)
          (word128OfBytesLE sh 64) (word128OfBytesLE sh 80)
          (word128OfBytesLE sh 96) (word128OfBytesLE sh 112) k)) := by
  intro k hk
  unfold cbd2StackChunkFn
  cases hC : decCbd2CstChunk k with
  | some v => exact hCsts k v hC
  | none =>
      have hChunkSh : ∀ j < 8,
          (stack.drop (16 * (inK0 + j))).take 16 =
            Val.encodeLE .w128 (.v128 (word128OfBytesLE sh (16 * j))) := by
        intro j hj
        have hEq := (chunk16_of_slice128 hLen hInEnd hShLen hSh hj).2
        have hOff : 16 * inK0 + 16 * j = 16 * (inK0 + j) := by omega
        rwa [hOff] at hEq
      by_cases h0 : k = inK0
      · subst h0; simpa using hChunkSh 0 (by omega)
      · by_cases h1 : k = inK0 + 1
        · subst h1; simp [beq_false_of_ne (by omega : inK0 + 1 ≠ inK0)]; exact hChunkSh 1 (by omega)
        · by_cases h2 : k = inK0 + 2
          · subst h2; simp [beq_false_of_ne (by omega : inK0 + 2 ≠ inK0),
              beq_false_of_ne (by omega : inK0 + 2 ≠ inK0 + 1)]; exact hChunkSh 2 (by omega)
          · by_cases h3 : k = inK0 + 3
            · subst h3; simp [beq_false_of_ne (by omega : inK0 + 3 ≠ inK0),
                beq_false_of_ne (by omega : inK0 + 3 ≠ inK0 + 1),
                beq_false_of_ne (by omega : inK0 + 3 ≠ inK0 + 2)]; exact hChunkSh 3 (by omega)
            · by_cases h4 : k = inK0 + 4
              · subst h4; simp [beq_false_of_ne (by omega : inK0 + 4 ≠ inK0),
                  beq_false_of_ne (by omega : inK0 + 4 ≠ inK0 + 1),
                  beq_false_of_ne (by omega : inK0 + 4 ≠ inK0 + 2),
                  beq_false_of_ne (by omega : inK0 + 4 ≠ inK0 + 3)]; exact hChunkSh 4 (by omega)
              · by_cases h5 : k = inK0 + 5
                · subst h5; simp [beq_false_of_ne (by omega : inK0 + 5 ≠ inK0),
                    beq_false_of_ne (by omega : inK0 + 5 ≠ inK0 + 1),
                    beq_false_of_ne (by omega : inK0 + 5 ≠ inK0 + 2),
                    beq_false_of_ne (by omega : inK0 + 5 ≠ inK0 + 3),
                    beq_false_of_ne (by omega : inK0 + 5 ≠ inK0 + 4)]; exact hChunkSh 5 (by omega)
                · by_cases h6 : k = inK0 + 6
                  · subst h6; simp [beq_false_of_ne (by omega : inK0 + 6 ≠ inK0),
                      beq_false_of_ne (by omega : inK0 + 6 ≠ inK0 + 1),
                      beq_false_of_ne (by omega : inK0 + 6 ≠ inK0 + 2),
                      beq_false_of_ne (by omega : inK0 + 6 ≠ inK0 + 3),
                      beq_false_of_ne (by omega : inK0 + 6 ≠ inK0 + 4),
                      beq_false_of_ne (by omega : inK0 + 6 ≠ inK0 + 5)]; exact hChunkSh 6 (by omega)
                  · by_cases h7 : k = inK0 + 7
                    · subst h7; simp [beq_false_of_ne (by omega : inK0 + 7 ≠ inK0),
                        beq_false_of_ne (by omega : inK0 + 7 ≠ inK0 + 1),
                        beq_false_of_ne (by omega : inK0 + 7 ≠ inK0 + 2),
                        beq_false_of_ne (by omega : inK0 + 7 ≠ inK0 + 3),
                        beq_false_of_ne (by omega : inK0 + 7 ≠ inK0 + 4),
                        beq_false_of_ne (by omega : inK0 + 7 ≠ inK0 + 5),
                        beq_false_of_ne (by omega : inK0 + 7 ≠ inK0 + 6)]; exact hChunkSh 7 (by omega)
                    · simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2,
                        beq_false_of_ne h3, beq_false_of_ne h4, beq_false_of_ne h5,
                        beq_false_of_ne h6, beq_false_of_ne h7]
                      exact (val_encodeLE_w128_chunk hk).symm

/-- Single iteration (`b282..b287`) of the `CBD2(e2)` loop: reads 64 bytes (`sh64`) at
    `34592` (`half = false`) / `34656` (`half = true`), writes 16 output vectors
    (`hwCbd2OutVec sh64 m`) at `14560 + 16*m` / `14816 + 16*m`, and preserves every byte outside
    `[1792..2208) ∪ [outOff..outOff + 256)`. -/
private theorem b282_iter_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack sh64 : List (BitVec 8)}
    {half : Bool}
    (hLen : stack.length = 34800)
    (hCsts : stackHasDecCbd2Csts stack)
    (hShL : sh64.length = 64)
    (hSh : (stack.drop (if half then 34656 else 34592)).take 64 = sh64)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∀ m : Fin 16,
        (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
          Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m))) →
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ ((if half then 14816 else 14560) ≤ idx ∧ idx < (if half then 14816 else 14560) + 256) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost
          (if half then 288 else 282)
          (if half then kyberDecB288Args (ab 0)
           else [.int .w64 256#64, .int .w64 (ab 0 + 34656#64),
                 .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 34864#64)]) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 282
        [.int .w64 (if half then 256#64 else 0#64),
         .int .w64 (ab 0 + BitVec.ofNat 64 (if half then 34656 else 34592)),
         .int .w64 (ab 0 + 14560#64),
         .int .w64 (ab 0 + 34864#64)] regs := by
  let inK0 : Nat := if half then 2166 else 2162
  let chunkFn4 := fun (c0 c1 c2 c3 : BitVec 128) (k : Nat) =>
    match decCbd2CstChunk k with
    | some v => v
    | none =>
        if k == inK0 then c0
        else if k == inK0 + 1 then c1
        else if k == inK0 + 2 then c2
        else if k == inK0 + 3 then c3
        else word128OfBytesLE stack (16 * k)
  have hOrig0 : ∀ k, 16 * k + 16 ≤ 34800 →
      (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (chunkFn4
        (word128OfBytesLE sh64 0) (word128OfBytesLE sh64 16)
        (word128OfBytesLE sh64 32) (word128OfBytesLE sh64 48) k)) := by
    intro k hk
    dsimp only [chunkFn4]
    cases hC : decCbd2CstChunk k with
    | some v => exact hCsts k v hC
    | none =>
        have hCh : ∀ j < 4,
            (stack.drop (16 * (inK0 + j))).take 16 =
              Val.encodeLE .w128 (.v128 (word128OfBytesLE sh64 (16 * j))) := by
          intro j hj
          have hOff : 16 * (inK0 + j) = (if half then 34656 else 34592) + 16 * j := by
            cases half <;> simp [inK0] <;> omega
          rw [hOff, val_encodeLE_w128_chunk (by omega), ← hSh, slice_of_slice (by omega)]
        by_cases h0 : k = inK0
        · subst h0; simpa using hCh 0 (by omega)
        · by_cases h1 : k = inK0 + 1
          · subst h1; simp [beq_false_of_ne (by omega : inK0 + 1 ≠ inK0)]; exact hCh 1 (by omega)
          · by_cases h2 : k = inK0 + 2
            · subst h2; simp [beq_false_of_ne (by omega : inK0 + 2 ≠ inK0),
                beq_false_of_ne (by omega : inK0 + 2 ≠ inK0 + 1)]; exact hCh 2 (by omega)
            · by_cases h3 : k = inK0 + 3
              · subst h3; simp [beq_false_of_ne (by omega : inK0 + 3 ≠ inK0),
                  beq_false_of_ne (by omega : inK0 + 3 ≠ inK0 + 1),
                  beq_false_of_ne (by omega : inK0 + 3 ≠ inK0 + 2)]; exact hCh 3 (by omega)
              · simp [beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]
                exact (val_encodeLE_w128_chunk (by omega)).symm
  -- Abstract the 4 raw inputs c0..c3 while keeping the exact bridge to `sh64`
  have hT0 := simdDeinterleave4_16b_eq_bytes sh64 0
  have hT1 := simdDeinterleave4_16b_eq_bytes sh64 1
  have hT2 := simdDeinterleave4_16b_eq_bytes sh64 2
  have hT3 := simdDeinterleave4_16b_eq_bytes sh64 3
  generalize hC0 : word128OfBytesLE sh64 0 = c0 at hOrig0 hT0 hT1 hT2 hT3
  generalize hC1 : word128OfBytesLE sh64 16 = c1 at hOrig0 hT0 hT1 hT2 hT3
  generalize hC2 : word128OfBytesLE sh64 32 = c2 at hOrig0 hT0 hT1 hT2 hT3
  generalize hC3 : word128OfBytesLE sh64 48 = c3 at hOrig0 hT0 hT1 hT2 hT3
  let fChunk := chunkFn4 c0 c1 c2 c3
  have hOrig : ∀ k, 16 * k + 16 ≤ 34800 →
      (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunk k)) := hOrig0
  let sb0 : SymBuf := { base := ab 0, len := 34800, chunk16 := some fChunk }
  let bases : Nat → BitVec 64 := symBases [sb0]
  have hAlloca : ∀ slot sv, (fun s => if s == 0 then some (SymVal.ptr 0 0) else none) slot = some sv →
      sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot <;> simp at h; subst h; rfl
  have hSymEmpty : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  -- Cut 1 (`b282`): compute e0..o3 from c0..c3 via `simdDeinterleave4_16b`, then generalize e0..o3!
  let t1 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c0 c1 c2 c3
  let t2 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c0 c1 c2 c3
  let t3 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c0 c1 c2 c3
  let t4 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c0 c1 c2 c3
  let w4_7 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0)
  let w0_3 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0)
  let w12_15 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0)
  let w8_11 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0)
  let m55 := 0x55555555555555555555555555555555#128
  let e0v := simdUshr4s w0_3 1 &&& m55
  let o0v := w0_3 &&& m55
  let e1v := simdUshr4s w4_7 1 &&& m55
  let o1v := w4_7 &&& m55
  let e2v := simdUshr4s w8_11 1 &&& m55
  let o2v := w8_11 &&& m55
  let e3v := simdUshr4s w12_15 1 &&& m55
  let o3v := w12_15 &&& m55
  have hOutEq : ∀ m : Fin 16,
      hwCbd2OutVec_fromEO e0v o0v e1v o1v e2v o2v e3v o3v m =
        Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m := by
    intro m
    rw [hwCbd2OutVec_eq_vecs]
    dsimp only [hwCbd2OutVec_fromEO, hwCbd2OutVec_vecs, hwCbd2PartA_vecs, hwCbd2PartA_fromT,
      e0v, o0v, e1v, o1v, e2v, o2v, e3v, o3v, w4_7, w0_3, w12_15, w8_11, t1, t2, t3, t4, m55]
    rw [hC0, hC1, hC2, hC3, hT0, hT1, hT2, hT3]
    rfl
  -- Cut 2 (`b283..b287`) generalized over arbitrary `e0..o3` so AST depth stays O(1)!
  have hTail : ∀ (e0 o0 e1 o1 e2 o2 e3 o3 : BitVec 128),
      (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        4 283
        [.val (.int .w64 (if half then 256#64 else 0#64)),
         .ptr 0 (if half then 34720 else 34656),
         .ptr 0 2096, .ptr 0 14560, .ptr 0 34864,
         .val (.v128 (simdAdd4s e3 o3)), .val (.v128 (simdAdd4s e1 o1)),
         .ptr 0 2064, .val (.v128 (simdAdd4s e2 o2)),
         .val (.v128 o3), .val (.v128 e3), .val (.v128 o0), .val (.v128 e0),
         .val (.v128 o1), .val (.v128 e2), .val (.v128 o2), .val (.v128 e1),
         .val (.v128 0x00030003000300030003000300030003#128)]
        [sb0]).bind (fun (bEnd, argsEnd, bufsEnd) =>
      (mlkemV5KyberDec_l1.blocks[287]?).bind fun blk287 =>
      (stepMlKemOpsFast (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        blk287.ops argsEnd.reverse bufsEnd).bind fun (eEnd, bufsEnd') =>
      match bufsEnd' with
      | [sbEnd] =>
          let cond := symEnvGet eEnd 0
          let nextArgs := match blk287.term with
            | .condBr _ _ ta _ ea => (if half then ea else ta).map (symEnvGet eEnd)
            | _ => []
          let outOff := if half then 14816 else 14560
          let writtenOk := sbEnd.cache16.all fun p =>
            (1792 ≤ p.1 && p.1 < 2208) || (outOff ≤ p.1 && p.1 < outOff + 256)
          let outs := (List.finRange 16).map fun m => lookupNat sbEnd.cache16 (outOff + 16 * m.val)
          some (bEnd, blk287.term, cond, nextArgs, sbEnd.len, sbEnd.dq, sbEnd.chunk16.isSome, writtenOk, outs)
      | _ => none) =
      some (287, .condBr 0 282 [50, 49, 47, 46] 288 [46],
        .val (.bool (!half)),
        (if half then [.ptr 0 34864]
         else [.val (.int .w64 256#64), .ptr 0 34656, .ptr 0 14560, .ptr 0 34864]),
        34800, .full, true, true,
        (List.finRange 16).map fun m => some (hwCbd2OutVec_fromEO e0 o0 e1 o1 e2 o2 e3 o3 m)) := by
    intro e0 o0 e1 o1 e2 o2 e3 o3
    simp only [runBrChain_eq_FE, decBlk_eq_tree, stepMlKemOpsFast_ofArgs_eq_FE, opt_bind_map,
      noiseEnvGet_toList, noiseEnvGet_toList_apply]
    cases half <;> rfl
  have hHead :
      runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        1 282
        [.val (.int .w64 (if half then 256#64 else 0#64)),
         .ptr 0 (if half then 34656 else 34592),
         .ptr 0 14560, .ptr 0 34864]
        [sb0] =
      some (283,
        [.val (.int .w64 (if half then 256#64 else 0#64)),
         .ptr 0 (if half then 34720 else 34656),
         .ptr 0 2096, .ptr 0 14560, .ptr 0 34864,
         .val (.v128 (simdAdd4s e3v o3v)), .val (.v128 (simdAdd4s e1v o1v)),
         .ptr 0 2064, .val (.v128 (simdAdd4s e2v o2v)),
         .val (.v128 o3v), .val (.v128 e3v), .val (.v128 o0v), .val (.v128 e0v),
         .val (.v128 o1v), .val (.v128 e2v), .val (.v128 o2v), .val (.v128 e1v),
         .val (.v128 0x00030003000300030003000300030003#128)],
        [sb0]) := by
    simp only [runBrChain_eq_FE]; cases half <;> rfl
  refine arm64WpPromotedBlock_of_stack_bufReaches (P := fun stack' =>
      stack'.length = 34800 ∧
      (∀ m : Fin 16,
        (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
          Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m))) ∧
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ ((if half then 14816 else 14560) ≤ idx ∧ idx < (if half then 14816 else 14560) + 256) →
        stack'[idx]? = stack[idx]?))
    ?_ (fun stack' ⟨hL, hO, hPr⟩ => hCont stack' hL hO hPr)
  have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack] :=
    symBufsMatch_cons (by dsimp only [sb0]; rw [← hLen]; exact init_chunk16_noConst (by omega) (by rw [hLen]; exact hOrig))
      symBufsMatch_nil
  have hArgsInit :
      [Val.int .w64 (if half then 256#64 else 0#64),
       .int .w64 (ab 0 + BitVec.ofNat 64 (if half then 34656 else 34592)),
       .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 34864#64)] =
      ([.val (.int .w64 (if half then 256#64 else 0#64)),
        .ptr 0 (if half then 34656 else 34592),
        .ptr 0 14560, .ptr 0 34864].map (SymVal.eval bases)) := by
    cases half <;> rfl
  rw [hArgsInit]
  refine bufReaches_runBrChain 1 (symBases_agree [sb0]) hSymEmpty hAlloca hHead hM0 ?_
  intro m1 hM1
  have hTailInst := hTail e0v o0v e1v o1v e2v o2v e3v o3v
  rcases Option.bind_eq_some_iff.mp hTailInst with ⟨⟨bEnd, argsEnd, bufsEnd⟩, hRun2, hT1⟩
  rcases Option.bind_eq_some_iff.mp hT1 with ⟨blk287, hBlk287, hT2⟩
  rcases Option.bind_eq_some_iff.mp hT2 with ⟨⟨eEnd, bufsEnd'⟩, hStep287, hT3⟩
  cases bufsEnd' with
  | nil => cases hT3
  | cons sbEnd restEnd =>
    cases restEnd with
    | cons _ _ => cases hT3
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hT3
      rcases hT3 with ⟨rfl, hTerm287, hCond, hNextArgs, hEndLen, hEndDq, hChSome, hWrOk, hOuts⟩
      have hBases2 := runBrChain_preserves_bases 4 hRun2 (symBases_agree [sb0])
      have hBasesEnd := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep287 hBases2
      refine bufReaches_runBrChain 4 (symBases_agree [sb0]) hSymEmpty hAlloca hRun2 hM1 ?_
      intro m2 hM2
      refine bufReaches_condBr_of_stepMlKemOpsFast hBlk287 hTerm287 hBases2 hSymEmpty hAlloca
        hStep287 (by rw [hCond]; rfl) hM2 ?_
      intro mEnd hMEnd
      rcases symBufsMatch_cons_elim hMEnd with ⟨cEnd, mRest, rfl, hMEnd0, hMRest⟩
      rw [symBufsMatch_nil_elim hMRest]
      rcases hMEnd0 with ⟨stack', rfl, hLen', hBnd', hConst', hC16', hC8', hCh'⟩
      have hEndBase : sbEnd.base = ab 0 := hBasesEnd 0 sbEnd rfl
      have hEndLen' : stack'.length = 34800 := by rw [hLen', hEndLen]
      have hChOr0 : ∀ sb, ([sb0] : List SymBuf)[0]? = some sb → sb.chunk16 = some fChunk ∨ sb.chunk16 = none := by
        intro sb h; cases h; exact Or.inl rfl
      have hChOr2 := runBrChain_preserves_chunk16_or_none 4 hRun2 hChOr0
      have hChOrEnd := stepMlKemOpsFast_preserves_chunk16_or_none blk287.ops hStep287 hChOr2
      have hEndCh : sbEnd.chunk16 = some fChunk := chunk16_eq_some_of_or_none (hChOrEnd sbEnd rfl) hChSome
      have hMRec : sbEnd.Matches (.init sbEnd.base sbEnd.dq stack') :=
        ⟨stack', rfl, hLen', hBnd', hConst', hC16', hC8', hCh'⟩
      have hOutsOk : ∀ m : Fin 16,
          (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
            Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m)) := by
        intro m
        have hAt := congrArg (fun l => l[m.val]?) hOuts
        have hFr : (List.finRange 16)[m.val]? = some m := by
          rw [List.getElem?_eq_getElem (by simp)]; simp
        simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hAt
        have hSl := slice16_eq_of_get_cache16 hMRec hAt
        rw [hSl, hOutEq m]
      have hPres : ∀ idx < 34800,
          ¬ (1792 ≤ idx ∧ idx < 2208) →
          ¬ ((if half then 14816 else 14560) ≤ idx ∧ idx < (if half then 14816 else 14560) + 256) →
          stack'[idx]? = stack[idx]? := by
        intro idx hLt h1 h2
        refine stack_getElem?_eq_of_chunk16 hMRec hEndCh
          (by rw [hEndLen]; exact hOrig) (by rw [hEndLen]) (by rw [hEndLen]; exact hLt) ?_
        refine lookupNat_none_of_all sbEnd.cache16 (16 * (idx / 16)) ?_
        rw [List.all_eq_true]
        intro p hp
        have hP := List.all_eq_true.mp hWrOk p hp
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP
        simp only [Bool.not_eq_true']
        show (p.1 == 16 * (idx / 16)) = false
        cases half <;> simp at hP h2 <;> exact beq_false_of_ne (by omega)
      cases half
      · simp only [Bool.not_false, ↓reduceIte]
        have hNext' : ([50, 49, 47, 46].map (symEnvGet eEnd)) =
            [.val (.int .w64 256#64), .ptr 0 34656, .ptr 0 14560, .ptr 0 34864] := by
          simpa [hTerm287] using hNextArgs
        rw [hNext']
        exact BufReaches.done _ _ _ _ ⟨stack', rfl, by rw [hEndBase, hEndDq], hEndLen', hOutsOk, hPres⟩
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hNext' : ([46].map (symEnvGet eEnd)) = [.ptr 0 34864] := by
          simpa [hTerm287] using hNextArgs
        rw [hNext']
        exact BufReaches.done _ _ _ _ ⟨stack', rfl, by rw [hEndBase, hEndDq], hEndLen', hOutsOk, hPres⟩

/-- Symbolic `b281..b287` → `b288` (`CBD2(e2)`). -/
private theorem b281_to_b288_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    (hLen : stack.length = 34800)
    (hCsts : stackHasDecCbd2Csts stack)
    (hSh8 : (stack.drop 34592).take 128 = shake256List 128 (coins ++ [8#8]))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (stack'.drop 14560).take 512 = Encaps2Defs.poly16ToBytes (kyberEncE2 coins) →
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ (14560 ≤ idx ∧ idx < 15072) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 288 (kyberDecB288Args (ab 0)) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 281
        [.int .w64 0#64, .int .w64 (ab 0 + 34592#64), .int .w64 (ab 0 + 14560#64),
         .int .w64 (ab 0 + 34864#64), .v128 0#128] regs := by
  let sh8 := shake256List 128 (coins ++ [8#8])
  have hSh8L : sh8.length = 128 := shake256List_length 128 _
  -- Step b281 (46 ops: zeroes [14560..14928), branches to b282)
  let fInit : Nat → BitVec 128 := fun k => word128OfBytesLE stack (16 * k)
  let sb0 : SymBuf := { base := ab 0, len := 34800, chunk16 := some fInit }
  let bases : Nat → BitVec 64 := symBases [sb0]
  have hAlloca : ∀ slot sv, (fun s => if s == 0 then some (SymVal.ptr 0 0) else none) slot = some sv →
      sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot <;> simp at h; subst h; rfl
  have hSymEmpty : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  have hB281 :
      (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        1 281 [.val (.int .w64 0#64), .ptr 0 34592, .ptr 0 14560, .ptr 0 34864, .val (.v128 0#128)]
        [sb0]).bind (fun (b1, a1, bs1) =>
      match bs1 with
      | [sb1] =>
          let wrOk := sb1.cache16.all fun p => 14560 ≤ p.1 && p.1 < 14928
          some (b1, a1, sb1.len, sb1.dq, sb1.chunk16.isSome, wrOk)
      | _ => none) =
      some (282, [.val (.int .w64 0#64), .ptr 0 34592, .ptr 0 14560, .ptr 0 34864],
        34800, .full, true, true) := by simp only [runBrChain_eq_FE]; rfl
  refine arm64WpPromotedBlock_of_stack_bufReaches
    (nb := 282)
    (nextArgs := [.int .w64 0#64, .int .w64 (ab 0 + 34592#64),
                  .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 34864#64)])
    (P := fun stack1 =>
      stack1.length = 34800 ∧
      (∀ idx < 34800, ¬ (14560 ≤ idx ∧ idx < 14928) → stack1[idx]? = stack[idx]?))
    ?_ ?_
  · rcases Option.bind_eq_some_iff.mp hB281 with ⟨⟨b1, a1, bs1⟩, hRun1, hEq1⟩
    cases bs1 with
    | nil => cases hEq1
    | cons sb1 r1 =>
      cases r1 with
      | cons _ _ => cases hEq1
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq1
        rcases hEq1 with ⟨rfl, rfl, hL1, hDq1, hChS1, hWr1⟩
        have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack] :=
          symBufsMatch_cons
            (by dsimp only [sb0]; rw [← hLen]; exact init_chunk16_noConst (by omega)
                  (fun k hk => (val_encodeLE_w128_chunk hk).symm))
            symBufsMatch_nil
        have hArgs0 : [Val.int .w64 0#64, .int .w64 (ab 0 + 34592#64),
            .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 34864#64), .v128 0#128] =
            ([.val (.int .w64 0#64), .ptr 0 34592, .ptr 0 14560, .ptr 0 34864, .val (.v128 0#128)].map
              (SymVal.eval bases)) := rfl
        rw [hArgs0]
        refine bufReaches_runBrChain 1 (symBases_agree [sb0]) hSymEmpty hAlloca hRun1 hM0 ?_
        intro m1 hM1
        rcases symBufsMatch_cons_elim hM1 with ⟨c1, mR1, rfl, hMC1, hMR1⟩
        rw [symBufsMatch_nil_elim hMR1]
        rcases hMC1 with ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16, hSC8, hSCh⟩
        have hBase1 : sb1.base = ab 0 := (runBrChain_preserves_bases 1 hRun1 (symBases_agree [sb0])) 0 sb1 rfl
        have hChOr0 : ∀ sb, ([sb0] : List SymBuf)[0]? = some sb → sb.chunk16 = some fInit ∨ sb.chunk16 = none := by
          intro sb h; cases h; exact Or.inl rfl
        have hEndCh1 : sb1.chunk16 = some fInit :=
          chunk16_eq_some_of_or_none ((runBrChain_preserves_chunk16_or_none 1 hRun1 hChOr0) sb1 rfl) hChS1
        have hMRec1 : sb1.Matches (.init sb1.base sb1.dq stack1) :=
          ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16, hSC8, hSCh⟩
        refine BufReaches.done _ _ _ _ ⟨stack1, rfl, by rw [hBase1, hDq1], ⟨by rw [hSL1, hL1], ?_⟩⟩
        intro idx hLt hOut
        refine stack_getElem?_eq_of_chunk16 hMRec1 hEndCh1
          (fun k hk => (val_encodeLE_w128_chunk (by rw [hLen, ← hL1]; exact hk)).symm)
          (by rw [hL1]) (by rw [hL1]; exact hLt) ?_
        refine lookupNat_none_of_all sb1.cache16 (16 * (idx / 16)) ?_
        rw [List.all_eq_true]
        intro p hp
        have hP := List.all_eq_true.mp hWr1 p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
        simp only [Bool.not_eq_true']
        exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
  · intro stack1 ⟨hLen1, hPres1⟩
    have hCsts1 : stackHasDecCbd2Csts stack1 :=
      stackHasDecCbd2Csts_of_pres hCsts fun j ha hb => hPres1 j (by omega) (by omega)
    have hSh8_1 : (stack1.drop 34592).take 128 = sh8 := by
      have hEq := list_slice_eq_of_getElem? (xs := stack1) (ys := stack) (off := 34592) (len := 128)
        fun j ha hb => hPres1 j (by omega) (by omega)
      rw [hEq]; exact hSh8
    have hLo1 : (stack1.drop 34592).take 64 = sh8.take 64 := by
      have hSl := slice_of_slice (bs := stack1) (o1 := 34592) (l1 := 128) (o2 := 0) (l2 := 64) (by omega)
      rw [hSh8_1] at hSl
      simpa using hSl.symm
    -- Iteration 0 (half = false): [34592..34656) -> [14560..14816)
    refine b282_iter_wp (half := false) (sh64 := sh8.take 64) hLen1 hCsts1
      (by rw [List.length_take, hSh8L]; omega) hLo1 ?_
    intro stack2 hLen2 hOutLo hPres2
    simp only [Bool.false_eq_true, ↓reduceIte] at hOutLo hPres2 ⊢
    have hCsts2 : stackHasDecCbd2Csts stack2 :=
      stackHasDecCbd2Csts_of_pres hCsts1 fun j ha hb => hPres2 j (by omega) (by omega) (by omega)
    have hHi2 : (stack2.drop 34656).take 64 = sh8.drop 64 := by
      have hEq := list_slice_eq_of_getElem? (xs := stack2) (ys := stack1) (off := 34656) (len := 64)
        fun j ha hb => hPres2 j (by omega) (by omega) (by omega)
      rw [hEq]
      have hSl := slice_of_slice (bs := stack1) (o1 := 34592) (l1 := 128) (o2 := 64) (l2 := 64) (by omega)
      rw [hSh8_1] at hSl
      have hTk : (sh8.drop 64).take 64 = sh8.drop 64 :=
        List.take_of_length_le (by rw [List.length_drop, hSh8L])
      rw [hTk] at hSl
      exact hSl.symm
    -- Iteration 1 (half = true): [34656..34720) -> [14816..15072) -> b288
    refine b282_iter_wp (half := true) (sh64 := sh8.drop 64) hLen2 hCsts2
      (by rw [List.length_drop, hSh8L]) hHi2 ?_
    intro stack3 hLen3 hOutHi hPres3
    simp only [↓reduceIte] at hOutHi hPres3 ⊢
    have hE2 : (stack3.drop 14560).take 512 = Encaps2Defs.poly16ToBytes (kyberEncE2 coins) := by
      refine poly16_slice_eq_of_stack_chunks32 hLen3 (by omega) ?_
      intro k
      have hFull := Decaps768ReencNoiseCbdPure.hwCbd2Full_eq_polyVec128 sh8 k
      dsimp only [kyberEncE2]
      rw [← hFull]
      by_cases hk16 : k.val < 16
      · simp only [hk16, ↓reduceDIte]
        rw [← hOutLo ⟨k.val, hk16⟩]
        exact list_slice_eq_of_getElem? fun j ha hb => hPres3 j (by omega) (by omega) (by omega)
      · simp only [hk16, ↓reduceDIte]
        have hOff : 14560 + 16 * k.val = 14816 + 16 * (k.val - 16) := by omega
        rw [hOff]
        exact hOutHi ⟨k.val - 16, by omega⟩
    have hPresAll : ∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) → ¬ (14560 ≤ idx ∧ idx < 15072) →
        stack3[idx]? = stack[idx]? := by
      intro idx hLt h1 h2
      rw [hPres3 idx hLt h1 (by omega), hPres2 idx hLt h1 (by omega), hPres1 idx hLt (by omega)]
    exact hCont stack3 hLen3 hE2 hPresAll

/-! ## Section 5: Island B1 (`b271..b279` → `b280`: `CBD2(e1)` for 4 polys) -/

/-- Block `271`: finishes gathering `sh5[32..64)`, `sh6`, `sh7` into `[30576..31088)`
    (`sh4 ++ sh5 ++ sh6 ++ sh7`) and branches to `b272`. -/
private theorem b271_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    (hLen : stack.length = 34800)
    (hSh4 : (stack.drop 30576).take 128 = shake256List 128 (coins ++ [4#8]))
    (hSh5_0 : (stack.drop 30704).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 0).take 16)
    (hSh5_1 : (stack.drop 30720).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 16).take 16)
    (hSh5_4 : (stack.drop 30768).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 64).take 16)
    (hSh5_5 : (stack.drop 30784).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 80).take 16)
    (hSh5_6 : (stack.drop 30800).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 96).take 16)
    (hSh5_7 : (stack.drop 30816).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 112).take 16)
    (hSh6 : (stack.drop 34016).take 128 = shake256List 128 (coins ++ [6#8]))
    (hSh7 : (stack.drop 14560).take 128 = shake256List 128 (coins ++ [7#8]))
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 34800 →
      (∀ i : Fin 4, (stack1.drop (30576 + 128 * i.val)).take 128 =
        shake256List 128 (coins ++ [BitVec.ofNat 8 (4 + i.val)])) →
      (∀ idx < 34800,
        ¬ (30736 ≤ idx ∧ idx < 30768) → ¬ (30832 ≤ idx ∧ idx < 31088) →
        stack1[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 272
          [.int .w64 0#64, .int .w64 (ab 0 + 30576#64), .int .w64 (ab 0 + 28496#64),
           .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 34864#64)] regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 271
        ([.val (.int .w64 0#64), .ptr 0 30576, .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
          .val (.v128 (word128OfBytesLE (shake256List 128 (coins ++ [5#8])) 48)),
          .val (.v128 (word128OfBytesLE (shake256List 128 (coins ++ [7#8])) 64)),
          .val (.v128 (word128OfBytesLE (shake256List 128 (coins ++ [5#8])) 32))].map
            (SymVal.eval (kyberDecNoiseBases envCtx ab))) regs := by
  let sh4 := shake256List 128 (coins ++ [4#8])
  let sh5 := shake256List 128 (coins ++ [5#8])
  let sh6 := shake256List 128 (coins ++ [6#8])
  let sh7 := shake256List 128 (coins ++ [7#8])
  have hSh5L : sh5.length = 128 := shake256List_length 128 _
  have hSh6L : sh6.length = 128 := shake256List_length 128 _
  have hSh7L : sh7.length = 128 := shake256List_length 128 _
  let fChunkOf (f6 f7 : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
    if 2126 ≤ k ∧ k < 2134 then f6 (k - 2126)
    else if 910 ≤ k ∧ k < 918 then f7 (k - 910)
    else word128OfBytesLE stack (16 * k)
  let f6Real : Nat → BitVec 128 := fun j => word128OfBytesLE sh6 (16 * j)
  let f7Real : Nat → BitVec 128 := fun j => word128OfBytesLE sh7 (16 * j)
  have hOrig : ∀ k, 16 * k + 16 ≤ 34800 →
      (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunkOf f6Real f7Real k)) := by
    intro k hk
    dsimp only [fChunkOf, f6Real, f7Real]
    split
    · rename_i h6
      have hEq := (chunk16_of_slice128 hLen (by omega) hSh6L hSh6 (j := k - 2126) (by omega)).2
      have hOff : 34016 + 16 * (k - 2126) = 16 * k := by omega
      rwa [hOff] at hEq
    · split
      · rename_i h7
        have hEq := (chunk16_of_slice128 hLen (by omega) hSh7L hSh7 (j := k - 910) (by omega)).2
        have hOff : 14560 + 16 * (k - 910) = 16 * k := by omega
        rwa [hOff] at hEq
      · exact (val_encodeLE_w128_chunk (by omega)).symm
  -- Abstract f6, f7, v5_2, v5_3, v7_4 so `rfl` is completely symbolic and instantaneous!
  have hSim : ∀ (f6 f7 : Nat → BitVec 128) (v5_2 v5_3 v7_4 : BitVec 128),
      let sb0 : SymBuf := { base := ab 0, len := 34800, chunk16 := some (fChunkOf f6 f7) }
      (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        1 271
        [.val (.int .w64 0#64), .ptr 0 30576, .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
         .val (.v128 v5_3), .val (.v128 v7_4), .val (.v128 v5_2)]
        [sb0]).bind (fun (b1, a1, bs1) =>
      match bs1 with
      | [sb1] =>
          let wrOk := sb1.cache16.all fun p =>
            (30736 ≤ p.1 && p.1 < 30768) || (30832 ≤ p.1 && p.1 < 31088)
          let s5_2 := lookupNat sb1.cache16 30736
          let s5_3 := lookupNat sb1.cache16 30752
          let s6 := (List.finRange 8).map fun j => lookupNat sb1.cache16 (30832 + 16 * j.val)
          let s7 := (List.finRange 8).map fun j => lookupNat sb1.cache16 (30960 + 16 * j.val)
          some (b1, a1, sb1.len, sb1.dq, sb1.chunk16.isSome, wrOk, s5_2, s5_3, s6, s7)
      | _ => none) =
      some (272, [.val (.int .w64 0#64), .ptr 0 30576, .ptr 0 28496, .ptr 0 14560, .ptr 0 34864],
        34800, .full, true, true, some v5_2, some v5_3,
        (List.finRange 8).map fun j => some (f6 j.val),
        (List.finRange 8).map fun j => some (if j.val == 4 then v7_4 else f7 j.val)) := by
    intro _ _ _ _ _; simp only [runBrChain_eq_FE]; rfl
  let fChunk := fChunkOf f6Real f7Real
  let sb0 : SymBuf := { base := ab 0, len := 34800, chunk16 := some fChunk }
  let bases : Nat → BitVec 64 := symBases [sb0]
  have hAlloca : ∀ slot sv, (fun s => if s == 0 then some (SymVal.ptr 0 0) else none) slot = some sv →
      sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot <;> simp at h; subst h; rfl
  have hSymEmpty : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  refine arm64WpPromotedBlock_of_stack_bufReaches
    (nb := 272)
    (nextArgs := [.int .w64 0#64, .int .w64 (ab 0 + 30576#64), .int .w64 (ab 0 + 28496#64),
                  .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 34864#64)])
    (P := fun stack1 =>
      stack1.length = 34800 ∧
      (∀ i : Fin 4, (stack1.drop (30576 + 128 * i.val)).take 128 =
        shake256List 128 (coins ++ [BitVec.ofNat 8 (4 + i.val)])) ∧
      (∀ idx < 34800,
        ¬ (30736 ≤ idx ∧ idx < 30768) → ¬ (30832 ≤ idx ∧ idx < 31088) →
        stack1[idx]? = stack[idx]?))
    ?_ (fun stack1 ⟨hL, hSh, hPr⟩ => hCont stack1 hL hSh hPr)
  have hSimInst := hSim f6Real f7Real
    (word128OfBytesLE sh5 32) (word128OfBytesLE sh5 48) (word128OfBytesLE sh7 64)
  rcases Option.bind_eq_some_iff.mp hSimInst with ⟨⟨b1, a1, bs1⟩, hRun1, hEq1⟩
  cases bs1 with
  | nil => cases hEq1
  | cons sb1 r1 =>
    cases r1 with
    | cons _ _ => cases hEq1
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq1
      rcases hEq1 with ⟨rfl, rfl, hL1, hDq1, hChS1, hWr1, hLk5_2, hLk5_3, hLk6, hLk7⟩
      have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack] :=
        symBufsMatch_cons
          (by dsimp only [sb0]; rw [← hLen]; exact init_chunk16_noConst (by omega)
                (by rw [hLen]; exact hOrig))
          symBufsMatch_nil
      have hArgs0 :
          ([.val (.int .w64 0#64), .ptr 0 30576, .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
            .val (.v128 (word128OfBytesLE sh5 48)),
            .val (.v128 (word128OfBytesLE sh7 64)),
            .val (.v128 (word128OfBytesLE sh5 32))].map
              (SymVal.eval (kyberDecNoiseBases envCtx ab))) =
          ([.val (.int .w64 0#64), .ptr 0 30576, .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
            .val (.v128 (word128OfBytesLE sh5 48)),
            .val (.v128 (word128OfBytesLE sh7 64)),
            .val (.v128 (word128OfBytesLE sh5 32))].map (SymVal.eval bases)) := rfl
      rw [hArgs0]
      refine bufReaches_runBrChain 1 (symBases_agree [sb0]) hSymEmpty hAlloca hRun1 hM0 ?_
      intro m1 hM1
      rcases symBufsMatch_cons_elim hM1 with ⟨c1, mR1, rfl, hMC1, hMR1⟩
      rw [symBufsMatch_nil_elim hMR1]
      rcases hMC1 with ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16, hSC8, hSCh⟩
      have hBase1 : sb1.base = ab 0 := (runBrChain_preserves_bases 1 hRun1 (symBases_agree [sb0])) 0 sb1 rfl
      have hLen1 : stack1.length = 34800 := by rw [hSL1, hL1]
      have hChOr0 : ∀ sb, ([sb0] : List SymBuf)[0]? = some sb → sb.chunk16 = some fChunk ∨ sb.chunk16 = none := by
        intro sb h; cases h; exact Or.inl rfl
      have hEndCh1 : sb1.chunk16 = some fChunk :=
        chunk16_eq_some_of_or_none ((runBrChain_preserves_chunk16_or_none 1 hRun1 hChOr0) sb1 rfl) hChS1
      have hMRec1 : sb1.Matches (.init sb1.base sb1.dq stack1) :=
        ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16, hSC8, hSCh⟩
      have hPres1 : ∀ idx < 34800,
          ¬ (30736 ≤ idx ∧ idx < 30768) → ¬ (30832 ≤ idx ∧ idx < 31088) →
          stack1[idx]? = stack[idx]? := by
        intro idx hLt hOut1 hOut2
        refine stack_getElem?_eq_of_chunk16 hMRec1 hEndCh1
          (by rw [hL1]; exact hOrig) (by rw [hL1]) (by rw [hL1]; exact hLt) ?_
        refine lookupNat_none_of_all sb1.cache16 (16 * (idx / 16)) ?_
        rw [List.all_eq_true]
        intro p hp
        have hP := List.all_eq_true.mp hWr1 p hp
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP
        simp only [Bool.not_eq_true']
        exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
      have hAllSh : ∀ i : Fin 4, (stack1.drop (30576 + 128 * i.val)).take 128 =
          shake256List 128 (coins ++ [BitVec.ofNat 8 (4 + i.val)]) := by
        intro i
        fin_cases i
        · -- i = 0: sh4 at 30576..30704 (untouched!)
          have hEq := list_slice_eq_of_getElem? (xs := stack1) (ys := stack) (off := 30576) (len := 128)
            fun j ha hb => hPres1 j (by omega) (by omega) (by omega)
          simpa using hEq.trans hSh4
        · -- i = 1: sh5 at 30704..30832 (0,1,4..7 untouched; 2,3 from hLk5_2/hLk5_3)
          have hP : ∀ off, (off = 30704 ∨ off = 30720 ∨ off = 30768 ∨ off = 30784 ∨ off = 30800 ∨ off = 30816) →
              (stack1.drop off).take 16 = (stack.drop off).take 16 := by
            intro off ho
            exact list_slice_eq_of_getElem? fun j ha hb =>
              hPres1 j (by omega)
                (by rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
                (by rcases ho with rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
          have h2 : (stack1.drop 30736).take 16 = (sh5.drop 32).take 16 := by
            rw [slice16_eq_of_get_cache16 hMRec1 hLk5_2, val_encodeLE_w128_chunk (by omega)]
          have h3 : (stack1.drop 30752).take 16 = (sh5.drop 48).take 16 := by
            rw [slice16_eq_of_get_cache16 hMRec1 hLk5_3, val_encodeLE_w128_chunk (by omega)]
          exact slice128_eq_of_chunks8 hLen1 (by omega) hSh5L
            ((hP 30704 (by omega)).trans hSh5_0) ((hP 30720 (by omega)).trans hSh5_1) h2 h3
            ((hP 30768 (by omega)).trans hSh5_4) ((hP 30784 (by omega)).trans hSh5_5)
            ((hP 30800 (by omega)).trans hSh5_6) ((hP 30816 (by omega)).trans hSh5_7)
        · -- i = 2: sh6 at 30832..30960 (all 8 chunks from hLk6)
          have h6c : ∀ j : Fin 8, (stack1.drop (30832 + 16 * j.val)).take 16 = (sh6.drop (16 * j.val)).take 16 := by
            intro j
            have hAt := congrArg (fun l => l[j.val]?) hLk6
            have hFr : (List.finRange 8)[j.val]? = some j := by rw [List.getElem?_eq_getElem (by simp)]; simp
            simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hAt
            rw [slice16_eq_of_get_cache16 hMRec1 hAt]
            exact val_encodeLE_w128_chunk (by omega)
          exact slice128_eq_of_chunks8 hLen1 (by omega) hSh6L
            (h6c 0) (h6c 1) (h6c 2) (h6c 3) (h6c 4) (h6c 5) (h6c 6) (h6c 7)
        · -- i = 3: sh7 at 30960..31088 (all 8 chunks from hLk7)
          have h7c : ∀ j : Fin 8, (stack1.drop (30960 + 16 * j.val)).take 16 = (sh7.drop (16 * j.val)).take 16 := by
            intro j
            have hAt := congrArg (fun l => l[j.val]?) hLk7
            have hFr : (List.finRange 8)[j.val]? = some j := by rw [List.getElem?_eq_getElem (by simp)]; simp
            simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hAt
            rw [slice16_eq_of_get_cache16 hMRec1 hAt]
            fin_cases j <;> exact val_encodeLE_w128_chunk (by omega)
          exact slice128_eq_of_chunks8 hLen1 (by omega) hSh7L
            (h7c 0) (h7c 1) (h7c 2) (h7c 3) (h7c 4) (h7c 5) (h7c 6) (h7c 7)
      exact BufReaches.done _ _ _ _ ⟨stack1, rfl, by rw [hBase1, hDq1], ⟨hLen1, hAllSh, hPres1⟩⟩

/-- Single inner `CBD2` iteration (`b273..b278`) for polynomial `i : Fin 4` and half `half : Bool`
    of `e1[i]`: reads 64 bytes at `30576 + 128*i + (if half then 64 else 0)`, writes 16 output
    vectors to `14560 + (if half then 256 else 0) + 16*m`, and preserves everything outside
    `[1792..2208) ∪ [outOff..outOff + 256)`. -/
private def fIn4 (c0 c1 c2 c3 : BitVec 128) : Nat → BitVec 128
  | 0 => c0
  | 1 => c1
  | 2 => c2
  | _ => c3

private theorem arm64WpPromotedBlock_of_stackSplitIn64_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {b nb : BlockId} {args nextArgs : List Val} {regs : RegEnv}
    {stack : List (BitVec 8)} {inOff : Nat} {P : List (BitVec 8) → Prop}
    (hLen : stack.length = 34800)
    (hInLo : 30576 ≤ inOff) (hInHi : inOff + 64 ≤ 34800)
    (hReach : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ sLo : List (BitVec 8),
        out = .jump nb nextArgs regs ∧
        m' = [.init (ab 0) .full sLo, .init (ab 0 + BitVec.ofNat 64 inOff) .full ((stack.drop inOff).take 64)] ∧
        sLo.length = 30576 ∧ P (sLo ++ stack.drop 30576))
      b args regs
      [.init (ab 0) .full (stack.take 30576),
       .init (ab 0 + BitVec.ofNat 64 inOff) .full ((stack.drop inOff).take 64)]
      arm64BufRawSem)
    (hCont : ∀ stack' : List (BitVec 8), P stack' →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost nb nextArgs regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost b args regs := by
  let sHi := stack.drop 30576
  have hHiL : sHi.length = 4224 := by simp [sHi, hLen]
  have hSplit0 : ptsTo (ab 0) .full stack =
      (ptsTo (ab 0) .full (stack.take 30576) ∗ ptsTo (ab 0 + 30576#64) .full sHi) := by
    conv_lhs => rw [← List.take_append_drop 30576 stack]
    rw [ptsTo_append (by rw [List.length_take, List.length_drop, hLen]; omega)]
    rw [show (stack.take 30576).length = 30576 by rw [List.length_take, hLen]; omega]
  have hSplitHi := ptsTo_split_slice (base := ab 0 + 30576#64) (bs := sHi) (off := inOff - 30576) (len := 64)
    (by omega) (by omega)
  have hInSlice : (sHi.drop (inOff - 30576)).take 64 = (stack.drop inOff).take 64 := by
    simp only [sHi, List.drop_drop, show 30576 + (inOff - 30576) = inOff by omega]
  have hInAddr : ab 0 + 30576#64 + BitVec.ofNat 64 (inOff - 30576) = ab 0 + BitVec.ofNat 64 inOff := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
  rw [hInSlice, hInAddr] at hSplitHi
  let Frest : SepProp :=
    ptsTo (ab 0 + 30576#64) .full (sHi.take (inOff - 30576)) ∗
    ptsTo (ab 0 + 30576#64 + BitVec.ofNat 64 (inOff - 30576 + 64)) .full (sHi.drop (inOff - 30576 + 64)) ∗ F
  have hM0 : (ptsTo (ab 0) .full stack ∗ F) =
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0) .full (stack.take 30576),
         .init (ab 0 + BitVec.ofNat 64 inOff) .full ((stack.drop inOff).take 64)] ∗ Frest) := by
    rw [hSplit0, hSplitHi]; simp [interpBufMem, interpBufCell, Frest]; sep_perm
  rw [hM0]
  refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencNoise_keptPlan_valid
    (bufReaches_keptAllocaPlan hReach) ?_ ?_
  · intro nb' nvs' nrs' m' ⟨sLo, hOut, hM', hLoL, hP⟩
    cases hOut; subst hM'
    have hRe : (interpBufMem arm64V4Arch.logic
          [.init (ab 0) .full sLo,
           .init (ab 0 + BitVec.ofNat 64 inOff) .full ((stack.drop inOff).take 64)] ∗ Frest) =
        (ptsTo (ab 0) .full (sLo ++ sHi) ∗ F) := by
      have hApp : ptsTo (ab 0) .full (sLo ++ sHi) =
          (ptsTo (ab 0) .full sLo ∗ ptsTo (ab 0 + 30576#64) .full sHi) := by
        rw [ptsTo_append (by simp [hLoL, hHiL]), hLoL]
      rw [hApp, hSplitHi]; simp [interpBufMem, interpBufCell, Frest]; sep_perm
    rw [hRe]; exact hCont (sLo ++ sHi) hP
  · intro _ _ _ ⟨_, hOut, _⟩; cases hOut

private theorem b273_iter_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack sh64 : List (BitVec 8)}
    {i : Fin 4} {half : Bool}
    (hLen : stack.length = 34800)
    (hCsts : stackHasDecCbd2Csts stack)
    (hShL : sh64.length = 64)
    (hSh : (stack.drop (30576 + 128 * i.val + if half then 64 else 0)).take 64 = sh64)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∀ m : Fin 16,
        (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
          Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m))) →
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ ((if half then 14816 else 14560) ≤ idx ∧ idx < (if half then 14816 else 14560) + 256) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost
          (if half then 279 else 273)
          (if half then
            [.int .w64 (BitVec.ofNat 64 i.val),
             .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
             .int .w64 (BitVec.ofNat 64 (i.val + 1)),
             .int .w64 (ab 0 + 28496#64),
             .int .w64 (ab 0 + 14560#64),
             .int .w64 (ab 0 + 34864#64)]
           else
            [.int .w64 (BitVec.ofNat 64 i.val),
             .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
             .int .w64 (BitVec.ofNat 64 (i.val + 1)),
             .int .w64 (ab 0 + 28496#64),
             .int .w64 (ab 0 + 14560#64),
             .int .w64 (ab 0 + 34864#64),
             .int .w64 256#64,
             .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val + 64))]) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 273
        [.int .w64 (BitVec.ofNat 64 i.val),
         .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
         .int .w64 (BitVec.ofNat 64 (i.val + 1)),
         .int .w64 (ab 0 + 28496#64),
         .int .w64 (ab 0 + 14560#64),
         .int .w64 (ab 0 + 34864#64),
         .int .w64 (if half then 256#64 else 0#64),
         .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val + if half then 64 else 0))] regs := by
  let inOff : Nat := 30576 + 128 * i.val + if half then 64 else 0
  let sLo0 := stack.take 30576
  have hLo0L : sLo0.length = 30576 := by rw [List.length_take, hLen]; omega
  let fChunk : Nat → BitVec 128 := fun k =>
    match decCbd2CstChunk k with
    | some v => v
    | none => word128OfBytesLE sLo0 (16 * k)
  have hOrig : ∀ k, 16 * k + 16 ≤ 30576 →
      (sLo0.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunk k)) := by
    intro k hk
    have hLoSl : (sLo0.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 := by
      have := slice_of_slice (bs := stack) (o1 := 0) (l1 := 30576) (o2 := 16 * k) (l2 := 16) (by omega)
      simpa [sLo0] using this
    dsimp only [fChunk]
    cases hC : decCbd2CstChunk k with
    | some v => rw [hLoSl]; exact hCsts k v hC
    | none => exact (val_encodeLE_w128_chunk (by rw [hLo0L]; omega)).symm
  have hOrigIn0 : ∀ k, 16 * k + 16 ≤ 64 →
      (sh64.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128
        (fIn4 (word128OfBytesLE sh64 0) (word128OfBytesLE sh64 16)
              (word128OfBytesLE sh64 32) (word128OfBytesLE sh64 48) k)) := by
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 => exact (val_encodeLE_w128_chunk (by omega)).symm
    | _ + 4 => omega
  have hT0 := simdDeinterleave4_16b_eq_bytes sh64 0
  have hT1 := simdDeinterleave4_16b_eq_bytes sh64 1
  have hT2 := simdDeinterleave4_16b_eq_bytes sh64 2
  have hT3 := simdDeinterleave4_16b_eq_bytes sh64 3
  generalize hC0 : word128OfBytesLE sh64 0 = c0 at hOrigIn0 hT0 hT1 hT2 hT3
  generalize hC1 : word128OfBytesLE sh64 16 = c1 at hOrigIn0 hT0 hT1 hT2 hT3
  generalize hC2 : word128OfBytesLE sh64 32 = c2 at hOrigIn0 hT0 hT1 hT2 hT3
  generalize hC3 : word128OfBytesLE sh64 48 = c3 at hOrigIn0 hT0 hT1 hT2 hT3
  let sb0 : SymBuf := { base := ab 0, len := 30576, chunk16 := some fChunk }
  let sbIn : SymBuf := { base := ab 0 + BitVec.ofNat 64 inOff, len := 64, chunk16 := some (fIn4 c0 c1 c2 c3) }
  let bases : Nat → BitVec 64 := symBases [sb0, sbIn]
  have hAlloca : ∀ slot sv, (fun s => if s == 0 then some (SymVal.ptr 0 0) else none) slot = some sv →
      sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot <;> simp at h; subst h; rfl
  have hSymEmpty : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  let t1 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c0 c1 c2 c3
  let t2 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c0 c1 c2 c3
  let t3 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c0 c1 c2 c3
  let t4 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c0 c1 c2 c3
  let w4_7 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0)
  let w0_3 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0)
  let w12_15 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0)
  let w8_11 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0)
  let m55 := 0x55555555555555555555555555555555#128
  let e0v := simdUshr4s w0_3 1 &&& m55
  let o0v := w0_3 &&& m55
  let e1v := simdUshr4s w4_7 1 &&& m55
  let o1v := w4_7 &&& m55
  let e2v := simdUshr4s w8_11 1 &&& m55
  let o2v := w8_11 &&& m55
  let e3v := simdUshr4s w12_15 1 &&& m55
  let o3v := w12_15 &&& m55
  have hOutEq : ∀ m : Fin 16,
      hwCbd2OutVec_fromEO e0v o0v e1v o1v e2v o2v e3v o3v m =
        Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m := by
    intro m
    rw [hwCbd2OutVec_eq_vecs]
    dsimp only [hwCbd2OutVec_fromEO, hwCbd2OutVec_vecs, hwCbd2PartA_vecs, hwCbd2PartA_fromT,
      e0v, o0v, e1v, o1v, e2v, o2v, e3v, o3v, w4_7, w0_3, w12_15, w8_11, t1, t2, t3, t4, m55]
    rw [hC0, hC1, hC2, hC3, hT0, hT1, hT2, hT3]
    rfl
  -- Cut 2 (`b274..b278`): parametric over opaque a0, a1, a2, a19 AND e0..o3 -> only 2 `cases half`!
  have hTail : ∀ (a0 a1 a2 a19 : BitVec 64) (e0 o0 e1 o1 e2 o2 e3 o3 : BitVec 128),
      (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        4 274
        [.val (.int .w64 a0), .val (.int .w64 a1), .val (.int .w64 a2),
         .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
         .val (.v128 (simdAdd4s e3 o3)), .val (.v128 (simdAdd4s e1 o1)),
         .val (.int .w64 (if half then 256#64 else 0#64)),
         .val (.v128 (simdAdd4s e2 o2)),
         .val (.v128 o3), .val (.v128 e3), .val (.v128 o0), .val (.v128 e0),
         .val (.v128 o1), .val (.v128 e2), .val (.v128 o2), .val (.v128 e1),
         .val (.v128 0x00030003000300030003000300030003#128),
         .val (.int .w64 a19), .ptr 0 2096, .ptr 0 2064]
        [sb0, sbIn]).bind (fun (bEnd, argsEnd, bufsEnd) =>
      (mlkemV5KyberDec_l1.blocks[278]?).bind fun blk278 =>
      (stepMlKemOpsFast (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        blk278.ops argsEnd.reverse bufsEnd).bind fun (eEnd, bufsEnd') =>
      match bufsEnd' with
      | [sbEnd, sbInEnd] =>
          let cond := symEnvGet eEnd 0
          let nextArgs := match blk278.term with
            | .condBr _ _ ta _ ea => (if half then ea else ta).map (symEnvGet eEnd)
            | _ => []
          let outOff := if half then 14816 else 14560
          let writtenOk := sbEnd.cache16.all fun p =>
            (1792 ≤ p.1 && p.1 < 2208) || (outOff ≤ p.1 && p.1 < outOff + 256)
          let outs := (List.finRange 16).map fun m => lookupNat sbEnd.cache16 (outOff + 16 * m.val)
          some (bEnd, blk278.term, cond, nextArgs, sbEnd.len, sbEnd.dq, sbEnd.chunk16.isSome, sbInEnd, writtenOk, outs)
      | _ => none) =
      some (278, .condBr 0 273 [54, 53, 52, 51, 50, 49, 45, 31] 279 [54, 53, 52, 51, 50, 49],
        .val (.bool (!half)),
        (if half then
          [.val (.int .w64 a0), .val (.int .w64 a1), .val (.int .w64 a2),
           .ptr 0 28496, .ptr 0 14560, .ptr 0 34864]
         else
          [.val (.int .w64 a0), .val (.int .w64 a1), .val (.int .w64 a2),
           .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
           .val (.int .w64 256#64), .val (.int .w64 a19)]),
        30576, .full, true, sbIn, true,
        (List.finRange 16).map fun m => some (hwCbd2OutVec_fromEO e0 o0 e1 o1 e2 o2 e3 o3 m)) := by
    intro a0 a1 a2 a19 e0 o0 e1 o1 e2 o2 e3 o3
    simp only [runBrChain_eq_FE, decBlk_eq_tree, stepMlKemOpsFast_ofArgs_eq_FE, opt_bind_map,
      noiseEnvGet_toList, noiseEnvGet_toList_apply]
    cases half <;> rfl
  -- Cut 1 (`b273`): 1 block (83 ops) — independent of `i` and `half`! Runs ONCE instead of 8x!
  have hHead : ∀ (a0 a1 a2 hVal : BitVec 64),
      runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        1 273
        [.val (.int .w64 a0), .val (.int .w64 a1), .val (.int .w64 a2),
         .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
         .val (.int .w64 hVal), .ptr 1 0]
        [sb0, sbIn] =
      some (274,
        [.val (.int .w64 a0), .val (.int .w64 a1), .val (.int .w64 a2),
         .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
         .val (.v128 (simdAdd4s e3v o3v)), .val (.v128 (simdAdd4s e1v o1v)),
         .val (.int .w64 hVal),
         .val (.v128 (simdAdd4s e2v o2v)),
         .val (.v128 o3v), .val (.v128 e3v), .val (.v128 o0v), .val (.v128 e0v),
         .val (.v128 o1v), .val (.v128 e2v), .val (.v128 o2v), .val (.v128 e1v),
         .val (.v128 0x00030003000300030003000300030003#128),
         .ptr 1 64, .ptr 0 2096, .ptr 0 2064],
        [sb0, sbIn]) := by
    intro a0 a1 a2 hVal
    simp only [runBrChain_eq_FE]; rfl
  refine arm64WpPromotedBlock_of_stackSplitIn64_bufReaches (inOff := inOff) hLen
    (by dsimp only [inOff]; have := i.isLt; cases half <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
    (by dsimp only [inOff]; have := i.isLt; cases half <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
    (P := fun stack' =>
      stack'.length = 34800 ∧
      (∀ m : Fin 16,
        (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
          Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m))) ∧
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ ((if half then 14816 else 14560) ≤ idx ∧ idx < (if half then 14816 else 14560) + 256) →
        stack'[idx]? = stack[idx]?))
    ?_ (fun stack' ⟨hL, hO, hPr⟩ => hCont stack' hL hO hPr)
  let a0v : BitVec 64 := BitVec.ofNat 64 i.val
  let a1v : BitVec 64 := ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)
  let a2v : BitVec 64 := BitVec.ofNat 64 (i.val + 1)
  let a19v : BitVec 64 := ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val + (if half then 64 else 0) + 64)
  have hM0 : SymBufsMatch [sb0, sbIn]
      [.init (ab 0) .full sLo0, .init (ab 0 + BitVec.ofNat 64 inOff) .full ((stack.drop inOff).take 64)] :=
    symBufsMatch_cons
      (by dsimp only [sb0]; rw [← hLo0L]; exact init_chunk16_noConst (by omega) (by rw [hLo0L]; exact hOrig))
      (symBufsMatch_cons
        (by dsimp only [sbIn, inOff]; rw [hSh]
            exact ⟨sh64, rfl, hShL, (by dsimp only; decide), (fun _ h => by cases h), (fun _ _ h => by cases h),
              (fun _ _ h => by cases h), (fun _ k h _ hLt => by cases h; exact hOrigIn0 k hLt)⟩)
        symBufsMatch_nil)
  have hPtrIn0 : (SymVal.ptr 1 0).eval bases = .int .w64 (ab 0 + BitVec.ofNat 64 inOff) := rfl
  have hPtrIn64 : (SymVal.ptr 1 64).eval bases = .int .w64 a19v := by
    change Val.int .w64 ((ab 0 + BitVec.ofNat 64 inOff) + 64#64) = Val.int .w64 a19v
    dsimp only [inOff, a19v]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hArgsInit :
      [Val.int .w64 a0v, .int .w64 a1v, .int .w64 a2v,
       .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 34864#64),
       .int .w64 (if half then 256#64 else 0#64),
       .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val + if half then 64 else 0))] =
      ([.val (.int .w64 a0v), .val (.int .w64 a1v), .val (.int .w64 a2v),
        .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
        .val (.int .w64 (if half then 256#64 else 0#64)), .ptr 1 0].map (SymVal.eval bases)) := by
    simp only [List.map_cons, List.map_nil, hPtrIn0]; rfl
  rw [hArgsInit]
  refine bufReaches_runBrChain 1 (symBases_agree [sb0, sbIn]) hSymEmpty hAlloca
    (hHead a0v a1v a2v (if half then 256#64 else 0#64)) hM0 ?_
  intro m1 hM1
  have hBridge274 :
      ([.val (.int .w64 a0v), .val (.int .w64 a1v), .val (.int .w64 a2v),
        .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
        .val (.v128 (simdAdd4s e3v o3v)), .val (.v128 (simdAdd4s e1v o1v)),
        .val (.int .w64 (if half then 256#64 else 0#64)),
        .val (.v128 (simdAdd4s e2v o2v)),
        .val (.v128 o3v), .val (.v128 e3v), .val (.v128 o0v), .val (.v128 e0v),
        .val (.v128 o1v), .val (.v128 e2v), .val (.v128 o2v), .val (.v128 e1v),
        .val (.v128 0x00030003000300030003000300030003#128),
        .ptr 1 64, .ptr 0 2096, .ptr 0 2064].map (SymVal.eval bases)) =
      ([.val (.int .w64 a0v), .val (.int .w64 a1v), .val (.int .w64 a2v),
        .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
        .val (.v128 (simdAdd4s e3v o3v)), .val (.v128 (simdAdd4s e1v o1v)),
        .val (.int .w64 (if half then 256#64 else 0#64)),
        .val (.v128 (simdAdd4s e2v o2v)),
        .val (.v128 o3v), .val (.v128 e3v), .val (.v128 o0v), .val (.v128 e0v),
        .val (.v128 o1v), .val (.v128 e2v), .val (.v128 o2v), .val (.v128 e1v),
        .val (.v128 0x00030003000300030003000300030003#128),
        .val (.int .w64 a19v), .ptr 0 2096, .ptr 0 2064].map (SymVal.eval bases)) := by
    simp only [List.map_cons, List.map_nil, hPtrIn64]; rfl
  rw [hBridge274]
  have hTailInst := hTail a0v a1v a2v a19v e0v o0v e1v o1v e2v o2v e3v o3v
  rcases Option.bind_eq_some_iff.mp hTailInst with ⟨⟨bEnd, argsEnd, bufsEnd⟩, hRun2, hT1⟩
  rcases Option.bind_eq_some_iff.mp hT1 with ⟨blk278, hBlk278, hT2⟩
  rcases Option.bind_eq_some_iff.mp hT2 with ⟨⟨eEnd, bufsEnd'⟩, hStep278, hT3⟩
  rcases bufsEnd' with _ | ⟨sbEnd, _ | ⟨sbInEnd, _ | _⟩⟩ <;> try cases hT3
  simp only [Option.some.injEq, Prod.mk.injEq] at hT3
  rcases hT3 with ⟨rfl, hTerm278, hCond, hNextArgs, hEndLen, hEndDq, hChSome, hSbInEq, hWrOk, hOuts⟩
  subst hSbInEq
  have hBases2 := runBrChain_preserves_bases 4 hRun2 (symBases_agree [sb0, sbIn])
  have hBasesEnd := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep278 hBases2
  refine bufReaches_runBrChain 4 (symBases_agree [sb0, sbIn]) hSymEmpty hAlloca hRun2 hM1 ?_
  intro m2 hM2
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk278 hTerm278 hBases2 hSymEmpty hAlloca
    hStep278 (by rw [hCond]; rfl) hM2 ?_
  intro mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cEnd, mR1, rfl, hMEnd0, hMR1⟩
  rcases symBufsMatch_cons_elim hMR1 with ⟨cIn, mR2, rfl, hMEndIn, hMR2⟩
  rw [symBufsMatch_nil_elim hMR2]
  rcases hMEnd0 with ⟨sLo, rfl, hSLoL, hBnd', hConst', hC16', hC8', hCh'⟩
  rcases hMEndIn with ⟨sIn', rfl, hSInL, _, _, _, _, hChIn'⟩
  have hEndBase : sbEnd.base = ab 0 := hBasesEnd 0 sbEnd rfl
  have hLoL : sLo.length = 30576 := by rw [hSLoL, hEndLen]
  have hSInEq : sIn' = (stack.drop inOff).take 64 := by
    dsimp only [inOff]; rw [hSh]; apply List.ext_getElem (by rw [hSInL, hShL])
    intro idx hi1 hi2
    have h16 := hChIn' (fIn4 c0 c1 c2 c3) (idx / 16) rfl rfl (by dsimp only [sbIn] at hSInL ⊢; omega)
    have hOrig16 := hOrigIn0 (idx / 16) (by omega)
    have hEq16 : (sIn'.drop (16 * (idx / 16))).take 16 = (sh64.drop (16 * (idx / 16))).take 16 := by
      rw [h16, hOrig16]
    have hAt := congrArg (fun l => l[idx % 16]?) hEq16
    simp only [List.getElem?_take_of_lt (by omega : idx % 16 < 16), List.getElem?_drop,
      show 16 * (idx / 16) + idx % 16 = idx by omega, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      Option.some.injEq] at hAt
    exact hAt
  have hChOr0 : ∀ sb, ([sb0, sbIn] : List SymBuf)[0]? = some sb → sb.chunk16 = some fChunk ∨ sb.chunk16 = none := by
    intro sb h; cases h; exact Or.inl rfl
  have hChOr2 := runBrChain_preserves_chunk16_or_none 4 hRun2 hChOr0
  have hChOrEnd := stepMlKemOpsFast_preserves_chunk16_or_none blk278.ops hStep278 hChOr2
  have hEndCh : sbEnd.chunk16 = some fChunk := chunk16_eq_some_of_or_none (hChOrEnd sbEnd rfl) hChSome
  have hMRec : sbEnd.Matches (.init sbEnd.base sbEnd.dq sLo) :=
    ⟨sLo, rfl, hSLoL, hBnd', hConst', hC16', hC8', hCh'⟩
  let stack' := sLo ++ stack.drop 30576
  have hLen' : stack'.length = 34800 := by simp [stack', hLoL, hLen]
  have hOutsOk : ∀ m : Fin 16,
      (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m)) := by
    intro m
    have hAt := congrArg (fun l => l[m.val]?) hOuts
    have hFr : (List.finRange 16)[m.val]? = some m := by rw [List.getElem?_eq_getElem (by simp)]; simp
    simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hAt
    have hSl := slice16_eq_of_get_cache16 hMRec hAt
    have hSlEq : (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
        (sLo.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 := by
      dsimp only [stack']
      rw [List.drop_append, List.take_append_of_le_length (by rw [List.length_drop, hLoL]; cases half <;> simp <;> omega)]
    rw [hSlEq, hSl, hOutEq m]
  have hPres : ∀ idx < 34800,
      ¬ (1792 ≤ idx ∧ idx < 2208) →
      ¬ ((if half then 14816 else 14560) ≤ idx ∧ idx < (if half then 14816 else 14560) + 256) →
      stack'[idx]? = stack[idx]? := by
    intro idx hLt h1 h2
    by_cases hLoIdx : idx < 30576
    · dsimp only [stack']
      rw [List.getElem?_append_left (by rw [hLoL]; exact hLoIdx)]
      have hLoEq : sLo[idx]? = sLo0[idx]? := by
        refine stack_getElem?_eq_of_chunk16 hMRec hEndCh
          (by rw [hEndLen]; exact hOrig) (by rw [hEndLen]) (by rw [hEndLen]; exact hLoIdx) ?_
        refine lookupNat_none_of_all sbEnd.cache16 (16 * (idx / 16)) ?_
        rw [List.all_eq_true]; intro p hp
        have hP := List.all_eq_true.mp hWrOk p hp
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP
        simp only [Bool.not_eq_true']
        show (p.1 == 16 * (idx / 16)) = false
        cases half <;> simp at hP h2 <;> exact beq_false_of_ne (by omega)
      rw [hLoEq]; dsimp only [sLo0]; exact List.getElem?_take_of_lt hLoIdx
    · dsimp only [stack']
      rw [List.getElem?_append_right (by rw [hLoL]; omega), hLoL, List.getElem?_drop,
        show 30576 + (idx - 30576) = idx by omega]
  cases half
  · simp only [Bool.not_false, ↓reduceIte]
    have hNext' : ([54, 53, 52, 51, 50, 49, 45, 31].map (symEnvGet eEnd)) =
        [.val (.int .w64 a0v), .val (.int .w64 a1v), .val (.int .w64 a2v),
         .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
         .val (.int .w64 256#64), .val (.int .w64 a19v)] := by
      simpa [hTerm278] using hNextArgs
    rw [hNext']
    exact BufReaches.done _ _ _ _ ⟨sLo, rfl, by rw [hEndBase, hEndDq, hSInEq], hLoL, hLen', hOutsOk, hPres⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hNext' : ([54, 53, 52, 51, 50, 49].map (symEnvGet eEnd)) =
        [.val (.int .w64 a0v), .val (.int .w64 a1v), .val (.int .w64 a2v),
         .ptr 0 28496, .ptr 0 14560, .ptr 0 34864] := by
      simpa [hTerm278] using hNextArgs
    rw [hNext']
    exact BufReaches.done _ _ _ _ ⟨sLo, rfl, by rw [hEndBase, hEndDq, hSInEq], hLoL, hLen', hOutsOk, hPres⟩

/-- Single outer polynomial iteration `i : Fin 4` (`b272 → b273..b278 × 2 → b279 → b272 / b280`):
    computes `e1[i] = kyberEncE1 coins i` into `[28496 + 512*i .. +512)`, preserving every byte
    outside `[1792..2208) ∪ [14560..15072) ∪ [28496 + 512*i .. +512)`. -/
private theorem b272_iter_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    {i : Fin 4}
    (hLen : stack.length = 34800)
    (hCsts : stackHasDecCbd2Csts stack)
    (hShI : (stack.drop (30576 + 128 * i.val)).take 128 =
      shake256List 128 (coins ++ [BitVec.ofNat 8 (4 + i.val)]))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (stack'.drop (28496 + 512 * i.val)).take 512 = Encaps2Defs.poly16ToBytes (kyberEncE1 coins i) →
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ (14560 ≤ idx ∧ idx < 15072) →
        ¬ (28496 + 512 * i.val ≤ idx ∧ idx < 28496 + 512 * i.val + 512) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost
          (if i.val < 3 then 272 else 280)
          (if i.val < 3 then
            [.int .w64 (BitVec.ofNat 64 (i.val + 1)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * (i.val + 1))),
             .int .w64 (ab 0 + 28496#64),
             .int .w64 (ab 0 + 14560#64),
             .int .w64 (ab 0 + 34864#64)]
           else [.int .w64 (ab 0 + 34864#64)]) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 272
        [.int .w64 (BitVec.ofNat 64 i.val),
         .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
         .int .w64 (ab 0 + 28496#64),
         .int .w64 (ab 0 + 14560#64),
         .int .w64 (ab 0 + 34864#64)] regs := by
  let shI := shake256List 128 (coins ++ [BitVec.ofNat 8 (4 + i.val)])
  have hShIL : shI.length = 128 := shake256List_length 128 _
  -- Step 1: b272 (zeroes [14560..15072), passes arg[1] as `.val` so `0#64 ||| arg[1]` works!)
  let fInit : Nat → BitVec 128 := fun k => word128OfBytesLE stack (16 * k)
  let sb0 : SymBuf := { base := ab 0, len := 34800, chunk16 := some fInit }
  let bases0 : Nat → BitVec 64 := symBases [sb0]
  have hAlloca0 : ∀ slot sv, (fun s => if s == 0 then some (SymVal.ptr 0 0) else none) slot = some sv →
      sv.eval bases0 = .int .w64 (ab slot) := by
    intro slot sv h; cases slot <;> simp at h; subst h; rfl
  have hSymEmpty0 : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval bases0 = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  have hB272 : ∀ (inPtr : BitVec 64),
      (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        1 272
        [.val (.int .w64 (BitVec.ofNat 64 i.val)), .val (.int .w64 inPtr),
         .ptr 0 28496, .ptr 0 14560, .ptr 0 34864]
        [sb0]).bind (fun (b1, a1, bs1) =>
      match bs1 with
      | [sb1] =>
          let wrOk := sb1.cache16.all fun p => 14560 ≤ p.1 && p.1 < 15072
          some (b1, a1, sb1.len, sb1.dq, sb1.chunk16.isSome, wrOk)
      | _ => none) =
      some (273,
        [.val (.int .w64 (BitVec.ofNat 64 i.val)), .val (.int .w64 inPtr),
         .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))),
         .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
         .val (.int .w64 0#64), .val (.int .w64 (0#64 ||| inPtr))],
        34800, .full, true, true) := by
    intro inPtr; simp only [runBrChain_eq_FE]; fin_cases i <;> rfl
  let inPtrV : BitVec 64 := ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)
  refine arm64WpPromotedBlock_of_stack_bufReaches
    (nb := 273)
    (nextArgs := [.int .w64 (BitVec.ofNat 64 i.val), .int .w64 inPtrV,
                  .int .w64 (BitVec.ofNat 64 (i.val + 1)),
                  .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 14560#64),
                  .int .w64 (ab 0 + 34864#64), .int .w64 0#64, .int .w64 inPtrV])
    (P := fun stack1 =>
      stack1.length = 34800 ∧
      (∀ idx < 34800, ¬ (14560 ≤ idx ∧ idx < 15072) → stack1[idx]? = stack[idx]?))
    ?_ ?_
  · rcases Option.bind_eq_some_iff.mp (hB272 inPtrV) with ⟨⟨b1, a1, bs1⟩, hRun1, hEq1⟩
    cases bs1 with
    | nil => cases hEq1
    | cons sb1 r1 =>
      cases r1 with
      | cons _ _ => cases hEq1
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq1
        rcases hEq1 with ⟨rfl, rfl, hL1, hDq1, hChS1, hWr1⟩
        have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack] :=
          symBufsMatch_cons
            (by dsimp only [sb0]; rw [← hLen]; exact init_chunk16_noConst (by omega)
                  (fun k hk => (val_encodeLE_w128_chunk hk).symm))
            symBufsMatch_nil
        have hArgs0 :
            [Val.int .w64 (BitVec.ofNat 64 i.val), .int .w64 inPtrV,
             .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 34864#64)] =
            ([.val (.int .w64 (BitVec.ofNat 64 i.val)), .val (.int .w64 inPtrV),
              .ptr 0 28496, .ptr 0 14560, .ptr 0 34864].map (SymVal.eval bases0)) := rfl
        rw [hArgs0]
        refine bufReaches_runBrChain 1 (symBases_agree [sb0]) hSymEmpty0 hAlloca0 hRun1 hM0 ?_
        intro m1 hM1
        rcases symBufsMatch_cons_elim hM1 with ⟨c1, mR1, rfl, hMC1, hMR1⟩
        rw [symBufsMatch_nil_elim hMR1]
        rcases hMC1 with ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16, hSC8, hSCh⟩
        have hBase1 : sb1.base = ab 0 := (runBrChain_preserves_bases 1 hRun1 (symBases_agree [sb0])) 0 sb1 rfl
        have hChOr0 : ∀ sb, ([sb0] : List SymBuf)[0]? = some sb → sb.chunk16 = some fInit ∨ sb.chunk16 = none := by
          intro sb h; cases h; exact Or.inl rfl
        have hEndCh1 : sb1.chunk16 = some fInit :=
          chunk16_eq_some_of_or_none ((runBrChain_preserves_chunk16_or_none 1 hRun1 hChOr0) sb1 rfl) hChS1
        have hMRec1 : sb1.Matches (.init sb1.base sb1.dq stack1) :=
          ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16, hSC8, hSCh⟩
        have hZeroOr : (0#64 ||| inPtrV) = inPtrV := BitVec.zero_or
        refine BufReaches.done _ _ _ _ ⟨stack1, by simp [SymVal.eval, bases0, symBases, sb0, hZeroOr],
          by rw [hBase1, hDq1], ⟨by rw [hSL1, hL1], ?_⟩⟩
        intro idx hLt hOut
        refine stack_getElem?_eq_of_chunk16 hMRec1 hEndCh1
          (fun k hk => (val_encodeLE_w128_chunk (by rw [hLen, ← hL1]; exact hk)).symm)
          (by rw [hL1]) (by rw [hL1]; exact hLt) ?_
        refine lookupNat_none_of_all sb1.cache16 (16 * (idx / 16)) ?_
        rw [List.all_eq_true]
        intro p hp
        have hP := List.all_eq_true.mp hWr1 p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
        simp only [Bool.not_eq_true']
        exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
  · -- Step 2: 2× inner CBD2 (`b273..b278`), then Step 3: `b279` 512B copy to `e1[i]`
    intro stack1 ⟨hLen1, hPres1⟩
    have hCsts1 : stackHasDecCbd2Csts stack1 :=
      stackHasDecCbd2Csts_of_pres hCsts fun j ha hb => hPres1 j (by omega) (by omega)
    have hShI1 : (stack1.drop (30576 + 128 * i.val)).take 128 = shI := by
      have hEq := list_slice_eq_of_getElem? (xs := stack1) (ys := stack) (off := 30576 + 128 * i.val) (len := 128)
        fun j ha hb => hPres1 j (by omega) (by omega)
      rw [hEq]; exact hShI
    have hLo1 : (stack1.drop (30576 + 128 * i.val)).take 64 = shI.take 64 := by
      have hSl := slice_of_slice (bs := stack1) (o1 := 30576 + 128 * i.val) (l1 := 128) (o2 := 0) (l2 := 64) (by omega)
      rw [hShI1] at hSl
      simpa using hSl.symm
    refine b273_iter_wp (i := i) (half := false) (sh64 := shI.take 64) hLen1 hCsts1
      (by rw [List.length_take, hShIL]; omega) (by simpa using hLo1) ?_
    intro stack2 hLen2 hOutLo hPres2
    simp only [Bool.false_eq_true, ↓reduceIte] at hOutLo hPres2 ⊢
    have hCsts2 : stackHasDecCbd2Csts stack2 :=
      stackHasDecCbd2Csts_of_pres hCsts1 fun j ha hb => hPres2 j (by omega) (by omega) (by omega)
    have hHi2 : (stack2.drop (30576 + 128 * i.val + 64)).take 64 = shI.drop 64 := by
      have hEq := list_slice_eq_of_getElem? (xs := stack2) (ys := stack1) (off := 30576 + 128 * i.val + 64) (len := 64)
        fun j ha hb => hPres2 j (by omega) (by omega) (by omega)
      rw [hEq]
      have hSl := slice_of_slice (bs := stack1) (o1 := 30576 + 128 * i.val) (l1 := 128) (o2 := 64) (l2 := 64) (by omega)
      rw [hShI1] at hSl
      have hTk : (shI.drop 64).take 64 = shI.drop 64 :=
        List.take_of_length_le (by rw [List.length_drop, hShIL])
      rw [hTk] at hSl; exact hSl.symm
    refine b273_iter_wp (i := i) (half := true) (sh64 := shI.drop 64) hLen2 hCsts2
      (by rw [List.length_drop, hShIL]) (by simpa using hHi2) ?_
    intro stack3 hLen3 hOutHi hPres3
    simp only [↓reduceIte] at hOutHi hPres3 ⊢
    -- Step 3: `b279` copies 32 chunks [14560..15072) -> [28496 + 512*i .. +512)
    have hPoly3 : ∀ k : Fin 32,
        (stack3.drop (14560 + 16 * k.val)).take 16 =
          Val.encodeLE .w128 (.v128 (PolyVec128 (kyberEncE1 coins i) k)) := by
      intro k
      have hFull := Decaps768ReencNoiseCbdPure.hwCbd2Full_eq_polyVec128 shI k
      have hE1Eq : kyberEncE1 coins i = neonCbd2Poly16 shI := rfl
      rw [hE1Eq, ← hFull]
      by_cases hk16 : k.val < 16
      · simp only [hk16, ↓reduceDIte]
        rw [← hOutLo ⟨k.val, hk16⟩]
        exact list_slice_eq_of_getElem? fun j ha hb => hPres3 j (by omega) (by omega) (by omega)
      · simp only [hk16, ↓reduceDIte]
        have hOff : 14560 + 16 * k.val = 14816 + 16 * (k.val - 16) := by omega
        rw [hOff]
        exact hOutHi ⟨k.val - 16, by omega⟩
    let fCopyOf (fP : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
      if 910 ≤ k ∧ k < 942 then fP (k - 910) else word128OfBytesLE stack3 (16 * k)
    let fPolyReal : Nat → BitVec 128 := fun j =>
      if hj : j < 32 then PolyVec128 (kyberEncE1 coins i) ⟨j, hj⟩ else 0#128
    have hOrig3 : ∀ k, 16 * k + 16 ≤ 34800 →
        (stack3.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fCopyOf fPolyReal k)) := by
      intro k hk
      dsimp only [fCopyOf, fPolyReal]
      split
      · rename_i hP
        have hLt32 : k - 910 < 32 := by omega
        simp only [hLt32, ↓reduceDIte]
        have hEq := hPoly3 ⟨k - 910, hLt32⟩
        have hOff : 14560 + 16 * (k - 910) = 16 * k := by omega
        rwa [hOff] at hEq
      · exact (val_encodeLE_w128_chunk (by omega)).symm
    have hB279 : ∀ (fP : Nat → BitVec 128),
        let sb3 : SymBuf := { base := ab 0, len := 34800, chunk16 := some (fCopyOf fP) }
        (mlkemV5KyberDec_l1.blocks[279]?).bind (fun blk279 =>
        (stepMlKemOpsFast (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
          blk279.ops
          ([.val (.int .w64 (BitVec.ofNat 64 i.val)),
            .ptr 0 (30576 + 128 * i.val),
            .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))),
            .ptr 0 28496, .ptr 0 14560, .ptr 0 34864]).reverse
          [sb3]).bind fun (eEnd, bufsEnd) =>
        match bufsEnd with
        | [sbEnd] =>
            let cond := symEnvGet eEnd 0
            let nextArgs := match blk279.term with
              | .condBr _ _ ta _ ea => (if i.val < 3 then ta else ea).map (symEnvGet eEnd)
              | _ => []
            let dst := 28496 + 512 * i.val
            let wrOk := sbEnd.cache16.all fun p => dst ≤ p.1 && p.1 < dst + 512
            let outs := (List.finRange 32).map fun k => lookupNat sbEnd.cache16 (dst + 16 * k.val)
            some (blk279.term, cond, nextArgs, sbEnd.len, sbEnd.dq, sbEnd.chunk16.isSome, wrOk, outs)
        | _ => none) =
        some (.condBr 0 272 [115, 123, 143, 142, 141] 280 [141],
          .val (.bool (decide (i.val < 3))),
          (if i.val < 3 then
            [.val (.int .w64 (BitVec.ofNat 64 (i.val + 1))),
             .ptr 0 (30576 + 128 * (i.val + 1)),
             .ptr 0 28496, .ptr 0 14560, .ptr 0 34864]
           else [.ptr 0 34864]),
          34800, .full, true, true,
          (List.finRange 32).map fun k => some (fP k.val)) := by
      intro fP
      simp only [decBlk_eq_tree, stepMlKemOpsFast_ofArgs_eq_FE, opt_bind_map,
        noiseEnvGet_toList, noiseEnvGet_toList_apply]
      fin_cases i <;> rfl
    let fChunk3 := fCopyOf fPolyReal
    let sb3 : SymBuf := { base := ab 0, len := 34800, chunk16 := some fChunk3 }
    let bases3 : Nat → BitVec 64 := symBases [sb3]
    have hAlloca3 : ∀ slot sv, (fun s => if s == 0 then some (SymVal.ptr 0 0) else none) slot = some sv →
        sv.eval bases3 = .int .w64 (ab slot) := by
      intro slot sv h; cases slot <;> simp at h; subst h; rfl
    have hSymEmpty3 : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
        sv.eval bases3 = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
    refine arm64WpPromotedBlock_of_stack_bufReaches (P := fun stack4 =>
        stack4.length = 34800 ∧
        (stack4.drop (28496 + 512 * i.val)).take 512 = Encaps2Defs.poly16ToBytes (kyberEncE1 coins i) ∧
        (∀ idx < 34800,
          ¬ (1792 ≤ idx ∧ idx < 2208) →
          ¬ (14560 ≤ idx ∧ idx < 15072) →
          ¬ (28496 + 512 * i.val ≤ idx ∧ idx < 28496 + 512 * i.val + 512) →
          stack4[idx]? = stack[idx]?))
      ?_ (fun stack4 ⟨hL, hE1, hPr⟩ => hCont stack4 hL hE1 hPr)
    rcases Option.bind_eq_some_iff.mp (hB279 fPolyReal) with ⟨blk279, hBlk279, hT1⟩
    rcases Option.bind_eq_some_iff.mp hT1 with ⟨⟨eEnd, bufsEnd⟩, hStep279, hT2⟩
    cases bufsEnd with
    | nil => cases hT2
    | cons sbEnd restEnd =>
      cases restEnd with
      | cons _ _ => cases hT2
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hT2
        rcases hT2 with ⟨hTerm279, hCond, hNextArgs, hEndLen, hEndDq, hChSome, hWrOk, hOuts⟩
        have hBasesEnd := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep279 (symBases_agree [sb3])
        have hM3 : SymBufsMatch [sb3] [.init (ab 0) .full stack3] :=
          symBufsMatch_cons
            (by dsimp only [sb3]; rw [← hLen3]; exact init_chunk16_noConst (by omega)
                  (by rw [hLen3]; exact hOrig3))
            symBufsMatch_nil
        have hArgs3 :
            [Val.int .w64 (BitVec.ofNat 64 i.val),
             .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
             .int .w64 (BitVec.ofNat 64 (i.val + 1)),
             .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 34864#64)] =
            ([.val (.int .w64 (BitVec.ofNat 64 i.val)),
              .ptr 0 (30576 + 128 * i.val),
              .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))),
              .ptr 0 28496, .ptr 0 14560, .ptr 0 34864].map (SymVal.eval bases3)) := by
          fin_cases i <;> rfl
        rw [hArgs3]
        refine bufReaches_condBr_of_stepMlKemOpsFast hBlk279 hTerm279 (symBases_agree [sb3])
          hSymEmpty3 hAlloca3 hStep279 (by rw [hCond]; rfl) hM3 ?_
        intro mEnd hMEnd
        rcases symBufsMatch_cons_elim hMEnd with ⟨cEnd, mRest, rfl, hMEnd0, hMRest⟩
        rw [symBufsMatch_nil_elim hMRest]
        rcases hMEnd0 with ⟨stack4, rfl, hLen4', hBnd4, hConst4, hC16_4, hC8_4, hCh4⟩
        have hEndBase : sbEnd.base = ab 0 := hBasesEnd 0 sbEnd rfl
        have hLen4 : stack4.length = 34800 := by rw [hLen4', hEndLen]
        have hChOr0 : ∀ sb, ([sb3] : List SymBuf)[0]? = some sb → sb.chunk16 = some fChunk3 ∨ sb.chunk16 = none := by
          intro sb h; cases h; exact Or.inl rfl
        have hEndCh : sbEnd.chunk16 = some fChunk3 :=
          chunk16_eq_some_of_or_none ((stepMlKemOpsFast_preserves_chunk16_or_none blk279.ops hStep279 hChOr0) sbEnd rfl) hChSome
        have hMRec : sbEnd.Matches (.init sbEnd.base sbEnd.dq stack4) :=
          ⟨stack4, rfl, hLen4', hBnd4, hConst4, hC16_4, hC8_4, hCh4⟩
        have hE1I : (stack4.drop (28496 + 512 * i.val)).take 512 = Encaps2Defs.poly16ToBytes (kyberEncE1 coins i) := by
          refine poly16_slice_eq_of_stack_chunks32 hLen4 (by omega) ?_
          intro k
          have hAt := congrArg (fun l => l[k.val]?) hOuts
          have hFr : (List.finRange 32)[k.val]? = some k := by rw [List.getElem?_eq_getElem (by simp)]; simp
          simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hAt
          have hSl := slice16_eq_of_get_cache16 hMRec hAt
          simpa [fPolyReal, k.isLt] using hSl
        have hPres4 : ∀ idx < 34800,
            ¬ (28496 + 512 * i.val ≤ idx ∧ idx < 28496 + 512 * i.val + 512) →
            stack4[idx]? = stack3[idx]? := by
          intro idx hLt hOut
          refine stack_getElem?_eq_of_chunk16 hMRec hEndCh
            (by rw [hEndLen]; exact hOrig3) (by rw [hEndLen]) (by rw [hEndLen]; exact hLt) ?_
          refine lookupNat_none_of_all sbEnd.cache16 (16 * (idx / 16)) ?_
          rw [List.all_eq_true]
          intro p hp
          have hP := List.all_eq_true.mp hWrOk p hp
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
          simp only [Bool.not_eq_true']
          exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
        have hPresAll : ∀ idx < 34800,
            ¬ (1792 ≤ idx ∧ idx < 2208) → ¬ (14560 ≤ idx ∧ idx < 15072) →
            ¬ (28496 + 512 * i.val ≤ idx ∧ idx < 28496 + 512 * i.val + 512) →
            stack4[idx]? = stack[idx]? := by
          intro idx hLt h1 h2 h3
          rw [hPres4 idx hLt h3, hPres3 idx hLt h1 (by omega), hPres2 idx hLt h1 (by omega), hPres1 idx hLt h2]
        by_cases hi3 : i.val < 3
        · simp only [hi3, decide_true, ↓reduceIte] at hNextArgs ⊢
          have hNext' : ([115, 123, 143, 142, 141].map (symEnvGet eEnd)) =
              [.val (.int .w64 (BitVec.ofNat 64 (i.val + 1))),
               .ptr 0 (30576 + 128 * (i.val + 1)),
               .ptr 0 28496, .ptr 0 14560, .ptr 0 34864] := by
            simpa [hTerm279] using hNextArgs
          rw [hNext']
          have hMap : ([.val (.int .w64 (BitVec.ofNat 64 (i.val + 1))),
              .ptr 0 (30576 + 128 * (i.val + 1)),
              .ptr 0 28496, .ptr 0 14560, .ptr 0 34864].map (SymVal.eval bases3)) =
              [.int .w64 (BitVec.ofNat 64 (i.val + 1)),
               .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * (i.val + 1))),
               .int .w64 (ab 0 + 28496#64), .int .w64 (ab 0 + 14560#64), .int .w64 (ab 0 + 34864#64)] := by
            fin_cases i <;> rfl
          exact BufReaches.done _ _ _ _ ⟨stack4, by rw [hMap], by rw [hEndBase, hEndDq], hLen4, hE1I, hPresAll⟩
        · simp only [hi3, decide_false, Bool.false_eq_true, ↓reduceIte] at hNextArgs ⊢
          have hNext' : ([141].map (symEnvGet eEnd)) = [.ptr 0 34864] := by
            simpa [hTerm279] using hNextArgs
          rw [hNext']
          exact BufReaches.done _ _ _ _ ⟨stack4, rfl, by rw [hEndBase, hEndDq], hLen4, hE1I, hPresAll⟩

/-- Full Island B1 (`b271..b279` → `b280`): computes all 4 `e1[0..3]` polynomials into
    `[28496..30544)` while preserving every byte outside
    `[1792..2208) ∪ [14560..15072) ∪ [28496..30544) ∪ [30736..31088)`. -/
private theorem b271_to_b280_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    (hLen : stack.length = 34800)
    (hCsts : stackHasDecCbd2Csts stack)
    (hSh4 : (stack.drop 30576).take 128 = shake256List 128 (coins ++ [4#8]))
    (hSh5_0 : (stack.drop 30704).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 0).take 16)
    (hSh5_1 : (stack.drop 30720).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 16).take 16)
    (hSh5_4 : (stack.drop 30768).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 64).take 16)
    (hSh5_5 : (stack.drop 30784).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 80).take 16)
    (hSh5_6 : (stack.drop 30800).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 96).take 16)
    (hSh5_7 : (stack.drop 30816).take 16 = ((shake256List 128 (coins ++ [5#8])).drop 112).take 16)
    (hSh6 : (stack.drop 34016).take 128 = shake256List 128 (coins ++ [6#8]))
    (hSh7 : (stack.drop 14560).take 128 = shake256List 128 (coins ++ [7#8]))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∀ i : Fin 4, (stack'.drop (28496 + 512 * i.val)).take 512 =
        Encaps2Defs.poly16ToBytes (kyberEncE1 coins i)) →
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ (14560 ≤ idx ∧ idx < 15072) →
        ¬ (28496 ≤ idx ∧ idx < 30544) →
        ¬ (30736 ≤ idx ∧ idx < 31088) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 280 [.int .w64 (ab 0 + 34864#64)] regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 271
        ([.val (.int .w64 0#64), .ptr 0 30576, .ptr 0 28496, .ptr 0 14560, .ptr 0 34864,
          .val (.v128 (word128OfBytesLE (shake256List 128 (coins ++ [5#8])) 48)),
          .val (.v128 (word128OfBytesLE (shake256List 128 (coins ++ [7#8])) 64)),
          .val (.v128 (word128OfBytesLE (shake256List 128 (coins ++ [5#8])) 32))].map
            (SymVal.eval (kyberDecNoiseBases envCtx ab))) regs := by
  refine b271_wp hLen hSh4 hSh5_0 hSh5_1 hSh5_4 hSh5_5 hSh5_6 hSh5_7 hSh6 hSh7 ?_
  intro s0 hL0 hShAll hP0
  have hC0 : stackHasDecCbd2Csts s0 := stackHasDecCbd2Csts_of_pres hCsts fun j ha hb => hP0 j (by omega) (by omega) (by omega)
  refine b272_iter_wp (i := 0) hL0 hC0 (hShAll 0) ?_
  intro s1 hL1 hE0 hP1
  simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte] at hE0 hP1 ⊢
  have hC1 : stackHasDecCbd2Csts s1 := stackHasDecCbd2Csts_of_pres hC0 fun j ha hb => hP1 j (by omega) (by omega) (by omega) (by omega)
  have hSh1 : (s1.drop (30576 + 128 * (1 : Fin 4).val)).take 128 = shake256List 128 (coins ++ [BitVec.ofNat 8 (4 + (1 : Fin 4).val)]) := by
    rw [← hShAll 1]; exact list_slice_eq_of_getElem? fun j ha hb => hP1 j (by omega) (by omega) (by omega) (by omega)
  refine b272_iter_wp (i := 1) hL1 hC1 hSh1 ?_
  intro s2 hL2 hE1 hP2
  simp only [Fin.val_one, show (1 : Nat) < 3 by omega, ↓reduceIte] at hE1 hP2 ⊢
  have hC2 : stackHasDecCbd2Csts s2 := stackHasDecCbd2Csts_of_pres hC1 fun j ha hb => hP2 j (by omega) (by omega) (by omega) (by omega)
  have hSh2 : (s2.drop (30576 + 128 * (2 : Fin 4).val)).take 128 = shake256List 128 (coins ++ [BitVec.ofNat 8 (4 + (2 : Fin 4).val)]) := by
    rw [← hShAll 2]; exact list_slice_eq_of_getElem? fun j ha hb =>
      (hP2 j (by omega) (by omega) (by omega) (by omega)).trans (hP1 j (by omega) (by omega) (by omega) (by omega))
  refine b272_iter_wp (i := 2) hL2 hC2 hSh2 ?_
  intro s3 hL3 hE2 hP3
  simp only [show (2 : Fin 4).val = 2 from rfl, show (2 : Nat) < 3 by omega, ↓reduceIte] at hE2 hP3 ⊢
  have hC3 : stackHasDecCbd2Csts s3 := stackHasDecCbd2Csts_of_pres hC2 fun j ha hb => hP3 j (by omega) (by omega) (by omega) (by omega)
  have hSh3 : (s3.drop (30576 + 128 * (3 : Fin 4).val)).take 128 = shake256List 128 (coins ++ [BitVec.ofNat 8 (4 + (3 : Fin 4).val)]) := by
    rw [← hShAll 3]; exact list_slice_eq_of_getElem? fun j ha hb =>
      (hP3 j (by omega) (by omega) (by omega) (by omega)).trans
        ((hP2 j (by omega) (by omega) (by omega) (by omega)).trans (hP1 j (by omega) (by omega) (by omega) (by omega)))
  refine b272_iter_wp (i := 3) hL3 hC3 hSh3 ?_
  intro s4 hL4 hE3 hP4
  simp only [show (3 : Fin 4).val = 3 from rfl, show ¬ ((3 : Nat) < 3) by omega, ↓reduceIte] at hE3 hP4 ⊢
  refine hCont s4 hL4 ?_ ?_
  · intro i; fin_cases i
    · have hEq : (s4.drop 28496).take 512 = (s1.drop 28496).take 512 :=
        list_slice_eq_of_getElem? fun j ha hb =>
          (hP4 j (by omega) (by omega) (by omega) (by omega)).trans
            ((hP3 j (by omega) (by omega) (by omega) (by omega)).trans (hP2 j (by omega) (by omega) (by omega) (by omega)))
      simpa using hEq.trans (by simpa using hE0)
    · have hEq : (s4.drop 29008).take 512 = (s2.drop 29008).take 512 :=
        list_slice_eq_of_getElem? fun j ha hb =>
          (hP4 j (by omega) (by omega) (by omega) (by omega)).trans (hP3 j (by omega) (by omega) (by omega) (by omega))
      simpa using hEq.trans (by simpa using hE1)
    · have hEq : (s4.drop 29520).take 512 = (s3.drop 29520).take 512 :=
        list_slice_eq_of_getElem? fun j ha hb =>
          hP4 j (by omega) (by omega) (by omega) (by omega)
      simpa using hEq.trans (by simpa using hE2)
    · exact hE3
  · intro idx hLt h1 h2 h3 h4
    rw [hP4 idx hLt h1 h2 (by omega), hP3 idx hLt h1 h2 (by omega),
        hP2 idx hLt h1 h2 (by omega), hP1 idx hLt h1 h2 (by omega),
        hP0 idx hLt (by omega) (by omega)]

/-! ## Section 6: Island A (`b240..b268` → `b269`: `.rodata` spill, `CBD2(r)` + `FwdNTT(r)` for 4 polys) -/

/-- Exact 27 entry `Val` arguments entering `b243` at outer iteration `i : Fin 4`. -/
private def kyberDecB243Args (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64) (i : Fin 4) : List Val :=
  [ .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)),
    .int .w64 411#64, .int .w64 (ab 0 + 14560#64), .int .w64 18426#64, .int .w64 1017#64,
    .int .w64 (envCtx.symAddr 6), .int .w64 55004#64, .int .w64 (ab 0 + 34864#64),
    .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
    .int .w64 8800#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
    .int .w64 49373#64, .int .w64 62209#64, .int .w64 20159#64, .int .w64 (BitVec.ofNat 64 i.val),
    .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
    .int .w64 64855#64, .int .w64 63994#64 ]

/-- Exact 28 entry `Val` arguments entering `b250` (after `CBD2(r[i])`) at outer iteration `i : Fin 4`. -/
private def kyberDecB250Args (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64) (i : Fin 4) : List Val :=
  [ .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)),
    .int .w64 411#64, .int .w64 (ab 0 + 14560#64), .int .w64 18426#64, .int .w64 1017#64,
    .int .w64 (envCtx.symAddr 6), .int .w64 55004#64, .int .w64 (ab 0 + 34864#64),
    .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
    .int .w64 8800#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
    .int .w64 49373#64, .int .w64 62209#64, .int .w64 20159#64,
    .int .w64 (BitVec.ofNat 64 i.val), .int .w64 (BitVec.ofNat 64 (i.val + 1)),
    .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
    .int .w64 64855#64, .int .w64 63994#64 ]

/-- The 23 persistent `.rodata` `BufCell`s in canonical `kyberDecNoiseBases` order (`buf 1..23`:
    `sym 6`, `sym 23..44`). -/
private def kyberDecRoBufCells (envCtx : Arm64EnvCtx) : BufMem :=
  [ .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes,
    .init (envCtx.symAddr 23) .discarded cst16_off2210Atom.bytes,
    .init (envCtx.symAddr 24) .discarded cst16_off2250Atom.bytes,
    .init (envCtx.symAddr 25) .discarded cst16_off2260Atom.bytes,
    .init (envCtx.symAddr 26) .discarded cst16_off2270Atom.bytes,
    .init (envCtx.symAddr 27) .discarded cst16_off2280Atom.bytes,
    .init (envCtx.symAddr 28) .discarded cst16_off2290Atom.bytes,
    .init (envCtx.symAddr 29) .discarded cst16_off22a0Atom.bytes,
    .init (envCtx.symAddr 30) .discarded cst16_off22b0Atom.bytes,
    .init (envCtx.symAddr 31) .discarded cst16_off22c0Atom.bytes,
    .init (envCtx.symAddr 32) .discarded cst16_off22d0Atom.bytes,
    .init (envCtx.symAddr 33) .discarded cst16_off22e0Atom.bytes,
    .init (envCtx.symAddr 34) .discarded cst16_off22f0Atom.bytes,
    .init (envCtx.symAddr 35) .discarded cst16_off2300Atom.bytes,
    .init (envCtx.symAddr 36) .discarded cst16_off2310Atom.bytes,
    .init (envCtx.symAddr 37) .discarded cst16_off21d0Atom.bytes,
    .init (envCtx.symAddr 38) .discarded cst16_off21e0Atom.bytes,
    .init (envCtx.symAddr 39) .discarded cst16_off21f0Atom.bytes,
    .init (envCtx.symAddr 40) .discarded cst16_off2200Atom.bytes,
    .init (envCtx.symAddr 41) .discarded cst16_off2220Atom.bytes,
    .init (envCtx.symAddr 42) .discarded cst16_off2230Atom.bytes,
    .init (envCtx.symAddr 43) .discarded cst16_off2240Atom.bytes,
    .init (envCtx.symAddr 44) .discarded cst16_off2320Atom.bytes ]

private theorem interpBufMem_stackRo_eq (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (stack : List (BitVec 8)) (F : SepProp) :
    (ptsTo (ab 0) .full stack ∗ kyberDecReencNoiseRoSep envCtx ∗ F) =
      (interpBufMem arm64V4Arch.logic (.init (ab 0) .full stack :: kyberDecRoBufCells envCtx) ∗ F) := by
  simp [kyberDecReencNoiseRoSep, kyberDecRoBufCells, interpBufMem, interpBufCell]
  sep_perm

private theorem arm64WpPromotedBlock_of_stackRo_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {b nb : BlockId} {args nextArgs : List Val} {regs : RegEnv}
    {stack : List (BitVec 8)} {P : List (BitVec 8) → Prop}
    (hReach : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ stack' : List (BitVec 8),
        out = .jump nb nextArgs regs ∧
        m' = .init (ab 0) .full stack' :: kyberDecRoBufCells envCtx ∧ P stack')
      b args regs (.init (ab 0) .full stack :: kyberDecRoBufCells envCtx) arm64BufRawSem)
    (hCont : ∀ stack' : List (BitVec 8), P stack' →
      (ptsTo (ab 0) .full stack' ∗ kyberDecReencNoiseRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost nb nextArgs regs) :
    (ptsTo (ab 0) .full stack ∗ kyberDecReencNoiseRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost b args regs := by
  rw [interpBufMem_stackRo_eq]
  refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencNoise_keptPlan_valid
    (bufReaches_keptAllocaPlan hReach) ?_ ?_
  · intro nb' nvs' nrs' m' ⟨stack', hOut, hM', hP⟩
    cases hOut; subst hM'
    rw [← interpBufMem_stackRo_eq]
    exact hCont stack' hP
  · intro _ _ _ ⟨_, hOut, _⟩; cases hOut

private theorem roCst_bytes_eq_21d0 : cst16_off21d0Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes := rfl
private theorem roCst_bytes_eq_21e0 : cst16_off21e0Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes := rfl
private theorem roCst_bytes_eq_21f0 : cst16_off21f0Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes := rfl
private theorem roCst_bytes_eq_2200 : cst16_off2200Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes := rfl
private theorem roCst_bytes_eq_2210 : cst16_off2210Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4a0Atom.bytes := rfl
private theorem roCst_bytes_eq_2220 : cst16_off2220Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4b0Atom.bytes := rfl
private theorem roCst_bytes_eq_2230 : cst16_off2230Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4c0Atom.bytes := rfl
private theorem roCst_bytes_eq_2240 : cst16_off2240Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4d0Atom.bytes := rfl
private theorem roCst_bytes_eq_2250 : cst16_off2250Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4e0Atom.bytes := rfl
private theorem roCst_bytes_eq_2260 : cst16_off2260Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4f0Atom.bytes := rfl
private theorem roCst_bytes_eq_2270 : cst16_off2270Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off500Atom.bytes := rfl
private theorem roCst_bytes_eq_2280 : cst16_off2280Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off510Atom.bytes := rfl
private theorem roCst_bytes_eq_2290 : cst16_off2290Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off520Atom.bytes := rfl
private theorem roCst_bytes_eq_22a0 : cst16_off22a0Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off530Atom.bytes := rfl
private theorem roCst_bytes_eq_22b0 : cst16_off22b0Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off540Atom.bytes := rfl
private theorem roCst_bytes_eq_22c0 : cst16_off22c0Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off550Atom.bytes := rfl
private theorem roCst_bytes_eq_22d0 : cst16_off22d0Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off560Atom.bytes := rfl
private theorem roCst_bytes_eq_22e0 : cst16_off22e0Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off570Atom.bytes := rfl
private theorem roCst_bytes_eq_22f0 : cst16_off22f0Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off580Atom.bytes := rfl
private theorem roCst_bytes_eq_2300 : cst16_off2300Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off590Atom.bytes := rfl
private theorem roCst_bytes_eq_2310 : cst16_off2310Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5a0Atom.bytes := rfl
private theorem roCst_bytes_eq_2320 : cst16_off2320Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5b0Atom.bytes := rfl
private theorem roCst_bytes_eq_2120 : cst16_off2120Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3d0Atom.bytes := rfl
private theorem roCst_bytes_eq_2130 : cst16_off2130Atom.bytes = LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off3e0Atom.bytes := rfl

private theorem init_ro16_chunk16 {base : BitVec 64} {bs : List (BitVec 8)} {v : BitVec 128}
    (hLen : bs.length = 16) (hEq : bs = Val.encodeLE .w128 (.v128 v)) :
    SymBuf.Matches
      { base := base, len := 16, dq := .discarded, constBytes := some bs, chunk16 := some (fun _ => v) }
      (.init base .discarded bs) := by
  refine ⟨bs, rfl, hLen, by dsimp; omega, fun _ h => (by cases h; rfl),
    fun _ _ h => (by cases h), fun _ _ h => (by cases h), ?_⟩
  intro f k hCh _ hLt
  dsimp only at hCh hLt
  cases hCh
  have hk0 : k = 0 := by omega
  subst hk0
  rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le (by omega)]
  exact hEq

/-- Part 6a (`b240..b242` → `b243`): spills all 22 `.rodata` shuffle constants to `[2208..2560)`
    and finishes gathering `sh0..sh3` into `[30576..31088)`. -/
private theorem b240_to_b243_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    (hLen : stack.length = 34800)
    (hSh0 : (stack.drop 33664).take 128 = shake256List 128 (coins ++ [0#8]))
    (hSh1 : (stack.drop 34016).take 128 = shake256List 128 (coins ++ [1#8]))
    (hSh2 : (stack.drop 33136).take 128 = shake256List 128 (coins ++ [2#8]))
    (hSh3 : (stack.drop 14560).take 128 = shake256List 128 (coins ++ [3#8]))
    (hSh0_1 : (stack.drop 30592).take 16 = ((shake256List 128 (coins ++ [0#8])).drop 16).take 16)
    (hSh0_4 : (stack.drop 30640).take 16 = ((shake256List 128 (coins ++ [0#8])).drop 64).take 16)
    (hSh0_6 : (stack.drop 30672).take 16 = ((shake256List 128 (coins ++ [0#8])).drop 96).take 16)
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 34800 →
      stackHasDecCbd2Csts stack1 →
      (∀ i : Fin 4, (stack1.drop (30576 + 128 * i.val)).take 128 =
        shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])) →
      (∀ idx < 34800,
        ¬ (2208 ≤ idx ∧ idx < 2560) →
        ¬ (30576 ≤ idx ∧ idx < 31088) →
        stack1[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ kyberDecReencNoiseRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 243 (kyberDecB243Args envCtx ab 0) regs) :
    (ptsTo (ab 0) .full stack ∗ kyberDecReencNoiseRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 240
        ([.ptrPage 4 0, .ptrPage 5 0, .ptr 0 14560, .ptrPage 11 0, .ptr 0 26448,
          .ptr 0 34864, .val (.v128 (word128OfBytesLE (shake256List 128 (coins ++ [0#8])) 80)),
          .ptrPage 12 0,
          .val (.v128 (word128OfBytesLE (shake256List 128 (coins ++ [0#8])) 112)),
          .ptrPage 2 0, .ptrPage 3 0, .ptrPage 6 0, .ptrPage 7 0, .ptrPage 8 0,
          .ptrPage 9 0, .ptrPage 10 0].map
            (SymVal.eval (kyberDecNoiseBases envCtx ab))) regs := by
  let sh0 := shake256List 128 (coins ++ [0#8])
  let sh1 := shake256List 128 (coins ++ [1#8])
  let sh2 := shake256List 128 (coins ++ [2#8])
  let sh3 := shake256List 128 (coins ++ [3#8])
  have hSh0L : sh0.length = 128 := shake256List_length 128 _
  have hSh1L : sh1.length = 128 := shake256List_length 128 _
  have hSh2L : sh2.length = 128 := shake256List_length 128 _
  have hSh3L : sh3.length = 128 := shake256List_length 128 _
  let fChunkOf (f0 f1 f2 f3 : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
    if 2104 ≤ k ∧ k < 2112 then f0 (k - 2104)
    else if 2126 ≤ k ∧ k < 2134 then f1 (k - 2126)
    else if 2071 ≤ k ∧ k < 2079 then f2 (k - 2071)
    else if 910 ≤ k ∧ k < 918 then f3 (k - 910)
    else word128OfBytesLE stack (16 * k)
  let f0Real : Nat → BitVec 128 := fun j => word128OfBytesLE sh0 (16 * j)
  let f1Real : Nat → BitVec 128 := fun j => word128OfBytesLE sh1 (16 * j)
  let f2Real : Nat → BitVec 128 := fun j => word128OfBytesLE sh2 (16 * j)
  let f3Real : Nat → BitVec 128 := fun j => word128OfBytesLE sh3 (16 * j)
  have hOrig : ∀ k, 16 * k + 16 ≤ 34800 →
      (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunkOf f0Real f1Real f2Real f3Real k)) := by
    intro k hk
    dsimp only [fChunkOf, f0Real, f1Real, f2Real, f3Real]
    split
    · rename_i h0
      have hEq := (chunk16_of_slice128 hLen (by omega) hSh0L hSh0 (j := k - 2104) (by omega)).2
      have hOff : 33664 + 16 * (k - 2104) = 16 * k := by omega
      rwa [hOff] at hEq
    · split
      · rename_i h1
        have hEq := (chunk16_of_slice128 hLen (by omega) hSh1L hSh1 (j := k - 2126) (by omega)).2
        have hOff : 34016 + 16 * (k - 2126) = 16 * k := by omega
        rwa [hOff] at hEq
      · split
        · rename_i h2
          have hEq := (chunk16_of_slice128 hLen (by omega) hSh2L hSh2 (j := k - 2071) (by omega)).2
          have hOff : 33136 + 16 * (k - 2071) = 16 * k := by omega
          rwa [hOff] at hEq
        · split
          · rename_i h3
            have hEq := (chunk16_of_slice128 hLen (by omega) hSh3L hSh3 (j := k - 910) (by omega)).2
            have hOff : 14560 + 16 * (k - 910) = 16 * k := by omega
            rwa [hOff] at hEq
          · exact (val_encodeLE_w128_chunk (by omega)).symm
  let roSymBufs (roFn : Nat → BitVec 128) : List SymBuf :=
    [ { base := envCtx.symAddr 6, len := 256, dq := .discarded,
        constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes },
      { base := envCtx.symAddr 23, len := 16, dq := .discarded, constBytes := some cst16_off2210Atom.bytes, chunk16 := some (fun _ => roFn 23) },
      { base := envCtx.symAddr 24, len := 16, dq := .discarded, constBytes := some cst16_off2250Atom.bytes, chunk16 := some (fun _ => roFn 24) },
      { base := envCtx.symAddr 25, len := 16, dq := .discarded, constBytes := some cst16_off2260Atom.bytes, chunk16 := some (fun _ => roFn 25) },
      { base := envCtx.symAddr 26, len := 16, dq := .discarded, constBytes := some cst16_off2270Atom.bytes, chunk16 := some (fun _ => roFn 26) },
      { base := envCtx.symAddr 27, len := 16, dq := .discarded, constBytes := some cst16_off2280Atom.bytes, chunk16 := some (fun _ => roFn 27) },
      { base := envCtx.symAddr 28, len := 16, dq := .discarded, constBytes := some cst16_off2290Atom.bytes, chunk16 := some (fun _ => roFn 28) },
      { base := envCtx.symAddr 29, len := 16, dq := .discarded, constBytes := some cst16_off22a0Atom.bytes, chunk16 := some (fun _ => roFn 29) },
      { base := envCtx.symAddr 30, len := 16, dq := .discarded, constBytes := some cst16_off22b0Atom.bytes, chunk16 := some (fun _ => roFn 30) },
      { base := envCtx.symAddr 31, len := 16, dq := .discarded, constBytes := some cst16_off22c0Atom.bytes, chunk16 := some (fun _ => roFn 31) },
      { base := envCtx.symAddr 32, len := 16, dq := .discarded, constBytes := some cst16_off22d0Atom.bytes, chunk16 := some (fun _ => roFn 32) },
      { base := envCtx.symAddr 33, len := 16, dq := .discarded, constBytes := some cst16_off22e0Atom.bytes, chunk16 := some (fun _ => roFn 33) },
      { base := envCtx.symAddr 34, len := 16, dq := .discarded, constBytes := some cst16_off22f0Atom.bytes, chunk16 := some (fun _ => roFn 34) },
      { base := envCtx.symAddr 35, len := 16, dq := .discarded, constBytes := some cst16_off2300Atom.bytes, chunk16 := some (fun _ => roFn 35) },
      { base := envCtx.symAddr 36, len := 16, dq := .discarded, constBytes := some cst16_off2310Atom.bytes, chunk16 := some (fun _ => roFn 36) },
      { base := envCtx.symAddr 37, len := 16, dq := .discarded, constBytes := some cst16_off21d0Atom.bytes, chunk16 := some (fun _ => roFn 37) },
      { base := envCtx.symAddr 38, len := 16, dq := .discarded, constBytes := some cst16_off21e0Atom.bytes, chunk16 := some (fun _ => roFn 38) },
      { base := envCtx.symAddr 39, len := 16, dq := .discarded, constBytes := some cst16_off21f0Atom.bytes, chunk16 := some (fun _ => roFn 39) },
      { base := envCtx.symAddr 40, len := 16, dq := .discarded, constBytes := some cst16_off2200Atom.bytes, chunk16 := some (fun _ => roFn 40) },
      { base := envCtx.symAddr 41, len := 16, dq := .discarded, constBytes := some cst16_off2220Atom.bytes, chunk16 := some (fun _ => roFn 41) },
      { base := envCtx.symAddr 42, len := 16, dq := .discarded, constBytes := some cst16_off2230Atom.bytes, chunk16 := some (fun _ => roFn 42) },
      { base := envCtx.symAddr 43, len := 16, dq := .discarded, constBytes := some cst16_off2240Atom.bytes, chunk16 := some (fun _ => roFn 43) },
      { base := envCtx.symAddr 44, len := 16, dq := .discarded, constBytes := some cst16_off2320Atom.bytes, chunk16 := some (fun _ => roFn 44) } ]
  let roFnReal : Nat → BitVec 128 := fun s =>
    match s with
    | 23 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4a0Atom.bytes 0
    | 24 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4e0Atom.bytes 0
    | 25 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4f0Atom.bytes 0
    | 26 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off500Atom.bytes 0
    | 27 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off510Atom.bytes 0
    | 28 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off520Atom.bytes 0
    | 29 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off530Atom.bytes 0
    | 30 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off540Atom.bytes 0
    | 31 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off550Atom.bytes 0
    | 32 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off560Atom.bytes 0
    | 33 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off570Atom.bytes 0
    | 34 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off580Atom.bytes 0
    | 35 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off590Atom.bytes 0
    | 36 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5a0Atom.bytes 0
    | 37 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0
    | 38 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0
    | 39 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0
    | 40 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0
    | 41 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4b0Atom.bytes 0
    | 42 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4c0Atom.bytes 0
    | 43 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off4d0Atom.bytes 0
    | 44 => word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off5b0Atom.bytes 0
    | _ => 0#128
  let expectedRoSyms : List Nat :=
    [44, 36, 35, 34, 33, 32, 31, 30, 29, 28, 27, 26, 25, 43, 23, 40, 39, 38, 37, 24, 42, 41]
  have hSim : ∀ (f0 f1 f2 f3 roFn : Nat → BitVec 128) (v0_5 v0_7 : BitVec 128),
      let sb0 : SymBuf := { base := ab 0, len := 34800, chunk16 := some (fChunkOf f0 f1 f2 f3) }
      (runBrChain mlkemV5KyberDec_l1 kyberDecNoiseSymMap kyberDecAllocaMap
        3 240
        [.ptrPage 4 0, .ptrPage 5 0, .ptr 0 14560, .ptrPage 11 0, .ptr 0 26448,
         .ptr 0 34864, .val (.v128 v0_5), .ptrPage 12 0, .val (.v128 v0_7),
         .ptrPage 2 0, .ptrPage 3 0, .ptrPage 6 0, .ptrPage 7 0, .ptrPage 8 0,
         .ptrPage 9 0, .ptrPage 10 0]
        (sb0 :: roSymBufs roFn)).bind (fun (b1, a1, bs1) =>
      match bs1 with
      | sb1 :: roOut =>
          let wrOk := sb1.cache16.all fun p =>
            (2208 ≤ p.1 && p.1 < 2560) ||
            (p.1 == 30576) || (p.1 == 30608) || (p.1 == 30624) || (p.1 == 30656) || (p.1 == 30688) ||
            (30704 ≤ p.1 && p.1 < 31088)
          let roOuts := (List.finRange 22).map fun j => lookupNat sb1.cache16 (2208 + 16 * j.val)
          let sh0Outs := [lookupNat sb1.cache16 30576, lookupNat sb1.cache16 30608,
                          lookupNat sb1.cache16 30624, lookupNat sb1.cache16 30656,
                          lookupNat sb1.cache16 30688]
          let sh1Outs := (List.finRange 8).map fun j => lookupNat sb1.cache16 (30704 + 16 * j.val)
          let sh2Outs := (List.finRange 8).map fun j => lookupNat sb1.cache16 (30832 + 16 * j.val)
          let sh3Outs := (List.finRange 8).map fun j => lookupNat sb1.cache16 (30960 + 16 * j.val)
          let roUnchanged := (roOut.map fun s => (s.base, s.dq, s.constBytes))
          some (b1, a1, sb1.len, sb1.dq, sb1.chunk16.isSome, wrOk,
            roOuts, sh0Outs, sh1Outs, sh2Outs, sh3Outs, roUnchanged)
      | _ => none) =
      some (243,
        [.ptr 0 30576, .ptr 0 26464, .val (.int .w64 411#64), .ptr 0 14560,
         .val (.int .w64 18426#64), .val (.int .w64 1017#64), .ptr 1 0,
         .val (.int .w64 55004#64), .ptr 0 34864, .val (.int .w64 37463#64),
         .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
         .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64),
         .val (.int .w64 63965#64), .val (.int .w64 49373#64), .val (.int .w64 62209#64),
         .val (.int .w64 20159#64), .val (.int .w64 0#64), .val (.int .w64 64434#64),
         .val (.int .w64 63934#64), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
         .val (.int .w64 64855#64), .val (.int .w64 63994#64)],
        34800, .full, true, true,
        expectedRoSyms.map fun s => some (roFn s),
        [some (f0 0), some (f0 2), some (f0 3), some v0_5, some v0_7],
        (List.finRange 8).map fun j => some (f1 j.val),
        (List.finRange 8).map fun j => some (f2 j.val),
        (List.finRange 8).map fun j => some (f3 j.val),
        (roSymBufs roFn).map fun s => (s.base, s.dq, s.constBytes)) := by
    intro _ _ _ _ _ _ _; simp only [runBrChain_eq_FE]; rfl
  let fChunk := fChunkOf f0Real f1Real f2Real f3Real
  let sb0 : SymBuf := { base := ab 0, len := 34800, chunk16 := some fChunk }
  let sbufs0 := sb0 :: roSymBufs roFnReal
  let bases := kyberDecNoiseBases envCtx ab
  have hBases0 : ∀ i sb, sbufs0[i]? = some sb → sb.base = bases i := by
    intro i sb h
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 =>
        simp [sbufs0, sb0, roSymBufs] at h; subst h; rfl
    | i + 24 => simp [sbufs0, roSymBufs] at h
  have hM0 : SymBufsMatch sbufs0 (.init (ab 0) .full stack :: kyberDecRoBufCells envCtx) := by
    have hRo16 : ∀ (base : BitVec 64) (bs1 bs2 : List (BitVec 8)),
        bs1 = bs2 → bs2.length = 16 →
        SymBuf.Matches
          { base := base, len := 16, dq := .discarded, constBytes := some bs1, chunk16 := some (fun _ => word128OfBytesLE bs2 0) }
          (.init base .discarded bs1) := by
      intro base bs1 bs2 hEq hL
      refine init_ro16_chunk16 (by rw [hEq, hL]) ?_
      rw [hEq, val_encodeLE_w128_chunk (by omega)]; simp [hL]
    refine symBufsMatch_cons
      (by dsimp only [sb0]; rw [← hLen]; exact init_chunk16_noConst (by omega) (by rw [hLen]; exact hOrig))
      (symBufsMatch_cons (SymBuf.Matches.init_constBytes (by decide))
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2210 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2250 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2260 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2270 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2280 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2290 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_22a0 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_22b0 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_22c0 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_22d0 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_22e0 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_22f0 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2300 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2310 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_21d0 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_21e0 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_21f0 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2200 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2220 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2230 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2240 rfl)
      (symBufsMatch_cons (hRo16 _ _ _ roCst_bytes_eq_2320 rfl)
      symBufsMatch_nil)))))))))))))))))))))))
  refine arm64WpPromotedBlock_of_stackRo_bufReaches
    (nb := 243) (nextArgs := kyberDecB243Args envCtx ab 0)
    (P := fun stack1 =>
      stack1.length = 34800 ∧
      stackHasDecCbd2Csts stack1 ∧
      (∀ i : Fin 4, (stack1.drop (30576 + 128 * i.val)).take 128 =
        shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])) ∧
      (∀ idx < 34800, ¬ (2208 ≤ idx ∧ idx < 2560) → ¬ (30576 ≤ idx ∧ idx < 31088) →
        stack1[idx]? = stack[idx]?))
    ?_ (fun stack1 ⟨hL, hC, hS, hP⟩ => hCont stack1 hL hC hS hP)
  have hSimInst := hSim f0Real f1Real f2Real f3Real roFnReal
    (word128OfBytesLE sh0 80) (word128OfBytesLE sh0 112)
  rcases Option.bind_eq_some_iff.mp hSimInst with ⟨⟨b1, a1, bs1⟩, hRun, hEq⟩
  cases bs1 with
  | nil => cases hEq
  | cons sb1 roOut =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl, hL1, hDq1, hChS1, hWr1, hRoOuts, hSh0Outs, hSh1Outs, hSh2Outs, hSh3Outs, hRoUnch⟩
    refine bufReaches_runBrChain 3 hBases0 (kyberDecNoiseSymMap_ok envCtx ab)
      (kyberDecAllocaMap_ok envCtx ab) hRun hM0 ?_
    intro m1 hM1
    rcases symBufsMatch_cons_elim hM1 with ⟨c1, mRo, rfl, hMC1, hMRo⟩
    rcases hMC1 with ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16, hSC8, hSCh⟩
    have hBase1 : sb1.base = ab 0 := (runBrChain_preserves_bases 3 hRun hBases0) 0 sb1 rfl
    have hLen1 : stack1.length = 34800 := by rw [hSL1, hL1]
    have hChOr0 : ∀ sb, sbufs0[0]? = some sb → sb.chunk16 = some fChunk ∨ sb.chunk16 = none := by
      intro sb h; cases h; exact Or.inl rfl
    have hEndCh1 : sb1.chunk16 = some fChunk :=
      chunk16_eq_some_of_or_none ((runBrChain_preserves_chunk16_or_none 3 hRun hChOr0) sb1 rfl) hChS1
    have hMRec1 : sb1.Matches (.init sb1.base sb1.dq stack1) :=
      ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16, hSC8, hSCh⟩
    -- Recover mRo = kyberDecRoBufCells envCtx from constBytes match on all 23 read-only cells
    have hRoEq : mRo = kyberDecRoBufCells envCtx := by
      have hRec : ∀ (sbs : List SymBuf) (cells : BufMem) (ms : BufMem),
          SymBufsMatch sbs ms →
          sbs.map (fun s => (s.base, s.dq, s.constBytes)) =
            cells.map (fun c => match c with | .init b dq bs => (b, dq, some bs) | _ => (0#64, .full, none)) →
          (∀ c ∈ cells, ∃ b dq bs, c = .init b dq bs) →
          ms = cells := by
        intro sbs
        induction sbs with
        | nil =>
            intro cells ms hM hMap _
            rw [symBufsMatch_nil_elim hM]
            cases cells with
            | nil => rfl
            | cons _ _ => simp at hMap
        | cons sb rest ih =>
            intro cells ms hM hMap hInit
            rcases symBufsMatch_cons_elim hM with ⟨cm, ms', rfl, hMc, hM'⟩
            cases cells with
            | nil => simp at hMap
            | cons c cs =>
                rcases hInit c (List.Mem.head _) with ⟨b, dq, bs, rfl⟩
                simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hMap
                rcases hMap with ⟨⟨hB, hDq, hCb⟩, hMapRest⟩
                rcases hMc with ⟨bs', rfl, _, _, hConst, _⟩
                have hBsEq : bs' = bs := hConst bs hCb
                subst hB hDq hBsEq
                congr 1
                exact ih cs ms' hM' hMapRest (fun x hx => hInit x (List.Mem.tail _ hx))
      exact hRec roOut (kyberDecRoBufCells envCtx) mRo hMRo hRoUnch
        (by intro c hc; simp [kyberDecRoBufCells] at hc; rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨_, _, _, rfl⟩)
    have hPresStrict : ∀ idx < 34800,
        ¬ (2208 ≤ idx ∧ idx < 2560) →
        ¬ (30576 ≤ idx ∧ idx < 30592) →
        ¬ (30608 ≤ idx ∧ idx < 30640) →
        ¬ (30656 ≤ idx ∧ idx < 30672) →
        ¬ (30688 ≤ idx ∧ idx < 31088) →
        stack1[idx]? = stack[idx]? := by
      intro idx hLt h1 h2 h3 h4 h5
      refine stack_getElem?_eq_of_chunk16 hMRec1 hEndCh1
        (by rw [hL1]; exact hOrig) (by rw [hL1]) (by rw [hL1]; exact hLt) ?_
      refine lookupNat_none_of_all sb1.cache16 (16 * (idx / 16)) ?_
      rw [List.all_eq_true]
      intro p hp
      have hP := List.all_eq_true.mp hWr1 p hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hP
      simp only [Bool.not_eq_true']
      exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
    have hCsts1 : stackHasDecCbd2Csts stack1 := by
      intro k v hC
      have hBnd := decCbd2CstChunk_bounds hC
      let j : Fin 22 := ⟨k - 138, by omega⟩
      have hk : k = 138 + j.val := by dsimp only [j]; omega
      have hA := congrArg (fun l => l[j.val]?) hRoOuts
      have hFr : (List.finRange 22)[j.val]? = some j := by rw [List.getElem?_eq_getElem (by simp)]; simp
      have hG : expectedRoSyms[j.val]? = some (expectedRoSyms[j.val]'j.isLt) :=
        List.getElem?_eq_getElem j.isLt
      simp only [List.getElem?_map, hFr, hG, Option.map_some, Option.some.injEq] at hA
      have hMatchAll : ∀ j' : Fin 22,
          some (roFnReal (expectedRoSyms[j'.val]'j'.isLt)) = decCbd2CstChunk (138 + j'.val) := by
        intro j'; fin_cases j' <;> rfl
      have hMatch := hMatchAll j
      rw [← hk, hC, Option.some.injEq] at hMatch
      have hOff : 16 * k = 2208 + 16 * j.val := by omega
      rw [hOff]
      exact slice16_eq_of_get_cache16 hMRec1 (by rw [← hMatch]; exact hA)
    have hAllSh : ∀ i : Fin 4, (stack1.drop (30576 + 128 * i.val)).take 128 =
        shake256List 128 (coins ++ [BitVec.ofNat 8 i.val]) := by
      intro i
      fin_cases i <;> dsimp only
      · simp only [List.cons.injEq, and_true] at hSh0Outs
        rcases hSh0Outs with ⟨h0_0, h0_2, h0_3, h0_5, h0_7⟩
        have hP : ∀ off, (off = 30592 ∨ off = 30640 ∨ off = 30672) →
            (stack1.drop off).take 16 = (stack.drop off).take 16 := by
          intro off ho
          exact list_slice_eq_of_getElem? fun j ha hb =>
            hPresStrict j (by omega) (by rcases ho with rfl|rfl|rfl <;> omega)
              (by rcases ho with rfl|rfl|rfl <;> omega) (by rcases ho with rfl|rfl|rfl <;> omega)
              (by rcases ho with rfl|rfl|rfl <;> omega) (by rcases ho with rfl|rfl|rfl <;> omega)
        exact slice128_eq_of_chunks8 hLen1 (by omega) hSh0L
          (by rw [slice16_eq_of_get_cache16 hMRec1 h0_0, val_encodeLE_w128_chunk (by omega)])
          ((hP 30592 (by omega)).trans hSh0_1)
          (by rw [slice16_eq_of_get_cache16 hMRec1 h0_2, val_encodeLE_w128_chunk (by omega)])
          (by rw [slice16_eq_of_get_cache16 hMRec1 h0_3, val_encodeLE_w128_chunk (by omega)])
          ((hP 30640 (by omega)).trans hSh0_4)
          (by rw [slice16_eq_of_get_cache16 hMRec1 h0_5, val_encodeLE_w128_chunk (by omega)])
          ((hP 30672 (by omega)).trans hSh0_6)
          (by rw [slice16_eq_of_get_cache16 hMRec1 h0_7, val_encodeLE_w128_chunk (by omega)])
      · have h1c : ∀ j : Fin 8, (stack1.drop (30704 + 16 * j.val)).take 16 = (sh1.drop (16 * j.val)).take 16 := by
          intro j
          have hA := congrArg (fun l => l[j.val]?) hSh1Outs
          have hFr : (List.finRange 8)[j.val]? = some j := by rw [List.getElem?_eq_getElem (by simp)]; simp
          simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hA
          rw [slice16_eq_of_get_cache16 hMRec1 hA]; exact val_encodeLE_w128_chunk (by omega)
        exact slice128_eq_of_chunks8 hLen1 (by omega) hSh1L
          (h1c 0) (h1c 1) (h1c 2) (h1c 3) (h1c 4) (h1c 5) (h1c 6) (h1c 7)
      · have h2c : ∀ j : Fin 8, (stack1.drop (30832 + 16 * j.val)).take 16 = (sh2.drop (16 * j.val)).take 16 := by
          intro j
          have hA := congrArg (fun l => l[j.val]?) hSh2Outs
          have hFr : (List.finRange 8)[j.val]? = some j := by rw [List.getElem?_eq_getElem (by simp)]; simp
          simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hA
          rw [slice16_eq_of_get_cache16 hMRec1 hA]; exact val_encodeLE_w128_chunk (by omega)
        exact slice128_eq_of_chunks8 hLen1 (by omega) hSh2L
          (h2c 0) (h2c 1) (h2c 2) (h2c 3) (h2c 4) (h2c 5) (h2c 6) (h2c 7)
      · have h3c : ∀ j : Fin 8, (stack1.drop (30960 + 16 * j.val)).take 16 = (sh3.drop (16 * j.val)).take 16 := by
          intro j
          have hA := congrArg (fun l => l[j.val]?) hSh3Outs
          have hFr : (List.finRange 8)[j.val]? = some j := by rw [List.getElem?_eq_getElem (by simp)]; simp
          simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hA
          rw [slice16_eq_of_get_cache16 hMRec1 hA]; exact val_encodeLE_w128_chunk (by omega)
        exact slice128_eq_of_chunks8 hLen1 (by omega) hSh3L
          (h3c 0) (h3c 1) (h3c 2) (h3c 3) (h3c 4) (h3c 5) (h3c 6) (h3c 7)
    have hPresOut : ∀ idx < 34800, ¬ (2208 ≤ idx ∧ idx < 2560) → ¬ (30576 ≤ idx ∧ idx < 31088) →
        stack1[idx]? = stack[idx]? :=
      fun idx hLt h1 h2 => hPresStrict idx hLt h1 (by omega) (by omega) (by omega) (by omega)
    exact BufReaches.done _ _ _ _ ⟨stack1, rfl, by rw [hBase1, hDq1, hRoEq], ⟨hLen1, hCsts1, hAllSh, hPresOut⟩⟩

/-- Lift 2-buffer `BufReaches` on `[0..34784)` (`buf 0`, `.w128`-only) and `[34792..34800)`
    (`buf 1`, `.w64` spill slot for `rHat16` in `b244..b249`), framing `[34784..34792)` untouched. -/
private theorem arm64WpPromotedBlock_of_stackSplit34792_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {b nb : BlockId} {args nextArgs : List Val} {regs : RegEnv}
    {stack : List (BitVec 8)} {P : List (BitVec 8) → Prop}
    (hLen : stack.length = 34800)
    (hReach : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ (sLo sHi : List (BitVec 8)),
        out = .jump nb nextArgs regs ∧
        m' = [.init (ab 0) .full sLo, .init (ab 0 + 34792#64) .full sHi] ∧
        sLo.length = 34784 ∧ sHi.length = 8 ∧
        P (sLo ++ (stack.drop 34784).take 8 ++ sHi))
      b args regs
      [.init (ab 0) .full (stack.take 34784), .init (ab 0 + 34792#64) .full (stack.drop 34792)]
      arm64BufRawSem)
    (hCont : ∀ stack' : List (BitVec 8), P stack' →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost nb nextArgs regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost b args regs := by
  have hSplit := ptsTo_split_slice (base := ab 0) (bs := stack) (off := 34784) (len := 8)
    (by omega) (by omega)
  have hM0 : (ptsTo (ab 0) .full stack ∗ F) =
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0) .full (stack.take 34784), .init (ab 0 + 34792#64) .full (stack.drop 34792)] ∗
       (ptsTo (ab 0 + 34784#64) .full ((stack.drop 34784).take 8) ∗ F)) := by
    rw [hSplit]
    simp [interpBufMem, interpBufCell]
    sep_perm
  rw [hM0]
  refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencNoise_keptPlan_valid
    (bufReaches_keptAllocaPlan hReach) ?_ ?_
  · intro nb' nvs' nrs' m' ⟨sLo, sHi, hOut, hM', hLoL, hHiL, hP⟩
    cases hOut; subst hM'
    let sMid := (stack.drop 34784).take 8
    have hMidL : sMid.length = 8 := by rw [List.length_take, List.length_drop, hLen]; omega
    have hRe : (interpBufMem arm64V4Arch.logic [.init (ab 0) .full sLo, .init (ab 0 + 34792#64) .full sHi] ∗
        (ptsTo (ab 0 + 34784#64) .full sMid ∗ F)) =
        (ptsTo (ab 0) .full (sLo ++ sMid ++ sHi) ∗ F) := by
      conv_rhs =>
        rw [List.append_assoc,
            ptsTo_append (by simp [hLoL, hMidL, hHiL]),
            ptsTo_append (by simp [hMidL, hHiL])]
      have hOff1 : ab 0 + BitVec.ofNat 64 sLo.length = ab 0 + 34784#64 := by rw [hLoL]
      have hOff2 : ab 0 + 34784#64 + BitVec.ofNat 64 sMid.length = ab 0 + 34792#64 := by
        rw [hMidL]; bv_omega
      rw [hOff1, hOff2]
      simp [interpBufMem, interpBufCell]
      sep_perm
    rw [hRe]
    exact hCont (sLo ++ sMid ++ sHi) hP
  · intro _ _ _ ⟨_, _, hOut, _⟩; cases hOut

private theorem init_empty_buf {base : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hLen : bs.length = len) (hBnd : len ≤ 2 ^ 64) :
    SymBuf.Matches { base := base, len := len } (.init base .full bs) :=
  ⟨bs, rfl, hLen, hBnd, fun _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ _ h => (by cases h), fun _ _ h _ _ => (by cases h)⟩

private theorem arm64WpPromotedBlock_of_stackSplitIn64_34792_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {b nb : BlockId} {args nextArgs : List Val} {regs : RegEnv}
    {stack : List (BitVec 8)} {inOff : Nat} {P : List (BitVec 8) → Prop}
    (hLen : stack.length = 34800)
    (hInLo : 30576 ≤ inOff) (hInHi : inOff + 64 ≤ 34792)
    (hReach : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ (sLo sHi : List (BitVec 8)),
        out = .jump nb nextArgs regs ∧
        m' = [.init (ab 0) .full sLo,
              .init (ab 0 + 34792#64) .full sHi,
              .init (ab 0 + BitVec.ofNat 64 inOff) .full ((stack.drop inOff).take 64)] ∧
        sLo.length = 30576 ∧ sHi.length = 8 ∧
        P (sLo ++ (stack.drop 30576).take 4216 ++ sHi))
      b args regs
      [.init (ab 0) .full (stack.take 30576),
       .init (ab 0 + 34792#64) .full (stack.drop 34792),
       .init (ab 0 + BitVec.ofNat 64 inOff) .full ((stack.drop inOff).take 64)]
      arm64BufRawSem)
    (hCont : ∀ stack' : List (BitVec 8), P stack' →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost nb nextArgs regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost b args regs := by
  let sMid := (stack.drop 30576).take 4216
  have hMidL : sMid.length = 4216 := by rw [List.length_take, List.length_drop, hLen]; omega
  have hSplit0 := ptsTo_split_slice (base := ab 0) (bs := stack) (off := 30576) (len := 4216)
    (by omega) (by omega)
  have hSplitMid := ptsTo_split_slice (base := ab 0 + 30576#64) (bs := sMid) (off := inOff - 30576) (len := 64)
    (by omega) (by omega)
  have hInSlice : (sMid.drop (inOff - 30576)).take 64 = (stack.drop inOff).take 64 := by
    have := slice_of_slice (bs := stack) (o1 := 30576) (l1 := 4216) (o2 := inOff - 30576) (l2 := 64) (by omega)
    simpa only [sMid, show 30576 + (inOff - 30576) = inOff by omega] using this
  have hInAddr : ab 0 + 30576#64 + BitVec.ofNat 64 (inOff - 30576) = ab 0 + BitVec.ofNat 64 inOff := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact congrArg (ab 0 + BitVec.ofNat 64 ·) (by omega)
  rw [hInSlice, hInAddr] at hSplitMid
  let Frest : SepProp :=
    ptsTo (ab 0 + 30576#64) .full (sMid.take (inOff - 30576)) ∗
    ptsTo (ab 0 + 30576#64 + BitVec.ofNat 64 (inOff - 30576 + 64)) .full (sMid.drop (inOff - 30576 + 64)) ∗ F
  have hM0 : (ptsTo (ab 0) .full stack ∗ F) =
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0) .full (stack.take 30576),
         .init (ab 0 + 34792#64) .full (stack.drop 34792),
         .init (ab 0 + BitVec.ofNat 64 inOff) .full ((stack.drop inOff).take 64)] ∗ Frest) := by
    have hS0 : ptsTo (ab 0) .full stack =
        (ptsTo (ab 0) .full (stack.take 30576) ∗ ptsTo (ab 0 + 30576#64) .full sMid ∗
         ptsTo (ab 0 + 34792#64) .full (stack.drop 34792)) := hSplit0
    rw [hS0, hSplitMid]; simp [interpBufMem, interpBufCell, Frest]; sep_perm
  rw [hM0]
  refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencNoise_keptPlan_valid
    (bufReaches_keptAllocaPlan hReach) ?_ ?_
  · intro nb' nvs' nrs' m' ⟨sLo, sHi, hOut, hM', hLoL, hHiL, hP⟩
    cases hOut; subst hM'
    have hRe : (interpBufMem arm64V4Arch.logic
          [.init (ab 0) .full sLo,
           .init (ab 0 + 34792#64) .full sHi,
           .init (ab 0 + BitVec.ofNat 64 inOff) .full ((stack.drop inOff).take 64)] ∗ Frest) =
        (ptsTo (ab 0) .full (sLo ++ sMid ++ sHi) ∗ F) := by
      have hApp : ptsTo (ab 0) .full (sLo ++ sMid ++ sHi) =
          (ptsTo (ab 0) .full sLo ∗ ptsTo (ab 0 + 30576#64) .full sMid ∗ ptsTo (ab 0 + 34792#64) .full sHi) := by
        rw [List.append_assoc,
            ptsTo_append (by simp [hLoL, hMidL, hHiL]),
            ptsTo_append (by simp [hMidL, hHiL])]
        have hOff1 : ab 0 + BitVec.ofNat 64 sLo.length = ab 0 + 30576#64 := by rw [hLoL]
        have hOff2 : ab 0 + 30576#64 + BitVec.ofNat 64 sMid.length = ab 0 + 34792#64 := by
          rw [hMidL]; rw [BitVec.add_assoc]; rfl
        rw [hOff1, hOff2]
      rw [hApp, hSplitMid]; simp [interpBufMem, interpBufCell, Frest]; sep_perm
    rw [hRe]; exact hCont (sLo ++ sMid ++ sHi) hP
  · intro _ _ _ ⟨_, _, hOut, _⟩; cases hOut

set_option maxHeartbeats 600000 in
/-- Single inner `CBD2` iteration (`b244..b249`) for polynomial `i : Fin 4` and half `half : Bool`
    of `r[i]`, splitting `[0..30576)` (`buf 0`), `[34792..34800)` (`buf 1`), and `[inOff..inOff+64)` (`buf 2`). -/
private theorem b244_iter_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack sh64 : List (BitVec 8)}
    {i : Fin 4} {half : Bool}
    (hLen : stack.length = 34800)
    (hCsts : stackHasDecCbd2Csts stack)
    (hShL : sh64.length = 64)
    (hSh : (stack.drop (30576 + 128 * i.val + if half then 64 else 0)).take 64 = sh64)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∀ m : Fin 16,
        (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
          Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m))) →
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ ((if half then 14816 else 14560) ≤ idx ∧ idx < (if half then 14816 else 14560) + 256) →
        ¬ (34792 ≤ idx ∧ idx < 34800) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost
          (if half then 250 else 244)
          (if half then kyberDecB250Args envCtx ab i
           else
            [.int .w64 256#64,
             .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val + 64)),
             .int .w64 411#64, .int .w64 (ab 0 + 14560#64), .int .w64 18426#64, .int .w64 1017#64,
             .int .w64 (envCtx.symAddr 6), .int .w64 55004#64, .int .w64 (ab 0 + 34864#64),
             .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
             .int .w64 8800#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
             .int .w64 49373#64, .int .w64 62209#64, .int .w64 20159#64,
             .int .w64 (BitVec.ofNat 64 i.val), .int .w64 (BitVec.ofNat 64 (i.val + 1)),
             .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
             .int .w64 64855#64, .int .w64 63994#64]) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 244
        [.int .w64 (if half then 256#64 else 0#64),
         .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)),
         .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val + if half then 64 else 0)),
         .int .w64 411#64, .int .w64 (ab 0 + 14560#64), .int .w64 18426#64, .int .w64 1017#64,
         .int .w64 (envCtx.symAddr 6), .int .w64 55004#64, .int .w64 (ab 0 + 34864#64),
         .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
         .int .w64 8800#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
         .int .w64 49373#64, .int .w64 62209#64, .int .w64 20159#64,
         .int .w64 (BitVec.ofNat 64 i.val), .int .w64 (BitVec.ofNat 64 (i.val + 1)),
         .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
         .int .w64 64855#64, .int .w64 63994#64] regs := by
  let inOff : Nat := 30576 + 128 * i.val + if half then 64 else 0
  let sLo0 := stack.take 30576
  have hLo0L : sLo0.length = 30576 := by rw [List.length_take, hLen]; omega
  let fChunk : Nat → BitVec 128 := fun k =>
    match decCbd2CstChunk k with
    | some v => v
    | none => word128OfBytesLE sLo0 (16 * k)
  have hOrig : ∀ k, 16 * k + 16 ≤ 30576 →
      (sLo0.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunk k)) := by
    intro k hk
    have hLoSl : (sLo0.drop (16 * k)).take 16 = (stack.drop (16 * k)).take 16 := by
      have := slice_of_slice (bs := stack) (o1 := 0) (l1 := 30576) (o2 := 16 * k) (l2 := 16) (by omega)
      simpa [sLo0] using this
    dsimp only [fChunk]
    cases hC : decCbd2CstChunk k with
    | some v => rw [hLoSl]; exact hCsts k v hC
    | none => exact (val_encodeLE_w128_chunk (by rw [hLo0L]; omega)).symm
  have hOrigIn0 : ∀ k, 16 * k + 16 ≤ 64 →
      (sh64.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128
        (fIn4 (word128OfBytesLE sh64 0) (word128OfBytesLE sh64 16)
              (word128OfBytesLE sh64 32) (word128OfBytesLE sh64 48) k)) := by
    intro k hk
    match k with
    | 0 | 1 | 2 | 3 => exact (val_encodeLE_w128_chunk (by omega)).symm
    | _ + 4 => omega
  have hT0 := simdDeinterleave4_16b_eq_bytes sh64 0
  have hT1 := simdDeinterleave4_16b_eq_bytes sh64 1
  have hT2 := simdDeinterleave4_16b_eq_bytes sh64 2
  have hT3 := simdDeinterleave4_16b_eq_bytes sh64 3
  generalize hC0 : word128OfBytesLE sh64 0 = c0 at hOrigIn0 hT0 hT1 hT2 hT3
  generalize hC1 : word128OfBytesLE sh64 16 = c1 at hOrigIn0 hT0 hT1 hT2 hT3
  generalize hC2 : word128OfBytesLE sh64 32 = c2 at hOrigIn0 hT0 hT1 hT2 hT3
  generalize hC3 : word128OfBytesLE sh64 48 = c3 at hOrigIn0 hT0 hT1 hT2 hT3
  let sb0 : SymBuf := { base := ab 0, len := 30576, chunk16 := some fChunk }
  let sb1 : SymBuf := { base := ab 0 + 34792#64, len := 8 }
  let sbIn : SymBuf := { base := ab 0 + BitVec.ofNat 64 inOff, len := 64, chunk16 := some (fIn4 c0 c1 c2 c3) }
  let bases : Nat → BitVec 64 := symBases [sb0, sb1, sbIn]
  have hAlloca : ∀ slot sv, (fun s => if s == 0 then some (SymVal.ptr 0 0) else none) slot = some sv →
      sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot <;> simp at h; subst h; rfl
  have hSymEmpty : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  let t1 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c0 c1 c2 c3
  let t2 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c0 c1 c2 c3
  let t3 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c0 c1 c2 c3
  let t4 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c0 c1 c2 c3
  let w4_7 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off480Atom.bytes 0)
  let w0_3 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off490Atom.bytes 0)
  let w12_15 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off460Atom.bytes 0)
  let w8_11 := Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
    (word128OfBytesLE LibsignalBinary.Generated.Crypto.libcrux_ml_kem_cst16_off470Atom.bytes 0)
  let m55 := 0x55555555555555555555555555555555#128
  let e0v := simdUshr4s w0_3 1 &&& m55
  let o0v := w0_3 &&& m55
  let e1v := simdUshr4s w4_7 1 &&& m55
  let o1v := w4_7 &&& m55
  let e2v := simdUshr4s w8_11 1 &&& m55
  let o2v := w8_11 &&& m55
  let e3v := simdUshr4s w12_15 1 &&& m55
  let o3v := w12_15 &&& m55
  have hOutEq : ∀ m : Fin 16,
      hwCbd2OutVec_fromEO e0v o0v e1v o1v e2v o2v e3v o3v m =
        Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m := by
    intro m
    rw [hwCbd2OutVec_eq_vecs]
    dsimp only [hwCbd2OutVec_fromEO, hwCbd2OutVec_vecs, hwCbd2PartA_vecs, hwCbd2PartA_fromT,
      e0v, o0v, e1v, o1v, e2v, o2v, e3v, o3v, w4_7, w0_3, w12_15, w8_11, t1, t2, t3, t4, m55]
    rw [hC0, hC1, hC2, hC3, hT0, hT1, hT2, hT3]
    rfl
  -- Cut 2 (`b245..b249`): parametric over opaque scalars + e0..o3 -> only 2 `cases half`!
  have hTail : ∀ (pSh rHat16 pInNext zPtr iv i1v : BitVec 64)
      (e0 o0 e1 o1 e2 o2 e3 o3 : BitVec 128),
      let sb1W : SymBuf := { base := ab 0 + 34792#64, len := 8, cache8 := [(0, rHat16)] }
      (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        4 245
        [.val (.int .w64 (if half then 256#64 else 0#64)),
         .val (.int .w64 pSh), .ptr 0 2128, .ptr 0 2128, .val (.int .w64 pInNext),
         .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
         .val (.int .w64 zPtr), .val (.int .w64 55004#64), .ptr 1 72,
         .val (.v128 o1), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
         .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64), .val (.int .w64 8859#64),
         .val (.v128 o2), .val (.v128 (simdAdd4s e1 o1)), .val (.v128 o3), .val (.v128 e3),
         .val (.v128 (simdAdd4s e0 o0)), .val (.v128 e2), .val (.v128 (simdAddhn4h e0 o0)), .val (.v128 e1),
         .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
         .val (.int .w64 62209#64), .val (.int .w64 20159#64), .val (.int .w64 iv), .val (.int .w64 i1v),
         .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
         .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)]
        [sb0, sb1W, sbIn]).bind (fun (bEnd, argsEnd, bufsEnd) =>
      (mlkemV5KyberDec_l1.blocks[249]?).bind fun blk249 =>
      (stepMlKemOpsFast (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        blk249.ops argsEnd.reverse bufsEnd).bind fun (eEnd, bufsEnd') =>
      match bufsEnd' with
      | [sbEnd0, sbEnd1, sbEndIn] =>
          let cond := symEnvGet eEnd 0
          let nextArgs := match blk249.term with
            | .condBr _ _ ta _ ea => (if half then ea else ta).map (symEnvGet eEnd)
            | _ => []
          let outOff := if half then 14816 else 14560
          let wrOk := sbEnd0.cache16.all fun p =>
            (1792 ≤ p.1 && p.1 < 2208) || (outOff ≤ p.1 && p.1 < outOff + 256)
          let outs := (List.finRange 16).map fun m => lookupNat sbEnd0.cache16 (outOff + 16 * m.val)
          some (bEnd, blk249.term, cond, nextArgs, sbEnd0.len, sbEnd0.dq, sbEnd0.chunk16.isSome,
            sbEnd1.len, sbEnd1.dq, sbEndIn, wrOk, outs)
      | _ => none) =
      some (249,
        .condBr 0 244 [77, 76, 17, 74, 73, 72, 71, 70, 69, 68, 67, 63, 62, 61, 60, 59, 58, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33]
          250 [76, 17, 73, 72, 71, 70, 69, 68, 67, 63, 62, 61, 60, 59, 58, 45, 44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33],
        .val (.bool (!half)),
        (if half then
          [.val (.int .w64 pSh), .val (.int .w64 rHat16),
           .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
           .val (.int .w64 zPtr), .val (.int .w64 55004#64), .ptr 1 72,
           .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
           .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
           .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
           .val (.int .w64 iv), .val (.int .w64 i1v),
           .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
           .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)]
         else
          [.val (.int .w64 256#64), .val (.int .w64 pSh), .val (.int .w64 rHat16), .val (.int .w64 pInNext),
           .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
           .val (.int .w64 zPtr), .val (.int .w64 55004#64), .ptr 1 72,
           .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
           .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
           .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
           .val (.int .w64 iv), .val (.int .w64 i1v),
           .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
           .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)]),
        30576, .full, true, 8, .full, sbIn, true,
        (List.finRange 16).map fun m => some (hwCbd2OutVec_fromEO e0 o0 e1 o1 e2 o2 e3 o3 m)) := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    simp only [runBrChain_eq_FE, decBlk_eq_tree, stepMlKemOpsFast_ofArgs_eq_FE, opt_bind_map,
      noiseEnvGet_toList, noiseEnvGet_toList_apply]
    cases half <;> rfl
  -- Cut 1 (`b244`): 1 block (85 ops) — independent of `i` and `half`! Runs ONCE instead of 8x!
  have hHead : ∀ (hVal pSh rHat16 zPtr iv i1v : BitVec 64),
      runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        1 244
        [.val (.int .w64 hVal),
         .val (.int .w64 pSh), .val (.int .w64 rHat16), .ptr 2 0,
         .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
         .val (.int .w64 zPtr), .val (.int .w64 55004#64), .ptr 1 72,
         .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
         .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
         .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
         .val (.int .w64 iv), .val (.int .w64 i1v),
         .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
         .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)]
        [sb0, sb1, sbIn] =
      some (245,
        [.val (.int .w64 hVal),
         .val (.int .w64 pSh), .ptr 0 2128, .ptr 0 2128, .ptr 2 64,
         .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
         .val (.int .w64 zPtr), .val (.int .w64 55004#64), .ptr 1 72,
         .val (.v128 o1v), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
         .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64), .val (.int .w64 8859#64),
         .val (.v128 o2v), .val (.v128 (simdAdd4s e1v o1v)), .val (.v128 o3v), .val (.v128 e3v),
         .val (.v128 (simdAdd4s e0v o0v)), .val (.v128 e2v), .val (.v128 (simdAddhn4h e0v o0v)), .val (.v128 e1v),
         .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
         .val (.int .w64 62209#64), .val (.int .w64 20159#64), .val (.int .w64 iv), .val (.int .w64 i1v),
         .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
         .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)],
        [sb0, { base := ab 0 + 34792#64, len := 8, cache8 := [(0, rHat16)] }, sbIn]) := by
    intro _ _ _ _ _ _
    simp only [runBrChain_eq_FE]; rfl
  refine arm64WpPromotedBlock_of_stackSplitIn64_34792_bufReaches (inOff := inOff) hLen
    (by dsimp only [inOff]; have := i.isLt; cases half <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
    (by dsimp only [inOff]; have := i.isLt; cases half <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega)
    (P := fun stack' =>
      stack'.length = 34800 ∧
      (∀ m : Fin 16,
        (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
          Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m))) ∧
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ ((if half then 14816 else 14560) ≤ idx ∧ idx < (if half then 14816 else 14560) + 256) →
        ¬ (34792 ≤ idx ∧ idx < 34800) →
        stack'[idx]? = stack[idx]?))
    ?_ (fun stack' ⟨hL, hO, hPr⟩ => hCont stack' hL hO hPr)
  let pShV : BitVec 64 := ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)
  let rHat16V : BitVec 64 := ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)
  let pInNextV : BitVec 64 := ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val + (if half then 64 else 0) + 64)
  let zPtrV : BitVec 64 := envCtx.symAddr 6
  let ivV : BitVec 64 := BitVec.ofNat 64 i.val
  let i1vV : BitVec 64 := BitVec.ofNat 64 (i.val + 1)
  have hX29 : (SymVal.ptr 1 72).eval bases = .int .w64 (ab 0 + 34864#64) := by
    change Val.int .w64 ((ab 0 + 34792#64) + 72#64) = Val.int .w64 (ab 0 + 34864#64)
    rw [BitVec.add_assoc]; rfl
  have hPtrIn0 : (SymVal.ptr 2 0).eval bases = .int .w64 (ab 0 + BitVec.ofNat 64 inOff) := rfl
  have hPtrIn64 : (SymVal.ptr 2 64).eval bases = .int .w64 pInNextV := by
    change Val.int .w64 ((ab 0 + BitVec.ofNat 64 inOff) + 64#64) = Val.int .w64 pInNextV
    dsimp only [inOff, pInNextV]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hM0 : SymBufsMatch [sb0, sb1, sbIn]
      [.init (ab 0) .full sLo0,
       .init (ab 0 + 34792#64) .full (stack.drop 34792),
       .init (ab 0 + BitVec.ofNat 64 inOff) .full ((stack.drop inOff).take 64)] :=
    symBufsMatch_cons
      (by dsimp only [sb0]; rw [← hLo0L]; exact init_chunk16_noConst (by omega) (by rw [hLo0L]; exact hOrig))
      (symBufsMatch_cons
        (init_empty_buf (by rw [List.length_drop, hLen]) (by decide))
        (symBufsMatch_cons
          (by dsimp only [sbIn, inOff]; rw [hSh]
              exact ⟨sh64, rfl, hShL, (by dsimp only; decide), (fun _ h => by cases h), (fun _ _ h => by cases h),
                (fun _ _ h => by cases h), (fun _ k h _ hLt => by cases h; exact hOrigIn0 k hLt)⟩)
          symBufsMatch_nil))
  have hArgsInit :
      [Val.int .w64 (if half then 256#64 else 0#64),
       .int .w64 pShV, .int .w64 rHat16V,
       .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val + if half then 64 else 0)),
       .int .w64 411#64, .int .w64 (ab 0 + 14560#64), .int .w64 18426#64, .int .w64 1017#64,
       .int .w64 zPtrV, .int .w64 55004#64, .int .w64 (ab 0 + 34864#64),
       .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
       .int .w64 8800#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
       .int .w64 49373#64, .int .w64 62209#64, .int .w64 20159#64,
       .int .w64 ivV, .int .w64 i1vV,
       .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
       .int .w64 64855#64, .int .w64 63994#64] =
      ([.val (.int .w64 (if half then 256#64 else 0#64)),
        .val (.int .w64 pShV), .val (.int .w64 rHat16V), .ptr 2 0,
        .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
        .val (.int .w64 zPtrV), .val (.int .w64 55004#64), .ptr 1 72,
        .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
        .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
        .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
        .val (.int .w64 ivV), .val (.int .w64 i1vV),
        .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
        .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)].map
          (SymVal.eval bases)) := by
    simp only [List.map_cons, List.map_nil, hX29, hPtrIn0]; rfl
  rw [hArgsInit]
  refine bufReaches_runBrChain 1 (symBases_agree [sb0, sb1, sbIn]) hSymEmpty hAlloca
    (hHead (if half then 256#64 else 0#64) pShV rHat16V zPtrV ivV i1vV) hM0 ?_
  intro m1 hM1
  have hBridge245 :
      ([.val (.int .w64 (if half then 256#64 else 0#64)),
        .val (.int .w64 pShV), .ptr 0 2128, .ptr 0 2128, .ptr 2 64,
        .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
        .val (.int .w64 zPtrV), .val (.int .w64 55004#64), .ptr 1 72,
        .val (.v128 o1v), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
        .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64), .val (.int .w64 8859#64),
        .val (.v128 o2v), .val (.v128 (simdAdd4s e1v o1v)), .val (.v128 o3v), .val (.v128 e3v),
        .val (.v128 (simdAdd4s e0v o0v)), .val (.v128 e2v), .val (.v128 (simdAddhn4h e0v o0v)), .val (.v128 e1v),
        .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
        .val (.int .w64 62209#64), .val (.int .w64 20159#64), .val (.int .w64 ivV), .val (.int .w64 i1vV),
        .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
        .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)].map (SymVal.eval bases)) =
      ([.val (.int .w64 (if half then 256#64 else 0#64)),
        .val (.int .w64 pShV), .ptr 0 2128, .ptr 0 2128, .val (.int .w64 pInNextV),
        .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
        .val (.int .w64 zPtrV), .val (.int .w64 55004#64), .ptr 1 72,
        .val (.v128 o1v), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
        .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64), .val (.int .w64 8859#64),
        .val (.v128 o2v), .val (.v128 (simdAdd4s e1v o1v)), .val (.v128 o3v), .val (.v128 e3v),
        .val (.v128 (simdAdd4s e0v o0v)), .val (.v128 e2v), .val (.v128 (simdAddhn4h e0v o0v)), .val (.v128 e1v),
        .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
        .val (.int .w64 62209#64), .val (.int .w64 20159#64), .val (.int .w64 ivV), .val (.int .w64 i1vV),
        .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
        .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)].map (SymVal.eval bases)) := by
    simp only [List.map_cons, List.map_nil, hPtrIn64]; rfl
  rw [hBridge245]
  have hTailInst := hTail pShV rHat16V pInNextV zPtrV ivV i1vV e0v o0v e1v o1v e2v o2v e3v o3v
  rcases Option.bind_eq_some_iff.mp hTailInst with ⟨⟨bEnd, argsEnd, bufsEnd⟩, hRun2, hT1⟩
  rcases Option.bind_eq_some_iff.mp hT1 with ⟨blk249, hBlk249, hT2⟩
  rcases Option.bind_eq_some_iff.mp hT2 with ⟨⟨eEnd, bufsEnd'⟩, hStep249, hT3⟩
  rcases bufsEnd' with _ | ⟨sbEnd0, _ | ⟨sbEnd1, _ | ⟨sbEndIn, _ | _⟩⟩⟩ <;> try cases hT3
  simp only [Option.some.injEq, Prod.mk.injEq] at hT3
  rcases hT3 with ⟨rfl, hTerm249, hCond, hNextArgs, hEndLen0, hEndDq0, hChSome0, hEndLen1, hEndDq1, hSbInEq, hWrOk, hOuts⟩
  subst hSbInEq
  have hBases1 : ∀ j sb, ([sb0, { base := ab 0 + 34792#64, len := 8, cache8 := [(0, rHat16V)] }, sbIn] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb hj; match j with | 0 | 1 | 2 => simp at hj; subst hj; rfl | _ + 3 => simp at hj
  have hBases2 := runBrChain_preserves_bases 4 hRun2 hBases1
  have hBasesEnd := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep249 hBases2
  refine bufReaches_runBrChain 4 hBases1 hSymEmpty hAlloca hRun2 hM1 ?_
  intro m2 hM2
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk249 hTerm249 hBases2 hSymEmpty hAlloca
    hStep249 (by rw [hCond]; rfl) hM2 ?_
  intro mEnd hMEnd
  rcases symBufsMatch_cons_elim hMEnd with ⟨cEnd0, mR1, rfl, hMEnd0, hMR1⟩
  rcases symBufsMatch_cons_elim hMR1 with ⟨cEnd1, mR2, rfl, hMEnd1, hMR2⟩
  rcases symBufsMatch_cons_elim hMR2 with ⟨cEndIn, mR3, rfl, hMEndIn, hMR3⟩
  rw [symBufsMatch_nil_elim hMR3]
  rcases hMEnd0 with ⟨sLo, rfl, hSLoL, hSB0, hSCo0, hSC16_0, hSC8_0, hSCh0⟩
  rcases hMEnd1 with ⟨sHi, rfl, hSHiL, _, _, _, _, _⟩
  rcases hMEndIn with ⟨sIn', rfl, hSInL, _, _, _, _, hChIn'⟩
  have hEndBase0 : sbEnd0.base = ab 0 := hBasesEnd 0 sbEnd0 rfl
  have hEndBase1 : sbEnd1.base = ab 0 + 34792#64 := hBasesEnd 1 sbEnd1 rfl
  have hLoL : sLo.length = 30576 := by rw [hSLoL, hEndLen0]
  have hHiL : sHi.length = 8 := by rw [hSHiL, hEndLen1]
  have hSInEq : sIn' = (stack.drop inOff).take 64 := by
    dsimp only [inOff]; rw [hSh]; apply List.ext_getElem (by rw [hSInL, hShL])
    intro idx hi1 hi2
    have h16 := hChIn' (fIn4 c0 c1 c2 c3) (idx / 16) rfl rfl (by dsimp only [sbIn] at hSInL ⊢; omega)
    have hOrig16 := hOrigIn0 (idx / 16) (by omega)
    have hEq16 : (sIn'.drop (16 * (idx / 16))).take 16 = (sh64.drop (16 * (idx / 16))).take 16 := by
      rw [h16, hOrig16]
    have hAt := congrArg (fun l => l[idx % 16]?) hEq16
    simp only [List.getElem?_take_of_lt (by omega : idx % 16 < 16), List.getElem?_drop,
      show 16 * (idx / 16) + idx % 16 = idx by omega, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      Option.some.injEq] at hAt
    exact hAt
  have hChOr0 : ∀ sb, ([sb0, { base := ab 0 + 34792#64, len := 8, cache8 := [(0, rHat16V)] }, sbIn] : List SymBuf)[0]? = some sb → sb.chunk16 = some fChunk ∨ sb.chunk16 = none := by
    intro sb h; cases h; exact Or.inl rfl
  have hChOr2 := runBrChain_preserves_chunk16_or_none 4 hRun2 hChOr0
  have hChOrEnd := stepMlKemOpsFast_preserves_chunk16_or_none blk249.ops hStep249 hChOr2
  have hEndCh0 : sbEnd0.chunk16 = some fChunk := chunk16_eq_some_of_or_none (hChOrEnd sbEnd0 rfl) hChSome0
  have hMRec0 : sbEnd0.Matches (.init sbEnd0.base sbEnd0.dq sLo) :=
    ⟨sLo, rfl, hSLoL, hSB0, hSCo0, hSC16_0, hSC8_0, hSCh0⟩
  let sMid := (stack.drop 30576).take 4216
  have hMidL : sMid.length = 4216 := by rw [List.length_take, List.length_drop, hLen]; omega
  let stack' := sLo ++ sMid ++ sHi
  have hLen' : stack'.length = 34800 := by simp [stack', hLoL, hMidL, hHiL]
  have hOutsOk : ∀ m : Fin 16,
      (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseCbdPure.hwCbd2OutVec sh64 m)) := by
    intro m
    have hAt := congrArg (fun l => l[m.val]?) hOuts
    have hFr : (List.finRange 16)[m.val]? = some m := by rw [List.getElem?_eq_getElem (by simp)]; simp
    simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hAt
    have hSl := slice16_eq_of_get_cache16 hMRec0 hAt
    have hSlEq : (stack'.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 =
        (sLo.drop ((if half then 14816 else 14560) + 16 * m.val)).take 16 := by
      dsimp only [stack']
      rw [List.append_assoc, List.drop_append, List.take_append_of_le_length (by rw [List.length_drop, hLoL]; cases half <;> simp <;> omega)]
    rw [hSlEq, hSl, hOutEq m]
  have hPres : ∀ idx < 34800,
      ¬ (1792 ≤ idx ∧ idx < 2208) →
      ¬ ((if half then 14816 else 14560) ≤ idx ∧ idx < (if half then 14816 else 14560) + 256) →
      ¬ (34792 ≤ idx ∧ idx < 34800) →
      stack'[idx]? = stack[idx]? := by
    intro idx hLt h1 h2 h3
    by_cases hLo : idx < 30576
    · have hGet1 : stack'[idx]? = sLo[idx]? := by
        dsimp only [stack']
        rw [List.append_assoc, List.getElem?_append_left (by omega)]
      have hGet2 : sLo0[idx]? = stack[idx]? := by
        dsimp only [sLo0]; rw [List.getElem?_take_of_lt hLo]
      rw [hGet1, ← hGet2]
      refine stack_getElem?_eq_of_chunk16 hMRec0 hEndCh0
        (by rw [hEndLen0]; exact hOrig) (by rw [hEndLen0]) (by rw [hEndLen0]; exact hLo) ?_
      refine lookupNat_none_of_all sbEnd0.cache16 (16 * (idx / 16)) ?_
      rw [List.all_eq_true]
      intro p hp
      have hP := List.all_eq_true.mp hWrOk p hp
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hP
      simp only [Bool.not_eq_true']
      show (p.1 == 16 * (idx / 16)) = false
      cases half <;> simp at hP h2 <;> exact beq_false_of_ne (by omega)
    · have hMid : 30576 ≤ idx ∧ idx < 34792 := by omega
      dsimp only [stack', sMid]
      rw [List.append_assoc, List.getElem?_append_right (by omega),
          List.getElem?_append_left (by rw [hLoL, hMidL]; omega),
          List.getElem?_take_of_lt (by omega), List.getElem?_drop]
      congr 1; omega
  cases half
  · simp only [Bool.not_false, ↓reduceIte]
    have hNext' := hNextArgs
    simp only [hTerm249, Bool.false_eq_true, ↓reduceIte] at hNext'
    rw [hNext']
    have hMap : ([.val (.int .w64 256#64), .val (.int .w64 pShV), .val (.int .w64 rHat16V), .val (.int .w64 pInNextV),
        .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
        .val (.int .w64 zPtrV), .val (.int .w64 55004#64), .ptr 1 72,
        .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
        .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
        .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
        .val (.int .w64 ivV), .val (.int .w64 i1vV),
        .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
        .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)].map (SymVal.eval bases)) =
        [.int .w64 256#64, .int .w64 pShV, .int .w64 rHat16V,
         .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val + 64)),
         .int .w64 411#64, .int .w64 (ab 0 + 14560#64), .int .w64 18426#64, .int .w64 1017#64,
         .int .w64 zPtrV, .int .w64 55004#64, .int .w64 (ab 0 + 34864#64),
         .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
         .int .w64 8800#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
         .int .w64 49373#64, .int .w64 62209#64, .int .w64 20159#64,
         .int .w64 ivV, .int .w64 i1vV,
         .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
         .int .w64 64855#64, .int .w64 63994#64] := by
      simp only [List.map_cons, List.map_nil, hX29]; rfl
    exact BufReaches.done _ _ _ _ ⟨sLo, sHi, by rw [hMap]; simp [pShV, rHat16V, zPtrV, ivV, i1vV],
      by rw [hEndBase0, hEndDq0, hEndBase1, hEndDq1, hSInEq], hLoL, hHiL, ⟨hLen', hOutsOk, hPres⟩⟩
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hNext' := hNextArgs
    simp only [hTerm249, ↓reduceIte] at hNext'
    rw [hNext']
    have hMap : ([.val (.int .w64 pShV), .val (.int .w64 rHat16V),
        .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
        .val (.int .w64 zPtrV), .val (.int .w64 55004#64), .ptr 1 72,
        .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
        .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
        .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
        .val (.int .w64 ivV), .val (.int .w64 i1vV),
        .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
        .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)].map (SymVal.eval bases)) =
        kyberDecB250Args envCtx ab i := by
      simp only [List.map_cons, List.map_nil, hX29]; rfl
    exact BufReaches.done _ _ _ _ ⟨sLo, sHi, by rw [hMap],
      by rw [hEndBase0, hEndDq0, hEndBase1, hEndDq1, hSInEq], hLoL, hHiL, ⟨hLen', hOutsOk, hPres⟩⟩

/-- Part 6b (`b243 → b244..b249 × 2 → b250`) for polynomial `i : Fin 4`: computes
    `p0 = neonCbd2Poly16 sh_i` into `[14560..15072)`, preserving every byte outside
    `[1792..2208) ∪ [14560..15072) ∪ [34792..34800)`. -/
private theorem b243_to_b250_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    {i : Fin 4}
    (hLen : stack.length = 34800)
    (hCsts : stackHasDecCbd2Csts stack)
    (hShI : (stack.drop (30576 + 128 * i.val)).take 128 =
      shake256List 128 (coins ++ [BitVec.ofNat 8 i.val]))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∀ k : Fin 32, (stack'.drop (14560 + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (PolyVec128 (neonCbd2Poly16 (shake256List 128 (coins ++ [BitVec.ofNat 8 i.val]))) k))) →
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ (14560 ≤ idx ∧ idx < 15072) →
        ¬ (34792 ≤ idx ∧ idx < 34800) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 250 (kyberDecB250Args envCtx ab i) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 243 (kyberDecB243Args envCtx ab i) regs := by
  let shI := shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])
  have hShIL : shI.length = 128 := shake256List_length 128 _
  let fInit : Nat → BitVec 128 := fun k => word128OfBytesLE stack (16 * k)
  let sb0 : SymBuf := { base := ab 0, len := 34800, chunk16 := some fInit }
  let bases0 : Nat → BitVec 64 := symBases [sb0]
  have hAlloca0 : ∀ slot sv, (fun s => if s == 0 then some (SymVal.ptr 0 0) else none) slot = some sv →
      sv.eval bases0 = .int .w64 (ab slot) := by
    intro slot sv h; cases slot <;> simp at h; subst h; rfl
  have hSymEmpty0 : ∀ s sv, (fun _ : SymId => (none : Option SymVal)) s = some sv →
      sv.eval bases0 = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  have hB243 : ∀ (pSh rHat16 zPtr : BitVec 64),
      (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none)
        1 243
        [.val (.int .w64 pSh), .val (.int .w64 rHat16), .val (.int .w64 411#64), .ptr 0 14560,
         .val (.int .w64 18426#64), .val (.int .w64 1017#64), .val (.int .w64 zPtr),
         .val (.int .w64 55004#64), .ptr 0 34864,
         .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
         .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
         .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
         .val (.int .w64 (BitVec.ofNat 64 i.val)),
         .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
         .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)]
        [sb0]).bind (fun (b1, a1, bs1) =>
      match bs1 with
      | [sb1] =>
          let wrOk := sb1.cache16.all fun p => 14560 ≤ p.1 && p.1 < 15072
          some (b1, a1, sb1.len, sb1.dq, sb1.chunk16.isSome, wrOk)
      | _ => none) =
      some (244,
        [.val (.int .w64 0#64), .val (.int .w64 pSh), .val (.int .w64 rHat16),
         .val (.int .w64 (0#64 ||| pSh)), .val (.int .w64 411#64), .ptr 0 14560,
         .val (.int .w64 18426#64), .val (.int .w64 1017#64), .val (.int .w64 zPtr),
         .val (.int .w64 55004#64), .ptr 0 34864,
         .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
         .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
         .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
         .val (.int .w64 (BitVec.ofNat 64 i.val)), .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))),
         .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
         .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)],
        34800, .full, true, true) := by
    intro _ _ _; simp only [runBrChain_eq_FE]; fin_cases i <;> rfl
  let pShV : BitVec 64 := ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)
  let rHat16V : BitVec 64 := ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)
  let zPtrV : BitVec 64 := envCtx.symAddr 6
  refine arm64WpPromotedBlock_of_stack_bufReaches
    (nb := 244)
    (nextArgs :=
      [.int .w64 0#64, .int .w64 pShV, .int .w64 rHat16V, .int .w64 pShV,
       .int .w64 411#64, .int .w64 (ab 0 + 14560#64), .int .w64 18426#64, .int .w64 1017#64,
       .int .w64 zPtrV, .int .w64 55004#64, .int .w64 (ab 0 + 34864#64),
       .int .w64 37463#64, .int .w64 24313#64, .int .w64 732#64, .int .w64 608#64,
       .int .w64 8800#64, .int .w64 8859#64, .int .w64 26675#64, .int .w64 63965#64,
       .int .w64 49373#64, .int .w64 62209#64, .int .w64 20159#64,
       .int .w64 (BitVec.ofNat 64 i.val), .int .w64 (BitVec.ofNat 64 (i.val + 1)),
       .int .w64 64434#64, .int .w64 63934#64, .int .w64 21438#64, .int .w64 39294#64,
       .int .w64 64855#64, .int .w64 63994#64])
    (P := fun stack1 =>
      stack1.length = 34800 ∧
      (∀ idx < 34800, ¬ (14560 ≤ idx ∧ idx < 15072) → stack1[idx]? = stack[idx]?))
    ?_ ?_
  · rcases Option.bind_eq_some_iff.mp (hB243 pShV rHat16V zPtrV) with ⟨⟨b1, a1, bs1⟩, hRun1, hEq1⟩
    cases bs1 with
    | nil => cases hEq1
    | cons sb1 r1 =>
      cases r1 with
      | cons _ _ => cases hEq1
      | nil =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hEq1
        rcases hEq1 with ⟨rfl, rfl, hL1, hDq1, hChS1, hWr1⟩
        have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack] :=
          symBufsMatch_cons
            (by dsimp only [sb0]; rw [← hLen]; exact init_chunk16_noConst (by omega)
                  (fun k hk => (val_encodeLE_w128_chunk hk).symm))
            symBufsMatch_nil
        have hArgs0 : kyberDecB243Args envCtx ab i =
            ([.val (.int .w64 pShV), .val (.int .w64 rHat16V), .val (.int .w64 411#64), .ptr 0 14560,
              .val (.int .w64 18426#64), .val (.int .w64 1017#64), .val (.int .w64 zPtrV),
              .val (.int .w64 55004#64), .ptr 0 34864,
              .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
              .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
              .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
              .val (.int .w64 (BitVec.ofNat 64 i.val)),
              .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
              .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)].map
                (SymVal.eval bases0)) := rfl
        rw [hArgs0]
        refine bufReaches_runBrChain 1 (symBases_agree [sb0]) hSymEmpty0 hAlloca0 hRun1 hM0 ?_
        intro m1 hM1
        rcases symBufsMatch_cons_elim hM1 with ⟨c1, mR1, rfl, hMC1, hMR1⟩
        rw [symBufsMatch_nil_elim hMR1]
        rcases hMC1 with ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16, hSC8, hSCh⟩
        have hBase1 : sb1.base = ab 0 := (runBrChain_preserves_bases 1 hRun1 (symBases_agree [sb0])) 0 sb1 rfl
        have hChOr0 : ∀ sb, ([sb0] : List SymBuf)[0]? = some sb → sb.chunk16 = some fInit ∨ sb.chunk16 = none := by
          intro sb h; cases h; exact Or.inl rfl
        have hEndCh1 : sb1.chunk16 = some fInit :=
          chunk16_eq_some_of_or_none ((runBrChain_preserves_chunk16_or_none 1 hRun1 hChOr0) sb1 rfl) hChS1
        have hMRec1 : sb1.Matches (.init sb1.base sb1.dq stack1) :=
          ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16, hSC8, hSCh⟩
        have hZeroOr : (0#64 ||| pShV) = pShV := BitVec.zero_or
        refine BufReaches.done _ _ _ _ ⟨stack1, by simp [SymVal.eval, bases0, symBases, sb0, hZeroOr],
          by rw [hBase1, hDq1], ⟨by rw [hSL1, hL1], ?_⟩⟩
        intro idx hLt hOut
        refine stack_getElem?_eq_of_chunk16 hMRec1 hEndCh1
          (fun k hk => (val_encodeLE_w128_chunk (by rw [hLen, ← hL1]; exact hk)).symm)
          (by rw [hL1]) (by rw [hL1]; exact hLt) ?_
        refine lookupNat_none_of_all sb1.cache16 (16 * (idx / 16)) ?_
        rw [List.all_eq_true]
        intro p hp
        have hP := List.all_eq_true.mp hWr1 p hp
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
        simp only [Bool.not_eq_true']
        exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
  · intro stack1 ⟨hLen1, hPres1⟩
    have hCsts1 : stackHasDecCbd2Csts stack1 :=
      stackHasDecCbd2Csts_of_pres hCsts fun j ha hb => hPres1 j (by omega) (by omega)
    have hShI1 : (stack1.drop (30576 + 128 * i.val)).take 128 = shI := by
      have hEq := list_slice_eq_of_getElem? (xs := stack1) (ys := stack) (off := 30576 + 128 * i.val) (len := 128)
        fun j ha hb => hPres1 j (by omega) (by omega)
      rw [hEq]; exact hShI
    have hLo1 : (stack1.drop (30576 + 128 * i.val)).take 64 = shI.take 64 := by
      have hSl := slice_of_slice (bs := stack1) (o1 := 30576 + 128 * i.val) (l1 := 128) (o2 := 0) (l2 := 64) (by omega)
      rw [hShI1] at hSl; simpa using hSl.symm
    refine b244_iter_wp (i := i) (half := false) (sh64 := shI.take 64) hLen1 hCsts1
      (by rw [List.length_take, hShIL]; omega) (by simpa using hLo1) ?_
    intro stack2 hLen2 hOutLo hPres2
    simp only [Bool.false_eq_true, ↓reduceIte] at hOutLo hPres2 ⊢
    have hCsts2 : stackHasDecCbd2Csts stack2 :=
      stackHasDecCbd2Csts_of_pres hCsts1 fun j ha hb => hPres2 j (by omega) (by omega) (by omega) (by omega)
    have hHi2 : (stack2.drop (30576 + 128 * i.val + 64)).take 64 = shI.drop 64 := by
      have hEq := list_slice_eq_of_getElem? (xs := stack2) (ys := stack1) (off := 30576 + 128 * i.val + 64) (len := 64)
        fun j ha hb => hPres2 j (by omega) (by omega) (by omega) (by omega)
      rw [hEq]
      have hSl := slice_of_slice (bs := stack1) (o1 := 30576 + 128 * i.val) (l1 := 128) (o2 := 64) (l2 := 64) (by omega)
      rw [hShI1] at hSl
      have hTk : (shI.drop 64).take 64 = shI.drop 64 :=
        List.take_of_length_le (by rw [List.length_drop, hShIL])
      rw [hTk] at hSl; exact hSl.symm
    refine b244_iter_wp (i := i) (half := true) (sh64 := shI.drop 64) hLen2 hCsts2
      (by rw [List.length_drop, hShIL]) (by simpa using hHi2) ?_
    intro stack3 hLen3 hOutHi hPres3
    simp only [↓reduceIte] at hOutHi hPres3 ⊢
    refine hCont stack3 hLen3 ?_ ?_
    · intro k
      have hFull := Decaps768ReencNoiseCbdPure.hwCbd2Full_eq_polyVec128 shI k
      rw [← hFull]
      by_cases hk16 : k.val < 16
      · simp only [hk16, ↓reduceDIte]
        rw [← hOutLo ⟨k.val, hk16⟩]
        exact list_slice_eq_of_getElem? fun j ha hb => hPres3 j (by omega) (by omega) (by omega) (by omega)
      · simp only [hk16, ↓reduceDIte]
        have hOff : 14560 + 16 * k.val = 14816 + 16 * (k.val - 16) := by omega
        rw [hOff]; exact hOutHi ⟨k.val - 16, by omega⟩
    · intro idx hLt h1 h2 h3
      rw [hPres3 idx hLt h1 (by omega) h3, hPres2 idx hLt h1 (by omega) h3, hPres1 idx hLt h2]

/-! ### Part 6c: `b250..b262` → `b263` (FwdNTT Stages 1..5 on `r[i]`, 3 clean cuts) -/

private def kyberDecB255SymArgs (s2 : Vec32) (pSh rHat16 zPtr iv i1v : BitVec 64) : List SymVal :=
  let s3 := Decaps768ReencNoiseNttPure.hwFwdStage3 s2
  [ .val (.int .w64 0#64),
    .val (.int .w64 pSh),
    .val (.int .w64 rHat16),
    .val (.int .w64 44629#64),
    .val (.int .w64 411#64),
    .ptr 0 14560,
    .val (.int .w64 18426#64),
    .val (.int .w64 1017#64),
    .val (.int .w64 zPtr),
    .val (.int .w64 55004#64),
    .ptr 0 34864,
    .val (.v128 (simdMul8h s2.v21 (dup8x16 28191#16))),
    .val (.v128 (simdSqdmulh8h (simdMul8h s2.v15 (dup8x16 53134#16)) (dup8x16 3329#16))),
    .val (.v128 (simdMul8h s2.v20 (dup8x16 28191#16))),
    .val (.int .w64 37463#64),
    .val (.int .w64 24313#64),
    .val (.int .w64 732#64),
    .val (.int .w64 608#64),
    .val (.v128 s2.v17),
    .val (.int .w64 8800#64),
    .val (.int .w64 8859#64),
    .val (.v128 (Decaps768InvNttPure.hwMontMulTwisted8h s2.v12 5)),
    .val (.v128 (simdSqdmulh8h s2.v15 (dup8x16 1422#16))),
    .val (.v128 (dup8x16 287#16)),
    .val (.v128 s2.v8),
    .val (.v128 s3.v4),
    .val (.v128 s2.v29),
    .val (.v128 s2.v19),
    .val (.v128 (simdSqdmulh8h s2.v14 (dup8x16 1422#16))),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s2.v13 (dup8x16 1422#16)) 1)),
    .val (.v128 s2.v23),
    .val (.v128 s3.v6),
    .val (.v128 s3.v7),
    .val (.v128 (dup8x16 28191#16)),
    .val (.v128 s3.v3),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s2.v13 (dup8x16 53134#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 s3.v0),
    .val (.v128 s3.v2),
    .val (.v128 s2.v22),
    .val (.v128 s2.v21),
    .val (.v128 (simdSqdmulh8h (simdMul8h s2.v14 (dup8x16 53134#16)) (dup8x16 3329#16))),
    .val (.v128 (simdSqdmulh8h s2.v20 (dup8x16 287#16))),
    .val (.v128 s3.v1),
    .val (.int .w64 26675#64),
    .val (.int .w64 63965#64),
    .val (.int .w64 49373#64),
    .val (.v128 s3.v5),
    .val (.v128 s2.v16),
    .val (.v128 s2.v28),
    .val (.int .w64 62209#64),
    .val (.int .w64 20159#64),
    .val (.int .w64 iv),
    .val (.int .w64 i1v),
    .val (.int .w64 64434#64),
    .val (.int .w64 63934#64),
    .val (.int .w64 21438#64),
    .val (.int .w64 39294#64),
    .val (.int .w64 64855#64),
    .val (.int .w64 63994#64) ]

private def kyberDecB260SymArgs (s4 : Vec32) (pSh rHat16 zPtr i1v : BitVec 64) (i : Fin 4) : List SymVal :=
  let s5 := Decaps768ReencNoiseNttPure.hwFwdStage5 s4
  [ .val (.int .w64 0#64),
    .val (.int .w64 pSh),
    .val (.int .w64 rHat16),
    .val (.int .w64 64707#64),
    .val (.int .w64 411#64),
    .ptr 0 14560,
    .val (.int .w64 18426#64),
    .val (.int .w64 1017#64),
    .val (.int .w64 zPtr),
    .val (.int .w64 55004#64),
    .ptr 0 34864,
    .val (.v128 s5.v1),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s4.v5 (dup8x16 39176#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (simdMul8h s4.v7 (dup8x16 36479#16))),
    .val (.int .w64 37463#64),
    .val (.int .w64 24313#64),
    .val (.int .w64 732#64),
    .val (.int .w64 608#64),
    .val (.int .w64 8800#64),
    .val (.int .w64 8859#64),
    .val (.v128 (dup8x16 5571#16)),
    .val (.v128 s4.v17),
    .val (.v128 s4.v2),
    .val (.v128 s4.v7),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s4.v3 (dup8x16 64211#16)) 1)),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 s5.v0),
    .val (.v128 (dup8x16 383#16)),
    .val (.v128 s4.v4),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s4.v5 (dup8x16 264#16)) 1)),
    .val (.v128 s4.v6),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s4.v3 (dup8x16 17363#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 339223122199005581086834919937817182003#128),
    .val (.int .w64 26675#64),
    .val (.int .w64 63965#64),
    .val (.int .w64 49373#64),
    .val (.int .w64 62209#64),
    .val (.int .w64 20159#64),
    .ptr 0 (26448 + 512 * i.val),
    .val (.int .w64 i1v),
    .val (.int .w64 64434#64),
    .val (.int .w64 63934#64),
    .val (.int .w64 21438#64),
    .val (.int .w64 39294#64),
    .val (.int .w64 64855#64),
    .val (.int .w64 63994#64) ]

private def kyberDecB263Args (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (i : Fin 4) (c : Nat) : List Val :=
  [ .int .w64 (BitVec.ofNat 64 (4 * c)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val + 32 * c)),
    .int .w64 411#64,
    .int .w64 (ab 0 + 14560#64),
    .int .w64 18426#64,
    .int .w64 1017#64,
    .int .w64 (envCtx.symAddr 6),
    .int .w64 55004#64,
    .int .w64 (ab 0 + 34864#64),
    .int .w64 37463#64,
    .int .w64 24313#64,
    .int .w64 732#64,
    .int .w64 608#64,
    .int .w64 8800#64,
    .int .w64 8859#64,
    .v128 (word128OfBytesLE cst16_off2120Atom.bytes 0),
    .v128 (dup8x16 3329#16),
    .int .w64 26675#64,
    .int .w64 63965#64,
    .int .w64 49373#64,
    .int .w64 62209#64,
    .int .w64 20159#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)),
    .int .w64 (BitVec.ofNat 64 (i.val + 1)),
    .int .w64 64434#64,
    .int .w64 63934#64,
    .int .w64 21438#64,
    .int .w64 39294#64,
    .int .w64 64855#64,
    .int .w64 63994#64 ]

private def kyberDecB252SymArgs (s1 : Vec32) (pSh rHat16 zPtr iv i1v : BitVec 64) : List SymVal :=
  let s2 := Decaps768ReencNoiseNttPure.hwFwdStage2 s1
  [ .val (.int .w64 0#64),
    .val (.int .w64 pSh),
    .val (.int .w64 rHat16),
    .val (.int .w64 787#64),
    .val (.int .w64 411#64),
    .ptr 0 14560,
    .val (.int .w64 18426#64),
    .val (.int .w64 1017#64),
    .val (.int .w64 zPtr),
    .val (.int .w64 55004#64),
    .ptr 0 34864,
    .val (.v128 (simdSshr8h (simdSqdmulh8h s1.v11 (dup8x16 65177#16)) 1)),
    .val (.v128 (dup8x16 14745#16)),
    .val (.v128 s1.v15),
    .val (.int .w64 37463#64),
    .val (.int .w64 24313#64),
    .val (.int .w64 732#64),
    .val (.int .w64 608#64),
    .val (.v128 s1.v27),
    .val (.int .w64 8800#64),
    .val (.int .w64 8859#64),
    .val (.v128 (simdSshr8h (simdSqdmulh8h s1.v10 (dup8x16 65177#16)) 1)),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v10 (dup8x16 14745#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (simdSqdmulh8h s1.v13 (dup8x16 65177#16))),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s1.v11 (dup8x16 14745#16)) (dup8x16 3329#16)) 1)),
    .val (.v128 (simdSqdmulh8h s1.v12 (dup8x16 65177#16))),
    .val (.v128 s1.v30),
    .val (.v128 s1.v28),
    .val (.v128 s1.v4),
    .val (.v128 (simdMul8h s1.v13 (dup8x16 14745#16))),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (simdMul8h s1.v12 (dup8x16 14745#16))),
    .val (.v128 s1.v26),
    .val (.v128 s1.v1),
    .val (.v128 (dup8x16 65177#16)),
    .val (.v128 s1.v3),
    .val (.v128 s1.v25),
    .val (.v128 (Decaps768InvNttPure.hwMontMulTwisted8h s1.v9 2)),
    .val (.v128 s1.v31),
    .val (.v128 s1.v14),
    .val (.v128 s1.v2),
    .val (.v128 s2.v8),
    .val (.v128 s1.v29),
    .val (.int .w64 26675#64),
    .val (.int .w64 63965#64),
    .val (.int .w64 49373#64),
    .val (.v128 s2.v0),
    .val (.v128 s1.v24),
    .val (.v128 s1.v5),
    .val (.int .w64 62209#64),
    .val (.int .w64 20159#64),
    .val (.int .w64 iv),
    .val (.int .w64 i1v),
    .val (.int .w64 64434#64),
    .val (.int .w64 63934#64),
    .val (.int .w64 21438#64),
    .val (.int .w64 39294#64),
    .val (.int .w64 64855#64),
    .val (.int .w64 63994#64) ]

private def hwMontZetaVecRaw (k : Nat) : BitVec 128 :=
  match k with
  | 7 => 1048859969757069804220670949892686026#128
  | 8 => 339399662985994394816258201186809020245#128
  | 11 => 945012447998944081030505509309251766#128
  | 23 => 339612550405598552548798040340005060478#128
  | 30 => 339223122199005581086834919937817182003#128
  | k => dup8x16 (Decaps768InvNttPure.hwMontZeta k)

private theorem hwMontZetaVecRaw_eq (k : Nat) :
    hwMontZetaVecRaw k = dup8x16 (Decaps768InvNttPure.hwMontZeta k) := by
  unfold hwMontZetaVecRaw
  split <;> rfl

private def hwMontMulTwistedRaw8h (d : BitVec 128) (k : Nat) : BitVec 128 :=
  simdSub8h
    (simdSshr8h (simdSqdmulh8h d (hwMontZetaVecRaw k)) 1)
    (simdSshr8h (simdSqdmulh8h (simdMul8h d (dup8x16 (Decaps768InvNttPure.hwMontZetaTw k))) (dup8x16 3329#16)) 1)

private theorem hwMontMulTwistedRaw8h_eq (d : BitVec 128) (k : Nat) :
    hwMontMulTwistedRaw8h d k = Decaps768InvNttPure.hwMontMulTwisted8h d k := by
  unfold hwMontMulTwistedRaw8h Decaps768InvNttPure.hwMontMulTwisted8h
  rw [hwMontZetaVecRaw_eq]

private def hwFwdStage3Raw (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v4 4) s.v0) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v5 4) s.v1)
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v6 4) s.v2) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v7 4) s.v3)
    (simdSub8h s.v0 (Decaps768InvNttPure.hwMontMulTwisted8h s.v4 4)) (simdSub8h s.v1 (Decaps768InvNttPure.hwMontMulTwisted8h s.v5 4))
    (simdSub8h s.v2 (Decaps768InvNttPure.hwMontMulTwisted8h s.v6 4)) (simdSub8h s.v3 (Decaps768InvNttPure.hwMontMulTwisted8h s.v7 4))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v12 5) s.v8) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v13 5) s.v9)
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v14 5) s.v10) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v15 5) s.v11)
    (simdSub8h s.v8 (Decaps768InvNttPure.hwMontMulTwisted8h s.v12 5)) (simdSub8h s.v9 (Decaps768InvNttPure.hwMontMulTwisted8h s.v13 5))
    (simdSub8h s.v10 (Decaps768InvNttPure.hwMontMulTwisted8h s.v14 5)) (simdSub8h s.v11 (Decaps768InvNttPure.hwMontMulTwisted8h s.v15 5))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v20 6) s.v16) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v21 6) s.v17)
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v22 6) s.v18) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v23 6) s.v19)
    (simdSub8h s.v16 (Decaps768InvNttPure.hwMontMulTwisted8h s.v20 6)) (simdSub8h s.v17 (Decaps768InvNttPure.hwMontMulTwisted8h s.v21 6))
    (simdSub8h s.v18 (Decaps768InvNttPure.hwMontMulTwisted8h s.v22 6)) (simdSub8h s.v19 (Decaps768InvNttPure.hwMontMulTwisted8h s.v23 6))
    (simdAdd8h (hwMontMulTwistedRaw8h s.v28 7) s.v24) (simdAdd8h (hwMontMulTwistedRaw8h s.v29 7) s.v25)
    (simdAdd8h (hwMontMulTwistedRaw8h s.v30 7) s.v26) (simdAdd8h (hwMontMulTwistedRaw8h s.v31 7) s.v27)
    (simdSub8h s.v24 (hwMontMulTwistedRaw8h s.v28 7)) (simdSub8h s.v25 (hwMontMulTwistedRaw8h s.v29 7))
    (simdSub8h s.v26 (hwMontMulTwistedRaw8h s.v30 7)) (simdSub8h s.v27 (hwMontMulTwistedRaw8h s.v31 7))

private def hwFwdStage4Raw (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (hwMontMulTwistedRaw8h s.v2 8) s.v0) (simdAdd8h (hwMontMulTwistedRaw8h s.v3 8) s.v1)
    (simdSub8h s.v0 (hwMontMulTwistedRaw8h s.v2 8)) (simdSub8h s.v1 (hwMontMulTwistedRaw8h s.v3 8))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v6 9) s.v4) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v7 9) s.v5)
    (simdSub8h s.v4 (Decaps768InvNttPure.hwMontMulTwisted8h s.v6 9)) (simdSub8h s.v5 (Decaps768InvNttPure.hwMontMulTwisted8h s.v7 9))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v10 10) s.v8) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v11 10) s.v9)
    (simdSub8h s.v8 (Decaps768InvNttPure.hwMontMulTwisted8h s.v10 10)) (simdSub8h s.v9 (Decaps768InvNttPure.hwMontMulTwisted8h s.v11 10))
    (simdAdd8h (hwMontMulTwistedRaw8h s.v14 11) s.v12) (simdAdd8h (hwMontMulTwistedRaw8h s.v15 11) s.v13)
    (simdSub8h s.v12 (hwMontMulTwistedRaw8h s.v14 11)) (simdSub8h s.v13 (hwMontMulTwistedRaw8h s.v15 11))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v18 12) s.v16) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v19 12) s.v17)
    (simdSub8h s.v16 (Decaps768InvNttPure.hwMontMulTwisted8h s.v18 12)) (simdSub8h s.v17 (Decaps768InvNttPure.hwMontMulTwisted8h s.v19 12))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v22 13) s.v20) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v23 13) s.v21)
    (simdSub8h s.v20 (Decaps768InvNttPure.hwMontMulTwisted8h s.v22 13)) (simdSub8h s.v21 (Decaps768InvNttPure.hwMontMulTwisted8h s.v23 13))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v26 14) s.v24) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v27 14) s.v25)
    (simdSub8h s.v24 (Decaps768InvNttPure.hwMontMulTwisted8h s.v26 14)) (simdSub8h s.v25 (Decaps768InvNttPure.hwMontMulTwisted8h s.v27 14))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v30 15) s.v28) (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v31 15) s.v29)
    (simdSub8h s.v28 (Decaps768InvNttPure.hwMontMulTwisted8h s.v30 15)) (simdSub8h s.v29 (Decaps768InvNttPure.hwMontMulTwisted8h s.v31 15))

private def hwFwdStage5Raw (s : Vec32) : Vec32 :=
  Vec32.mk
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v1 16) s.v0) (simdSub8h s.v0 (Decaps768InvNttPure.hwMontMulTwisted8h s.v1 16))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v3 17) s.v2) (simdSub8h s.v2 (Decaps768InvNttPure.hwMontMulTwisted8h s.v3 17))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v5 18) s.v4) (simdSub8h s.v4 (Decaps768InvNttPure.hwMontMulTwisted8h s.v5 18))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v7 19) s.v6) (simdSub8h s.v6 (Decaps768InvNttPure.hwMontMulTwisted8h s.v7 19))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v9 20) s.v8) (simdSub8h s.v8 (Decaps768InvNttPure.hwMontMulTwisted8h s.v9 20))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v11 21) s.v10) (simdSub8h s.v10 (Decaps768InvNttPure.hwMontMulTwisted8h s.v11 21))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v13 22) s.v12) (simdSub8h s.v12 (Decaps768InvNttPure.hwMontMulTwisted8h s.v13 22))
    (simdAdd8h (hwMontMulTwistedRaw8h s.v15 23) s.v14) (simdSub8h s.v14 (hwMontMulTwistedRaw8h s.v15 23))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v17 24) s.v16) (simdSub8h s.v16 (Decaps768InvNttPure.hwMontMulTwisted8h s.v17 24))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v19 25) s.v18) (simdSub8h s.v18 (Decaps768InvNttPure.hwMontMulTwisted8h s.v19 25))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v21 26) s.v20) (simdSub8h s.v20 (Decaps768InvNttPure.hwMontMulTwisted8h s.v21 26))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v23 27) s.v22) (simdSub8h s.v22 (Decaps768InvNttPure.hwMontMulTwisted8h s.v23 27))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v25 28) s.v24) (simdSub8h s.v24 (Decaps768InvNttPure.hwMontMulTwisted8h s.v25 28))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v27 29) s.v26) (simdSub8h s.v26 (Decaps768InvNttPure.hwMontMulTwisted8h s.v27 29))
    (simdAdd8h (hwMontMulTwistedRaw8h s.v29 30) s.v28) (simdSub8h s.v28 (hwMontMulTwistedRaw8h s.v29 30))
    (simdAdd8h (Decaps768InvNttPure.hwMontMulTwisted8h s.v31 31) s.v30) (simdSub8h s.v30 (Decaps768InvNttPure.hwMontMulTwisted8h s.v31 31))

private theorem hwFwdStage3Raw_eq (s : Vec32) :
    hwFwdStage3Raw s = Decaps768ReencNoiseNttPure.hwFwdStage3 s := by
  simp only [hwFwdStage3Raw, Decaps768ReencNoiseNttPure.hwFwdStage3, hwMontMulTwistedRaw8h_eq]

private theorem hwFwdStage4Raw_eq (s : Vec32) :
    hwFwdStage4Raw s = Decaps768ReencNoiseNttPure.hwFwdStage4 s := by
  simp only [hwFwdStage4Raw, Decaps768ReencNoiseNttPure.hwFwdStage4, hwMontMulTwistedRaw8h_eq]

private theorem hwFwdStage5Raw_eq (s : Vec32) :
    hwFwdStage5Raw s = Decaps768ReencNoiseNttPure.hwFwdStage5 s := by
  simp only [hwFwdStage5Raw, Decaps768ReencNoiseNttPure.hwFwdStage5, hwMontMulTwistedRaw8h_eq]

private def fChunk1Of (s0 : Vec32) (fRest : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
  if Nat.ble 910 k && Nat.ble k 941 then
    match k - 910 with
    | 0 => s0.v0   | 1 => s0.v1   | 2 => s0.v2   | 3 => s0.v3
    | 4 => s0.v4   | 5 => s0.v5   | 6 => s0.v6   | 7 => s0.v7
    | 8 => s0.v8   | 9 => s0.v9   | 10 => s0.v10 | 11 => s0.v11
    | 12 => s0.v12 | 13 => s0.v13 | 14 => s0.v14 | 15 => s0.v15
    | 16 => s0.v16 | 17 => s0.v17 | 18 => s0.v18 | 19 => s0.v19
    | 20 => s0.v20 | 21 => s0.v21 | 22 => s0.v22 | 23 => s0.v23
    | 24 => s0.v24 | 25 => s0.v25 | 26 => s0.v26 | 27 => s0.v27
    | 28 => s0.v28 | 29 => s0.v29 | 30 => s0.v30 | _ => s0.v31
  else fRest k

private def fChunk1bOf (s1 : Vec32) (fRest : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
  match k with
  | 121 => s1.v7 | 123 => s1.v19 | 125 => s1.v20 | 127 => s1.v22 | 128 => s1.v21
  | 129 => s1.v23 | 133 => s1.v18 | 135 => s1.v17 | 136 => s1.v6 | 137 => s1.v16
  | _ => fRest k

private def fChunk2Of (s2 : Vec32) (fRest : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
  match k with
  | 121 => s2.v18 | 123 => s2.v31 | 124 => s2.v9 | 125 => s2.v30 | 126 => s2.v11
  | 131 => s2.v10 | 133 => s2.v27 | 135 => s2.v26 | 136 => s2.v24 | 137 => s2.v25
  | _ => fRest k

private def fChunk3Of (i : Fin 4) (s4 : Vec32) (roV : BitVec 128) (fRest : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
  if Nat.beq k 25 then roV
  else if Nat.ble (1653 + 32 * i.val) k && Nat.ble k (1653 + 32 * i.val + 31) then
    match k - (1653 + 32 * i.val) with
    | 0 => s4.v0   | 1 => s4.v1   | 2 => s4.v2   | 3 => s4.v3
    | 4 => s4.v4   | 5 => s4.v5   | 6 => s4.v6   | 7 => s4.v7
    | 8 => s4.v8   | 9 => s4.v9   | 10 => s4.v10 | 11 => s4.v11
    | 12 => s4.v12 | 13 => s4.v13 | 14 => s4.v14 | 15 => s4.v15
    | 16 => s4.v16 | 17 => s4.v17 | 18 => s4.v18 | 19 => s4.v19
    | 20 => s4.v20 | 21 => s4.v21 | 22 => s4.v22 | 23 => s4.v23
    | 24 => s4.v24 | 25 => s4.v25 | 26 => s4.v26 | 27 => s4.v27
    | 28 => s4.v28 | 29 => s4.v29 | 30 => s4.v30 | _ => s4.v31
  else fRest k

private theorem b250_cut1a_sim (ab0 : BitVec 64)
    (s0 : Vec32) (fRest : Nat → BitVec 128)
    (pSh rHat16 zPtr iv i1v : BitVec 64) :
    let sb0 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk1Of s0 fRest) }
    let s1 := Decaps768ReencNoiseNttPure.hwFwdStage1 s0
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 2 250
      [.val (.int .w64 pSh), .val (.int .w64 rHat16), .val (.int .w64 411#64), .ptr 0 14560,
       .val (.int .w64 18426#64), .val (.int .w64 1017#64), .val (.int .w64 zPtr),
       .val (.int .w64 55004#64), .ptr 0 34864,
       .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
       .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
       .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
       .val (.int .w64 iv), .val (.int .w64 i1v),
       .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
       .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)]
      [sb0]).bind (fun (b1, a1, bs1) =>
    match bs1 with
    | [sb1] =>
        let wrOk := sb1.cache16.all fun p => Nat.ble 1920 p.1 && Nat.ble p.1 2207
        let liveSc := [1936, 1968, 2000, 2032, 2048, 2064, 2128, 2160, 2176, 2192].map
          (lookupNat sb1.cache16)
        some (b1, a1, sb1.len, sb1.dq, sb1.chunk16.isSome, wrOk, liveSc)
    | _ => none) =
    some (252, kyberDecB252SymArgs s1 pSh rHat16 zPtr iv i1v, 34800, .full, true, true,
      [some s1.v7, some s1.v19, some s1.v20, some s1.v22, some s1.v21,
       some s1.v23, some s1.v18, some s1.v17, some s1.v6, some s1.v16]) := by
  set_option maxRecDepth 8192 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b252_cut1b_sim (ab0 : BitVec 64)
    (s1 : Vec32) (fRest : Nat → BitVec 128)
    (pSh rHat16 zPtr iv i1v : BitVec 64) :
    let sb0 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk1bOf s1 fRest) }
    let s2 := Decaps768ReencNoiseNttPure.hwFwdStage2 s1
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 252
      (kyberDecB252SymArgs s1 pSh rHat16 zPtr iv i1v) [sb0]).bind (fun (b1, a1, bs1) =>
    match bs1 with
    | [sb1] =>
        let wrOk := sb1.cache16.all fun p => Nat.ble 1920 p.1 && Nat.ble p.1 2207
        let liveSc := [1936, 1968, 1984, 2000, 2016, 2096, 2128, 2160, 2176, 2192].map
          (lookupNat sb1.cache16)
        some (b1, a1, sb1.len, sb1.dq, sb1.chunk16.isSome, wrOk, liveSc)
    | _ => none) =
    some (255, kyberDecB255SymArgs s2 pSh rHat16 zPtr iv i1v, 34800, .full, true, true,
      [some s2.v18, some s2.v31, some s2.v9, some s2.v30, some s2.v11,
       some s2.v10, some s2.v27, some s2.v26, some s2.v24, some s2.v25]) := by
  simp only [runBrChain_eq_FE]; rfl

private def kyberDecB258SymArgs (s2 s3 : Vec32) (pSh rHat16 zPtr i1v : BitVec 64) (i : Fin 4) : List SymVal :=
  [ .val (.int .w64 0#64),
    .val (.int .w64 pSh),
    .val (.int .w64 rHat16),
    .val (.int .w64 54334#64),
    .val (.int .w64 411#64),
    .ptr 0 14560,
    .val (.int .w64 18426#64),
    .val (.int .w64 1017#64),
    .val (.int .w64 zPtr),
    .val (.int .w64 55004#64),
    .ptr 0 34864,
    .val (.v128 (simdSshr8h (simdSqdmulh8h s3.v18 (dup8x16 962#16)) 1)),
    .val (.v128 s3.v30),
    .val (.int .w64 37463#64),
    .val (.int .w64 24313#64),
    .val (.int .w64 732#64),
    .val (.int .w64 608#64),
    .val (.v128 (dup8x16 64334#16)),
    .val (.int .w64 8800#64),
    .val (.int .w64 8859#64),
    .val (.v128 s3.v26),
    .val (.v128 s3.v13),
    .val (.v128 (hwMontMulTwistedRaw8h s2.v31 7)),
    .val (.v128 (Decaps768InvNttPure.hwMontMulTwisted8h s3.v19 12)),
    .val (.v128 s2.v27),
    .val (.v128 (hwMontMulTwistedRaw8h s3.v14 11)),
    .val (.v128 (dup8x16 3329#16)),
    .val (.v128 (hwMontMulTwistedRaw8h s3.v15 11)),
    .val (.v128 s3.v22),
    .val (.v128 (simdMul8h s3.v23 (dup8x16 1358#16))),
    .val (.v128 (hwMontMulTwistedRaw8h s2.v29 7)),
    .val (.v128 (hwMontMulTwistedRaw8h s2.v28 7)),
    .val (.v128 (simdMul8h s3.v22 (dup8x16 1358#16))),
    .val (.v128 s3.v23),
    .val (.v128 s3.v12),
    .val (.v128 (simdSshr8h (simdSqdmulh8h (simdMul8h s3.v18 (dup8x16 10690#16)) (dup8x16 3329#16)) 1)),
    .val (.int .w64 26675#64),
    .val (.int .w64 63965#64),
    .val (.int .w64 49373#64),
    .val (.v128 s3.v17),
    .val (.int .w64 62209#64),
    .val (.int .w64 20159#64),
    .ptr 0 (26448 + 512 * i.val),
    .val (.int .w64 i1v),
    .val (.int .w64 64434#64),
    .val (.int .w64 63934#64),
    .val (.int .w64 21438#64),
    .val (.int .w64 39294#64),
    .val (.int .w64 64855#64),
    .val (.int .w64 63994#64) ]

private def fChunk2bOf (i : Fin 4) (s2 s3 s4Lo : Vec32) (fRest : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
  if Nat.beq k 129 then s3.v21
  else if Nat.beq k 131 then s3.v20
  else if Nat.beq k 136 then s2.v24
  else if Nat.beq k 137 then s2.v25
  else if Nat.ble (1653 + 32 * i.val) k && Nat.ble k (1653 + 32 * i.val + 17) then
    match k - (1653 + 32 * i.val) with
    | 0 => s4Lo.v0 | 1 => s4Lo.v1 | 2 => s4Lo.v2 | 3 => s4Lo.v3
    | 4 => s4Lo.v4 | 5 => s4Lo.v5 | 6 => s4Lo.v6 | 7 => s4Lo.v7
    | 16 => s3.v16 | 17 => s3.v17
    | _ => fRest k
  else fRest k

private theorem b255_cut2a_sim_0 (ab0 : BitVec 64)
    (s2 : Vec32) (fRest : Nat → BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb1 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk2Of s2 fRest) }
    let s3 := hwFwdStage3Raw s2
    let s4 := hwFwdStage4Raw s3
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 255
      (kyberDecB255SymArgs s2 pSh rHat16 zPtr 0#64 i1v) [sb1]).bind (fun (b2, a2, bs2) =>
    match bs2 with
    | [sb2] =>
        let wrOk := sb2.cache16.all fun p =>
          (Nat.ble 2032 p.1 && Nat.ble p.1 2111) || (Nat.ble 26448 p.1 && Nat.ble p.1 26959)
        let outs := [2064, 2096, 26704, 26720].map (lookupNat sb2.cache16) ++
          (List.finRange 12).map fun k => lookupNat sb2.cache16 (26448 + 16 * k.val)
        some (b2, a2, sb2.len, sb2.dq, sb2.chunk16.isSome, wrOk, outs)
    | _ => none) =
    some (258, kyberDecB258SymArgs s2 s3 pSh rHat16 zPtr i1v ⟨0, by decide⟩, 34800, .full, true, true,
      [some s3.v21, some s3.v20, some s3.v16, some s3.v17] ++
      (List.finRange 12).map fun k => some (s4.get ⟨k.val, by omega⟩)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b255_cut2a_sim_1 (ab0 : BitVec 64)
    (s2 : Vec32) (fRest : Nat → BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb1 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk2Of s2 fRest) }
    let s3 := hwFwdStage3Raw s2
    let s4 := hwFwdStage4Raw s3
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 255
      (kyberDecB255SymArgs s2 pSh rHat16 zPtr 1#64 i1v) [sb1]).bind (fun (b2, a2, bs2) =>
    match bs2 with
    | [sb2] =>
        let wrOk := sb2.cache16.all fun p =>
          (Nat.ble 2032 p.1 && Nat.ble p.1 2111) || (Nat.ble 26960 p.1 && Nat.ble p.1 27471)
        let outs := [2064, 2096, 27216, 27232].map (lookupNat sb2.cache16) ++
          (List.finRange 12).map fun k => lookupNat sb2.cache16 (26960 + 16 * k.val)
        some (b2, a2, sb2.len, sb2.dq, sb2.chunk16.isSome, wrOk, outs)
    | _ => none) =
    some (258, kyberDecB258SymArgs s2 s3 pSh rHat16 zPtr i1v ⟨1, by decide⟩, 34800, .full, true, true,
      [some s3.v21, some s3.v20, some s3.v16, some s3.v17] ++
      (List.finRange 12).map fun k => some (s4.get ⟨k.val, by omega⟩)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b255_cut2a_sim_2 (ab0 : BitVec 64)
    (s2 : Vec32) (fRest : Nat → BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb1 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk2Of s2 fRest) }
    let s3 := hwFwdStage3Raw s2
    let s4 := hwFwdStage4Raw s3
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 255
      (kyberDecB255SymArgs s2 pSh rHat16 zPtr 2#64 i1v) [sb1]).bind (fun (b2, a2, bs2) =>
    match bs2 with
    | [sb2] =>
        let wrOk := sb2.cache16.all fun p =>
          (Nat.ble 2032 p.1 && Nat.ble p.1 2111) || (Nat.ble 27472 p.1 && Nat.ble p.1 27983)
        let outs := [2064, 2096, 27728, 27744].map (lookupNat sb2.cache16) ++
          (List.finRange 12).map fun k => lookupNat sb2.cache16 (27472 + 16 * k.val)
        some (b2, a2, sb2.len, sb2.dq, sb2.chunk16.isSome, wrOk, outs)
    | _ => none) =
    some (258, kyberDecB258SymArgs s2 s3 pSh rHat16 zPtr i1v ⟨2, by decide⟩, 34800, .full, true, true,
      [some s3.v21, some s3.v20, some s3.v16, some s3.v17] ++
      (List.finRange 12).map fun k => some (s4.get ⟨k.val, by omega⟩)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b255_cut2a_sim_3 (ab0 : BitVec 64)
    (s2 : Vec32) (fRest : Nat → BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb1 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk2Of s2 fRest) }
    let s3 := hwFwdStage3Raw s2
    let s4 := hwFwdStage4Raw s3
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 255
      (kyberDecB255SymArgs s2 pSh rHat16 zPtr 3#64 i1v) [sb1]).bind (fun (b2, a2, bs2) =>
    match bs2 with
    | [sb2] =>
        let wrOk := sb2.cache16.all fun p =>
          (Nat.ble 2032 p.1 && Nat.ble p.1 2111) || (Nat.ble 27984 p.1 && Nat.ble p.1 28495)
        let outs := [2064, 2096, 28240, 28256].map (lookupNat sb2.cache16) ++
          (List.finRange 12).map fun k => lookupNat sb2.cache16 (27984 + 16 * k.val)
        some (b2, a2, sb2.len, sb2.dq, sb2.chunk16.isSome, wrOk, outs)
    | _ => none) =
    some (258, kyberDecB258SymArgs s2 s3 pSh rHat16 zPtr i1v ⟨3, by decide⟩, 34800, .full, true, true,
      [some s3.v21, some s3.v20, some s3.v16, some s3.v17] ++
      (List.finRange 12).map fun k => some (s4.get ⟨k.val, by omega⟩)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b255_cut2a_sim (ab0 : BitVec 64) (i : Fin 4)
    (s2 : Vec32) (fRest : Nat → BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb1 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk2Of s2 fRest) }
    let s3 := hwFwdStage3Raw s2
    let s4 := hwFwdStage4Raw s3
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 255
      (kyberDecB255SymArgs s2 pSh rHat16 zPtr (BitVec.ofNat 64 i.val) i1v) [sb1]).bind (fun (b2, a2, bs2) =>
    match bs2 with
    | [sb2] =>
        let wrOk := sb2.cache16.all fun p =>
          (Nat.ble 2032 p.1 && Nat.ble p.1 2111) ||
          (Nat.ble (26448 + 512 * i.val) p.1 && Nat.ble p.1 (26448 + 512 * i.val + 511))
        let outs := [2064, 2096, 26448 + 512 * i.val + 256, 26448 + 512 * i.val + 272].map
            (lookupNat sb2.cache16) ++
          (List.finRange 12).map fun k => lookupNat sb2.cache16 (26448 + 512 * i.val + 16 * k.val)
        some (b2, a2, sb2.len, sb2.dq, sb2.chunk16.isSome, wrOk, outs)
    | _ => none) =
    some (258, kyberDecB258SymArgs s2 s3 pSh rHat16 zPtr i1v i, 34800, .full, true, true,
      [some s3.v21, some s3.v20, some s3.v16, some s3.v17] ++
      (List.finRange 12).map fun k => some (s4.get ⟨k.val, by omega⟩)) := by
  fin_cases i
  · exact b255_cut2a_sim_0 ab0 s2 fRest pSh rHat16 zPtr i1v
  · exact b255_cut2a_sim_1 ab0 s2 fRest pSh rHat16 zPtr i1v
  · exact b255_cut2a_sim_2 ab0 s2 fRest pSh rHat16 zPtr i1v
  · exact b255_cut2a_sim_3 ab0 s2 fRest pSh rHat16 zPtr i1v

private def s4MergedOf (s2 s3 s4Lo : Vec32) : Vec32 :=
  let s3Raw := hwFwdStage3Raw s2
  let s3M : Vec32 := { s3 with
    v24 := s3Raw.v24, v25 := s3Raw.v25, v27 := s3Raw.v27,
    v28 := s3Raw.v28, v29 := s3Raw.v29, v31 := s3Raw.v31 }
  let s4Raw := hwFwdStage4Raw s3M
  { s4Raw with
    v0 := s4Lo.v0, v1 := s4Lo.v1, v2 := s4Lo.v2, v3 := s4Lo.v3,
    v4 := s4Lo.v4, v5 := s4Lo.v5, v6 := s4Lo.v6, v7 := s4Lo.v7,
    v8 := s4Lo.v8, v9 := s4Lo.v9, v10 := s4Lo.v10, v11 := s4Lo.v11 }

private theorem b258_cut2b_sim_0 (ab0 : BitVec 64)
    (s2 s3 s4Lo : Vec32) (fRest : Nat → BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb2a : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk2bOf ⟨0, by decide⟩ s2 s3 s4Lo fRest) }
    let s4M := s4MergedOf s2 s3 s4Lo
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 2 258
      (kyberDecB258SymArgs s2 s3 pSh rHat16 zPtr i1v ⟨0, by decide⟩) [sb2a]).bind (fun (b2, a2, bs2) =>
    match bs2 with
    | [sb2] =>
        let wrOk := sb2.cache16.all fun p => Nat.ble 26640 p.1 && Nat.ble p.1 26959
        let rHatHi := (List.finRange 20).map fun k => lookupNat sb2.cache16 (26640 + 16 * k.val)
        some (b2, a2, sb2.len, sb2.dq, sb2.chunk16.isSome, wrOk, rHatHi)
    | _ => none) =
    some (260, kyberDecB260SymArgs s4M pSh rHat16 zPtr i1v ⟨0, by decide⟩, 34800, .full, true, true,
      (List.finRange 20).map fun k => some (s4M.get ⟨12 + k.val, by omega⟩)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b258_cut2b_sim_1 (ab0 : BitVec 64)
    (s2 s3 s4Lo : Vec32) (fRest : Nat → BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb2a : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk2bOf ⟨1, by decide⟩ s2 s3 s4Lo fRest) }
    let s4M := s4MergedOf s2 s3 s4Lo
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 2 258
      (kyberDecB258SymArgs s2 s3 pSh rHat16 zPtr i1v ⟨1, by decide⟩) [sb2a]).bind (fun (b2, a2, bs2) =>
    match bs2 with
    | [sb2] =>
        let wrOk := sb2.cache16.all fun p => Nat.ble 27152 p.1 && Nat.ble p.1 27471
        let rHatHi := (List.finRange 20).map fun k => lookupNat sb2.cache16 (27152 + 16 * k.val)
        some (b2, a2, sb2.len, sb2.dq, sb2.chunk16.isSome, wrOk, rHatHi)
    | _ => none) =
    some (260, kyberDecB260SymArgs s4M pSh rHat16 zPtr i1v ⟨1, by decide⟩, 34800, .full, true, true,
      (List.finRange 20).map fun k => some (s4M.get ⟨12 + k.val, by omega⟩)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b258_cut2b_sim_2 (ab0 : BitVec 64)
    (s2 s3 s4Lo : Vec32) (fRest : Nat → BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb2a : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk2bOf ⟨2, by decide⟩ s2 s3 s4Lo fRest) }
    let s4M := s4MergedOf s2 s3 s4Lo
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 2 258
      (kyberDecB258SymArgs s2 s3 pSh rHat16 zPtr i1v ⟨2, by decide⟩) [sb2a]).bind (fun (b2, a2, bs2) =>
    match bs2 with
    | [sb2] =>
        let wrOk := sb2.cache16.all fun p => Nat.ble 27664 p.1 && Nat.ble p.1 27983
        let rHatHi := (List.finRange 20).map fun k => lookupNat sb2.cache16 (27664 + 16 * k.val)
        some (b2, a2, sb2.len, sb2.dq, sb2.chunk16.isSome, wrOk, rHatHi)
    | _ => none) =
    some (260, kyberDecB260SymArgs s4M pSh rHat16 zPtr i1v ⟨2, by decide⟩, 34800, .full, true, true,
      (List.finRange 20).map fun k => some (s4M.get ⟨12 + k.val, by omega⟩)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b258_cut2b_sim_3 (ab0 : BitVec 64)
    (s2 s3 s4Lo : Vec32) (fRest : Nat → BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb2a : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk2bOf ⟨3, by decide⟩ s2 s3 s4Lo fRest) }
    let s4M := s4MergedOf s2 s3 s4Lo
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 2 258
      (kyberDecB258SymArgs s2 s3 pSh rHat16 zPtr i1v ⟨3, by decide⟩) [sb2a]).bind (fun (b2, a2, bs2) =>
    match bs2 with
    | [sb2] =>
        let wrOk := sb2.cache16.all fun p => Nat.ble 28176 p.1 && Nat.ble p.1 28495
        let rHatHi := (List.finRange 20).map fun k => lookupNat sb2.cache16 (28176 + 16 * k.val)
        some (b2, a2, sb2.len, sb2.dq, sb2.chunk16.isSome, wrOk, rHatHi)
    | _ => none) =
    some (260, kyberDecB260SymArgs s4M pSh rHat16 zPtr i1v ⟨3, by decide⟩, 34800, .full, true, true,
      (List.finRange 20).map fun k => some (s4M.get ⟨12 + k.val, by omega⟩)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b258_cut2b_sim (ab0 : BitVec 64) (i : Fin 4)
    (s2 s3 s4Lo : Vec32) (fRest : Nat → BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb2a : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk2bOf i s2 s3 s4Lo fRest) }
    let s4M := s4MergedOf s2 s3 s4Lo
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 2 258
      (kyberDecB258SymArgs s2 s3 pSh rHat16 zPtr i1v i) [sb2a]).bind (fun (b2, a2, bs2) =>
    match bs2 with
    | [sb2] =>
        let wrOk := sb2.cache16.all fun p =>
          Nat.ble (26448 + 512 * i.val + 192) p.1 && Nat.ble p.1 (26448 + 512 * i.val + 511)
        let rHatHi := (List.finRange 20).map fun k =>
          lookupNat sb2.cache16 (26448 + 512 * i.val + 192 + 16 * k.val)
        some (b2, a2, sb2.len, sb2.dq, sb2.chunk16.isSome, wrOk, rHatHi)
    | _ => none) =
    some (260, kyberDecB260SymArgs s4M pSh rHat16 zPtr i1v i, 34800, .full, true, true,
      (List.finRange 20).map fun k => some (s4M.get ⟨12 + k.val, by omega⟩)) := by
  fin_cases i
  · exact b258_cut2b_sim_0 ab0 s2 s3 s4Lo fRest pSh rHat16 zPtr i1v
  · exact b258_cut2b_sim_1 ab0 s2 s3 s4Lo fRest pSh rHat16 zPtr i1v
  · exact b258_cut2b_sim_2 ab0 s2 s3 s4Lo fRest pSh rHat16 zPtr i1v
  · exact b258_cut2b_sim_3 ab0 s2 s3 s4Lo fRest pSh rHat16 zPtr i1v

private def kyberDecB263OutSymArgs (roV : BitVec 128) (pSh rHat16 zPtr i1v : BitVec 64) (i : Fin 4) : List SymVal :=
  [.val (.int .w64 0#64), .val (.int .w64 pSh), .val (.int .w64 rHat16),
   .val (.int .w64 (0#64 ||| rHat16)),
   .val (.int .w64 411#64), .ptr 0 14560, .val (.int .w64 18426#64), .val (.int .w64 1017#64),
   .val (.int .w64 zPtr), .val (.int .w64 55004#64), .ptr 0 34864,
   .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
   .val (.int .w64 8800#64), .val (.int .w64 8859#64),
   .val (.v128 roV), .val (.v128 (dup8x16 3329#16)),
   .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
   .val (.int .w64 62209#64), .val (.int .w64 20159#64),
   .ptr 0 (26448 + 512 * i.val), .val (.int .w64 i1v),
   .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
   .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)]

private theorem b260_cut3_sim_0 (ab0 : BitVec 64)
    (s4 : Vec32) (roV : BitVec 128) (fRest : Nat → BitVec 128)
    (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb2 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk3Of ⟨0, by decide⟩ s4 roV fRest) }
    let s5 := hwFwdStage5Raw s4
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 260
      (kyberDecB260SymArgs s4 pSh rHat16 zPtr i1v ⟨0, by decide⟩) [sb2]).bind (fun (b3, a3, bs3) =>
    match bs3 with
    | [sb3] =>
        let wrOk := sb3.cache16.all fun p => Nat.ble 26448 p.1 && Nat.ble p.1 26959
        let rHatOuts := (List.finRange 32).map fun k => lookupNat sb3.cache16 (26448 + 16 * k.val)
        some (b3, a3, sb3.len, sb3.dq, sb3.chunk16.isSome, wrOk, rHatOuts)
    | _ => none) =
    some (263, kyberDecB263OutSymArgs roV pSh rHat16 zPtr i1v ⟨0, by decide⟩, 34800, .full, true, true,
      (List.finRange 32).map fun k => some (s5.get k)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b260_cut3_sim_1 (ab0 : BitVec 64)
    (s4 : Vec32) (roV : BitVec 128) (fRest : Nat → BitVec 128)
    (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb2 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk3Of ⟨1, by decide⟩ s4 roV fRest) }
    let s5 := hwFwdStage5Raw s4
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 260
      (kyberDecB260SymArgs s4 pSh rHat16 zPtr i1v ⟨1, by decide⟩) [sb2]).bind (fun (b3, a3, bs3) =>
    match bs3 with
    | [sb3] =>
        let wrOk := sb3.cache16.all fun p => Nat.ble 26960 p.1 && Nat.ble p.1 27471
        let rHatOuts := (List.finRange 32).map fun k => lookupNat sb3.cache16 (26960 + 16 * k.val)
        some (b3, a3, sb3.len, sb3.dq, sb3.chunk16.isSome, wrOk, rHatOuts)
    | _ => none) =
    some (263, kyberDecB263OutSymArgs roV pSh rHat16 zPtr i1v ⟨1, by decide⟩, 34800, .full, true, true,
      (List.finRange 32).map fun k => some (s5.get k)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b260_cut3_sim_2 (ab0 : BitVec 64)
    (s4 : Vec32) (roV : BitVec 128) (fRest : Nat → BitVec 128)
    (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb2 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk3Of ⟨2, by decide⟩ s4 roV fRest) }
    let s5 := hwFwdStage5Raw s4
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 260
      (kyberDecB260SymArgs s4 pSh rHat16 zPtr i1v ⟨2, by decide⟩) [sb2]).bind (fun (b3, a3, bs3) =>
    match bs3 with
    | [sb3] =>
        let wrOk := sb3.cache16.all fun p => Nat.ble 27472 p.1 && Nat.ble p.1 27983
        let rHatOuts := (List.finRange 32).map fun k => lookupNat sb3.cache16 (27472 + 16 * k.val)
        some (b3, a3, sb3.len, sb3.dq, sb3.chunk16.isSome, wrOk, rHatOuts)
    | _ => none) =
    some (263, kyberDecB263OutSymArgs roV pSh rHat16 zPtr i1v ⟨2, by decide⟩, 34800, .full, true, true,
      (List.finRange 32).map fun k => some (s5.get k)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b260_cut3_sim_3 (ab0 : BitVec 64)
    (s4 : Vec32) (roV : BitVec 128) (fRest : Nat → BitVec 128)
    (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb2 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk3Of ⟨3, by decide⟩ s4 roV fRest) }
    let s5 := hwFwdStage5Raw s4
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 260
      (kyberDecB260SymArgs s4 pSh rHat16 zPtr i1v ⟨3, by decide⟩) [sb2]).bind (fun (b3, a3, bs3) =>
    match bs3 with
    | [sb3] =>
        let wrOk := sb3.cache16.all fun p => Nat.ble 27984 p.1 && Nat.ble p.1 28495
        let rHatOuts := (List.finRange 32).map fun k => lookupNat sb3.cache16 (27984 + 16 * k.val)
        some (b3, a3, sb3.len, sb3.dq, sb3.chunk16.isSome, wrOk, rHatOuts)
    | _ => none) =
    some (263, kyberDecB263OutSymArgs roV pSh rHat16 zPtr i1v ⟨3, by decide⟩, 34800, .full, true, true,
      (List.finRange 32).map fun k => some (s5.get k)) := by
  set_option maxRecDepth 4096 in
  simp only [runBrChain_eq_FE]; rfl

private theorem b260_cut3_sim (ab0 : BitVec 64) (i : Fin 4)
    (s4 : Vec32) (roV : BitVec 128) (fRest : Nat → BitVec 128)
    (pSh rHat16 zPtr i1v : BitVec 64) :
    let sb2 : SymBuf := { base := ab0, len := 34800, chunk16 := some (fChunk3Of i s4 roV fRest) }
    let s5 := Decaps768ReencNoiseNttPure.hwFwdStage5 s4
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun s => if s == 0 then some (.ptr 0 0) else none) 3 260
      (kyberDecB260SymArgs s4 pSh rHat16 zPtr i1v i) [sb2]).bind (fun (b3, a3, bs3) =>
    match bs3 with
    | [sb3] =>
        let wrOk := sb3.cache16.all fun p =>
          Nat.ble (26448 + 512 * i.val) p.1 && Nat.ble p.1 (26448 + 512 * i.val + 511)
        let rHatOuts := (List.finRange 32).map fun k =>
          lookupNat sb3.cache16 (26448 + 512 * i.val + 16 * k.val)
        some (b3, a3, sb3.len, sb3.dq, sb3.chunk16.isSome, wrOk, rHatOuts)
    | _ => none) =
    some (263, kyberDecB263OutSymArgs roV pSh rHat16 zPtr i1v i, 34800, .full, true, true,
      (List.finRange 32).map fun k => some (s5.get k)) := by
  dsimp only
  rw [← hwFwdStage5Raw_eq]
  fin_cases i
  · exact b260_cut3_sim_0 ab0 s4 roV fRest pSh rHat16 zPtr i1v
  · exact b260_cut3_sim_1 ab0 s4 roV fRest pSh rHat16 zPtr i1v
  · exact b260_cut3_sim_2 ab0 s4 roV fRest pSh rHat16 zPtr i1v
  · exact b260_cut3_sim_3 ab0 s4 roV fRest pSh rHat16 zPtr i1v

private theorem vec32_get_ofFn (f : Fin 32 → BitVec 128) (j : Fin 32) :
    (Vec32.ofFn f).get j = f j := by
  fin_cases j <;> rfl

private theorem hOrig2a_of_outs {stack2a : List (BitVec 8)} {i : Fin 4}
    {s2 s3 s4 : Vec32}
    (hLen : stack2a.length = 34800)
    (h2064 : (stack2a.drop 2064).take 16 = Val.encodeLE .w128 (.v128 s3.v21))
    (h2096 : (stack2a.drop 2096).take 16 = Val.encodeLE .w128 (.v128 s3.v20))
    (h2176 : (stack2a.drop 2176).take 16 = Val.encodeLE .w128 (.v128 s2.v24))
    (h2192 : (stack2a.drop 2192).take 16 = Val.encodeLE .w128 (.v128 s2.v25))
    (hRH16 : (stack2a.drop (26448 + 512 * i.val + 256)).take 16 = Val.encodeLE .w128 (.v128 s3.v16))
    (hRH17 : (stack2a.drop (26448 + 512 * i.val + 272)).take 16 = Val.encodeLE .w128 (.v128 s3.v17))
    (hLo : ∀ m : Fin 12, (stack2a.drop (26448 + 512 * i.val + 16 * m.val)).take 16 =
      Val.encodeLE .w128 (.v128 (s4.get ⟨m.val, by omega⟩))) :
    ∀ k, 16 * k + 16 ≤ 34800 →
      (stack2a.drop (16 * k)).take 16 =
        Val.encodeLE .w128 (.v128 (fChunk2bOf i s2 s3 s4 (fun j => word128OfBytesLE stack2a (16 * j)) k)) := by
  intro k hk
  dsimp only [fChunk2bOf]
  by_cases hk129 : Nat.beq k 129 = true
  · simp only [hk129, ↓reduceIte]; have hK : k = 129 := Nat.beq_eq.mp hk129; subst hK; exact h2064
  · simp only [hk129, Bool.false_eq_true, ↓reduceIte]
    by_cases hk131 : Nat.beq k 131 = true
    · simp only [hk131, ↓reduceIte]; have hK : k = 131 := Nat.beq_eq.mp hk131; subst hK; exact h2096
    · simp only [hk131, Bool.false_eq_true, ↓reduceIte]
      by_cases hk136 : Nat.beq k 136 = true
      · simp only [hk136, ↓reduceIte]; have hK : k = 136 := Nat.beq_eq.mp hk136; subst hK; exact h2176
      · simp only [hk136, Bool.false_eq_true, ↓reduceIte]
        by_cases hk137 : Nat.beq k 137 = true
        · simp only [hk137, ↓reduceIte]; have hK : k = 137 := Nat.beq_eq.mp hk137; subst hK; exact h2192
        · simp only [hk137, Bool.false_eq_true, ↓reduceIte]
          by_cases hIn : (Nat.ble (1653 + 32 * i.val) k && Nat.ble k (1653 + 32 * i.val + 17)) = true
          · simp only [hIn, ↓reduceIte]
            simp only [Bool.and_eq_true, Nat.ble_eq] at hIn
            have hOff : ∀ m : Nat, k - (1653 + 32 * i.val) = m → 16 * k = 26448 + 512 * i.val + 16 * m := by
              intro m hm; omega
            have hDropEq : ∀ (m : Fin 12) (v : BitVec 128), s4.get ⟨m.val, by omega⟩ = v →
                k - (1653 + 32 * i.val) = m.val →
                (stack2a.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 v) := by
              intro m v hv hm
              rw [hOff m.val hm, ← hv]; exact hLo m
            generalize hD : k - (1653 + 32 * i.val) = d
            have hCases :
                d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨
                d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨
                d = 16 ∨ d = 17 := by omega
            rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact hDropEq ⟨0, by decide⟩ s4.v0 rfl hD
            · exact hDropEq ⟨1, by decide⟩ s4.v1 rfl hD
            · exact hDropEq ⟨2, by decide⟩ s4.v2 rfl hD
            · exact hDropEq ⟨3, by decide⟩ s4.v3 rfl hD
            · exact hDropEq ⟨4, by decide⟩ s4.v4 rfl hD
            · exact hDropEq ⟨5, by decide⟩ s4.v5 rfl hD
            · exact hDropEq ⟨6, by decide⟩ s4.v6 rfl hD
            · exact hDropEq ⟨7, by decide⟩ s4.v7 rfl hD
            · exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm
            · exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm
            · exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm
            · exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm
            · exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm
            · exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm
            · exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm
            · exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm
            · rw [hOff 16 hD]; exact hRH16
            · rw [hOff 17 hD]; exact hRH17
          · simp only [hIn, Bool.false_eq_true, ↓reduceIte]
            exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm

set_option maxHeartbeats 600000 in
/-- Part 6c (`b250..b262` → `b263`) for polynomial `i : Fin 4`: runs FwdNTT Stages 1..5
    on `[14560..15072)` (`p0`) using `ro2120` at `[400..416)`, storing `hwFwdStages1To5Vecs p0`
    into `[26448 + 512*i .. +512)` while preserving every byte outside
    `[1920..2208) ∪ [26448 + 512*i .. +512)`. -/
private theorem b250_to_b263_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack : List (BitVec 8)}
    {p0Vec : Fin 32 → BitVec 128} {i : Fin 4}
    (hLen : stack.length = 34800)
    (hRo2120 : (stack.drop 400).take 16 = cst16_off2120Atom.bytes)
    (hP0 : ∀ k : Fin 32, (stack.drop (14560 + 16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (p0Vec k)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (∀ k : Fin 32, (stack'.drop (26448 + 512 * i.val + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseNttPure.hwFwdStages1To5Vecs p0Vec k))) →
      (∀ idx < 34800,
        ¬ (1920 ≤ idx ∧ idx < 2208) →
        ¬ (26448 + 512 * i.val ≤ idx ∧ idx < 26448 + 512 * i.val + 512) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 263 (kyberDecB263Args envCtx ab i 0) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 250 (kyberDecB250Args envCtx ab i) regs := by
  let allocaMap : AllocaId → Option SymVal := fun s => if s == 0 then some (.ptr 0 0) else none
  let symEmpty : SymId → Option SymVal := fun _ => none
  let s0Val : Vec32 := Vec32.ofFn p0Vec
  let s1Val : Vec32 := Decaps768ReencNoiseNttPure.hwFwdStage1 s0Val
  let s2Val : Vec32 := Decaps768ReencNoiseNttPure.hwFwdStage2 s1Val
  let s3Val : Vec32 := Decaps768ReencNoiseNttPure.hwFwdStage3 s2Val
  let s4Val : Vec32 := Decaps768ReencNoiseNttPure.hwFwdStage4 s3Val
  let pShV : BitVec 64 := ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)
  let rHat16V : BitVec 64 := ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)
  let zPtrV : BitVec 64 := envCtx.symAddr 6
  let ivV : BitVec 64 := BitVec.ofNat 64 i.val
  let i1vV : BitVec 64 := BitVec.ofNat 64 (i.val + 1)
  let ro2120V : BitVec 128 := word128OfBytesLE cst16_off2120Atom.bytes 0
  refine arm64WpPromotedBlock_of_stack_bufReaches
    (nb := 263) (nextArgs := kyberDecB263Args envCtx ab i 0)
    (P := fun stack' =>
      stack'.length = 34800 ∧
      (∀ k : Fin 32, (stack'.drop (26448 + 512 * i.val + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseNttPure.hwFwdStages1To5Vecs p0Vec k))) ∧
      (∀ idx < 34800,
        ¬ (1920 ≤ idx ∧ idx < 2208) →
        ¬ (26448 + 512 * i.val ≤ idx ∧ idx < 26448 + 512 * i.val + 512) →
        stack'[idx]? = stack[idx]?))
    ?_ (fun stack' ⟨hL, hO, hPr⟩ => hCont stack' hL hO hPr)
  let fRest0 : Nat → BitVec 128 := fun k => word128OfBytesLE stack (16 * k)
  let sb0 : SymBuf := { base := ab 0, len := 34800, chunk16 := some (fChunk1Of s0Val fRest0) }
  let bases0 : Nat → BitVec 64 := symBases [sb0]
  have hAlloca0 : ∀ slot sv, allocaMap slot = some sv → sv.eval bases0 = .int .w64 (ab slot) := by
    intro slot sv h; cases slot <;> simp [allocaMap] at h; subst h; rfl
  have hSym0 : ∀ s sv, symEmpty s = some sv → sv.eval bases0 = .int .w64 (envCtx.symAddr s) :=
    fun _ _ h => nomatch h
  have hOrig0 : ∀ k, 16 * k + 16 ≤ 34800 →
      (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunk1Of s0Val fRest0 k)) := by
    intro k hk
    dsimp only [fChunk1Of]
    by_cases hIn : (Nat.ble 910 k && Nat.ble k 941) = true
    · simp only [hIn, ↓reduceIte]
      simp only [Bool.and_eq_true, Nat.ble_eq] at hIn
      let j : Fin 32 := ⟨k - 910, by omega⟩
      have hOff : 16 * k = 14560 + 16 * j.val := by dsimp only [j]; omega
      change (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (s0Val.get j))
      rw [hOff, vec32_get_ofFn]; exact hP0 j
    · simp only [hIn, Bool.false_eq_true, ↓reduceIte]
      exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm
  have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack] :=
    symBufsMatch_cons
      (by dsimp only [sb0]; rw [← hLen]; exact init_chunk16_noConst (by omega) (by rw [hLen]; exact hOrig0))
      symBufsMatch_nil
  rcases Option.bind_eq_some_iff.mp (b250_cut1a_sim (ab 0) s0Val fRest0 pShV rHat16V zPtrV ivV i1vV)
    with ⟨⟨b1a, a1a, bs1a⟩, hRun1a, hEq1a⟩
  rcases bs1a with _ | ⟨sb1a, _ | _⟩
  · cases hEq1a
  swap
  · cases hEq1a
  simp only [Option.some.injEq, Prod.mk.injEq] at hEq1a
  rcases hEq1a with ⟨rfl, rfl, hL1a, hDq1a, hChS1a, hWr1a, hSc1a⟩
  have hArgs0 : kyberDecB250Args envCtx ab i =
      ([.val (.int .w64 pShV), .val (.int .w64 rHat16V), .val (.int .w64 411#64), .ptr 0 14560,
        .val (.int .w64 18426#64), .val (.int .w64 1017#64), .val (.int .w64 zPtrV),
        .val (.int .w64 55004#64), .ptr 0 34864,
        .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64), .val (.int .w64 608#64),
        .val (.int .w64 8800#64), .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
        .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
        .val (.int .w64 ivV), .val (.int .w64 i1vV),
        .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
        .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)].map
          (SymVal.eval bases0)) := rfl
  rw [hArgs0]
  refine bufReaches_runBrChain 2 (symBases_agree [sb0]) hSym0 hAlloca0 hRun1a hM0 ?_
  intro m1a hM1a
  rcases symBufsMatch_cons_elim hM1a with ⟨c1a, mR1a, rfl, hMC1a, hMR1a⟩
  rw [symBufsMatch_nil_elim hMR1a]
  rcases hMC1a with ⟨stack1a, rfl, hSL1a, hSB1a, hSCo1a, hSC16_1a, hSC8_1a, hSCh1a⟩
  have hBase1a : sb1a.base = ab 0 := (runBrChain_preserves_bases 2 hRun1a (symBases_agree [sb0])) 0 sb1a rfl
  have hLen1a : stack1a.length = 34800 := by rw [hSL1a, hL1a]
  have hChOr0 : ∀ sb, ([sb0] : List SymBuf)[0]? = some sb →
      sb.chunk16 = some (fChunk1Of s0Val fRest0) ∨ sb.chunk16 = none := by
    intro sb h; cases h; exact Or.inl rfl
  have hEndCh1a : sb1a.chunk16 = some (fChunk1Of s0Val fRest0) :=
    chunk16_eq_some_of_or_none ((runBrChain_preserves_chunk16_or_none 2 hRun1a hChOr0) sb1a rfl) hChS1a
  have hMRec1a : sb1a.Matches (.init sb1a.base sb1a.dq stack1a) :=
    ⟨stack1a, rfl, hSL1a, hSB1a, hSCo1a, hSC16_1a, hSC8_1a, hSCh1a⟩
  have hPres1a : ∀ idx < 34800, ¬ (1920 ≤ idx ∧ idx < 2208) → stack1a[idx]? = stack[idx]? := by
    intro idx hLt hOut
    refine stack_getElem?_eq_of_chunk16 hMRec1a hEndCh1a (by rw [hL1a]; exact hOrig0)
      (by rw [hL1a]) (by rw [hL1a]; exact hLt) ?_
    refine lookupNat_none_of_all sb1a.cache16 (16 * (idx / 16)) ?_
    rw [List.all_eq_true]; intro p hp
    have hP := List.all_eq_true.mp hWr1a p hp
    simp only [Bool.and_eq_true, Nat.ble_eq] at hP
    simp only [Bool.not_eq_true']
    exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hSc1a
  rcases hSc1a with ⟨hS1_121, hS1_123, hS1_125, hS1_127, hS1_128, hS1_129, hS1_133, hS1_135, hS1_136, hS1_137⟩
  let fRest1a : Nat → BitVec 128 := fun k => word128OfBytesLE stack1a (16 * k)
  let sb1aInit : SymBuf := { base := ab 0, len := 34800, chunk16 := some (fChunk1bOf s1Val fRest1a) }
  let bases1a : Nat → BitVec 64 := symBases [sb1aInit]
  have hBasesEq1a : bases1a = bases0 := by funext j; cases j <;> rfl
  have hAlloca1a : ∀ slot sv, allocaMap slot = some sv → sv.eval bases1a = .int .w64 (ab slot) := by
    rw [hBasesEq1a]; exact hAlloca0
  have hSym1a : ∀ s sv, symEmpty s = some sv → sv.eval bases1a = .int .w64 (envCtx.symAddr s) :=
    fun _ _ h => nomatch h
  have hOrig1a : ∀ k, 16 * k + 16 ≤ 34800 →
      (stack1a.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunk1bOf s1Val fRest1a k)) := by
    intro k hk
    dsimp only [fChunk1bOf]
    split
    · exact slice16_eq_of_get_cache16 hMRec1a hS1_121
    · exact slice16_eq_of_get_cache16 hMRec1a hS1_123
    · exact slice16_eq_of_get_cache16 hMRec1a hS1_125
    · exact slice16_eq_of_get_cache16 hMRec1a hS1_127
    · exact slice16_eq_of_get_cache16 hMRec1a hS1_128
    · exact slice16_eq_of_get_cache16 hMRec1a hS1_129
    · exact slice16_eq_of_get_cache16 hMRec1a hS1_133
    · exact slice16_eq_of_get_cache16 hMRec1a hS1_135
    · exact slice16_eq_of_get_cache16 hMRec1a hS1_136
    · exact slice16_eq_of_get_cache16 hMRec1a hS1_137
    · exact (val_encodeLE_w128_chunk (by rw [hLen1a]; exact hk)).symm
  have hM1aInit : SymBufsMatch [sb1aInit] [.init sb1a.base sb1a.dq stack1a] := by
    rw [hBase1a, hDq1a]
    exact symBufsMatch_cons
      (by dsimp only [sb1aInit]; rw [← hLen1a]; exact init_chunk16_noConst (by omega) (by rw [hLen1a]; exact hOrig1a))
      symBufsMatch_nil
  rcases Option.bind_eq_some_iff.mp (b252_cut1b_sim (ab 0) s1Val fRest1a pShV rHat16V zPtrV ivV i1vV)
    with ⟨⟨b1, a1, bs1⟩, hRun1, hEq1⟩
  cases bs1 with
  | nil => cases hEq1
  | cons sb1 r1 =>
    cases r1 with
    | cons _ _ => cases hEq1
    | nil =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq1
      rcases hEq1 with ⟨rfl, rfl, hL1, hDq1, hChS1, hWr1, hSc1⟩
      rw [← hBasesEq1a]
      refine bufReaches_runBrChain 3 (symBases_agree [sb1aInit]) hSym1a hAlloca1a hRun1 hM1aInit ?_
      intro m1 hM1
      rcases symBufsMatch_cons_elim hM1 with ⟨c1, mR1, rfl, hMC1, hMR1⟩
      rw [symBufsMatch_nil_elim hMR1]
      rcases hMC1 with ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16_1, hSC8_1, hSCh1⟩
      have hBase1 : sb1.base = ab 0 := (runBrChain_preserves_bases 3 hRun1 (symBases_agree [sb1aInit])) 0 sb1 rfl
      have hLen1 : stack1.length = 34800 := by rw [hSL1, hL1]
      have hChOr1a : ∀ sb, ([sb1aInit] : List SymBuf)[0]? = some sb →
          sb.chunk16 = some (fChunk1bOf s1Val fRest1a) ∨ sb.chunk16 = none := by
        intro sb h; cases h; exact Or.inl rfl
      have hEndCh1 : sb1.chunk16 = some (fChunk1bOf s1Val fRest1a) :=
        chunk16_eq_some_of_or_none ((runBrChain_preserves_chunk16_or_none 3 hRun1 hChOr1a) sb1 rfl) hChS1
      have hMRec1 : sb1.Matches (.init sb1.base sb1.dq stack1) :=
        ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16_1, hSC8_1, hSCh1⟩
      have hPres1 : ∀ idx < 34800, ¬ (1920 ≤ idx ∧ idx < 2208) → stack1[idx]? = stack[idx]? := by
        intro idx hLt hOut
        have h1b : stack1[idx]? = stack1a[idx]? := by
          refine stack_getElem?_eq_of_chunk16 hMRec1 hEndCh1 (by rw [hL1]; exact hOrig1a)
            (by rw [hL1]) (by rw [hL1]; exact hLt) ?_
          refine lookupNat_none_of_all sb1.cache16 (16 * (idx / 16)) ?_
          rw [List.all_eq_true]; intro p hp
          have hP := List.all_eq_true.mp hWr1 p hp
          simp only [Bool.and_eq_true, Nat.ble_eq] at hP
          simp only [Bool.not_eq_true']
          exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
        rw [h1b, hPres1a idx hLt hOut]
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hSc1
      rcases hSc1 with ⟨hSc121, hSc123, hSc124, hSc125, hSc126, hSc131, hSc133, hSc135, hSc136, hSc137⟩
      let fRest1 : Nat → BitVec 128 := fun k => word128OfBytesLE stack1 (16 * k)
      let sb1Init : SymBuf := { base := ab 0, len := 34800, chunk16 := some (fChunk2Of s2Val fRest1) }
      let bases1 : Nat → BitVec 64 := symBases [sb1Init]
      have hBasesEq1 : bases1 = bases1a := by funext j; cases j <;> rfl
      have hAlloca1 : ∀ slot sv, allocaMap slot = some sv → sv.eval bases1 = .int .w64 (ab slot) := by
        rw [hBasesEq1]; exact hAlloca1a
      have hSym1 : ∀ s sv, symEmpty s = some sv → sv.eval bases1 = .int .w64 (envCtx.symAddr s) :=
        fun _ _ h => nomatch h
      have hOrig1 : ∀ k, 16 * k + 16 ≤ 34800 →
          (stack1.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunk2Of s2Val fRest1 k)) := by
        intro k hk
        dsimp only [fChunk2Of]
        split
        · exact slice16_eq_of_get_cache16 hMRec1 hSc121
        · exact slice16_eq_of_get_cache16 hMRec1 hSc123
        · exact slice16_eq_of_get_cache16 hMRec1 hSc124
        · exact slice16_eq_of_get_cache16 hMRec1 hSc125
        · exact slice16_eq_of_get_cache16 hMRec1 hSc126
        · exact slice16_eq_of_get_cache16 hMRec1 hSc131
        · exact slice16_eq_of_get_cache16 hMRec1 hSc133
        · exact slice16_eq_of_get_cache16 hMRec1 hSc135
        · exact slice16_eq_of_get_cache16 hMRec1 hSc136
        · exact slice16_eq_of_get_cache16 hMRec1 hSc137
        · exact (val_encodeLE_w128_chunk (by rw [hLen1]; exact hk)).symm
      have hM1Init : SymBufsMatch [sb1Init] [.init sb1.base sb1.dq stack1] := by
        rw [hBase1, hDq1]
        exact symBufsMatch_cons
          (by dsimp only [sb1Init]; rw [← hLen1]; exact init_chunk16_noConst (by omega) (by rw [hLen1]; exact hOrig1))
          symBufsMatch_nil
      let s3ValRaw : Vec32 := hwFwdStage3Raw s2Val
      let s4ValRaw : Vec32 := hwFwdStage4Raw s3ValRaw
      have hS4Raw : s4ValRaw = s4Val := by
        dsimp only [s4ValRaw, s3ValRaw, s4Val]
        rw [hwFwdStage3Raw_eq, hwFwdStage4Raw_eq]
      have hS4M : s4MergedOf s2Val s3ValRaw s4ValRaw = s4ValRaw := rfl
      rcases Option.bind_eq_some_iff.mp (b255_cut2a_sim (ab 0) i s2Val fRest1 pShV rHat16V zPtrV i1vV)
        with ⟨⟨b2a, a2a, bs2a⟩, hRun2a, hEq2a⟩
      rcases bs2a with _ | ⟨sb2a, _ | _⟩
      · cases hEq2a
      swap
      · cases hEq2a
      simp only [Option.some.injEq, Prod.mk.injEq] at hEq2a
      rcases hEq2a with ⟨rfl, rfl, hL2a, hDq2a, hChS2a, hWr2a, hOuts2a⟩
      rw [← hBasesEq1]
      refine bufReaches_runBrChain 3 (symBases_agree [sb1Init]) hSym1 hAlloca1 hRun2a hM1Init ?_
      intro m2a hM2a
      rcases symBufsMatch_cons_elim hM2a with ⟨c2a, mR2a, rfl, hMC2a, hMR2a⟩
      rw [symBufsMatch_nil_elim hMR2a]
      rcases hMC2a with ⟨stack2a, rfl, hSL2a, hSB2a, hSCo2a, hSC16_2a, hSC8_2a, hSCh2a⟩
      have hBase2a : sb2a.base = ab 0 := (runBrChain_preserves_bases 3 hRun2a (symBases_agree [sb1Init])) 0 sb2a rfl
      have hLen2a : stack2a.length = 34800 := by rw [hSL2a, hL2a]
      have hChOr1 : ∀ sb, ([sb1Init] : List SymBuf)[0]? = some sb →
          sb.chunk16 = some (fChunk2Of s2Val fRest1) ∨ sb.chunk16 = none := by
        intro sb h; cases h; exact Or.inl rfl
      have hEndCh2a : sb2a.chunk16 = some (fChunk2Of s2Val fRest1) :=
        chunk16_eq_some_of_or_none ((runBrChain_preserves_chunk16_or_none 3 hRun2a hChOr1) sb2a rfl) hChS2a
      have hMRec2a : sb2a.Matches (.init sb2a.base sb2a.dq stack2a) :=
        ⟨stack2a, rfl, hSL2a, hSB2a, hSCo2a, hSC16_2a, hSC8_2a, hSCh2a⟩
      have hPres2a : ∀ idx < 34800,
          ¬ (2032 ≤ idx ∧ idx < 2112) →
          ¬ (26448 + 512 * i.val ≤ idx ∧ idx < 26448 + 512 * i.val + 512) →
          stack2a[idx]? = stack1[idx]? := by
        intro idx hLt hOut1 hOut2
        refine stack_getElem?_eq_of_chunk16 hMRec2a hEndCh2a (by rw [hL2a]; exact hOrig1)
          (by rw [hL2a]) (by rw [hL2a]; exact hLt) ?_
        refine lookupNat_none_of_all sb2a.cache16 (16 * (idx / 16)) ?_
        rw [List.all_eq_true]; intro p hp
        have hP := List.all_eq_true.mp hWr2a p hp
        simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at hP
        simp only [Bool.not_eq_true']
        exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at hOuts2a
      rcases hOuts2a with ⟨hOut2064, hOut2096, hOutRH16, hOutRH17, hRHatLo2a⟩
      let fRest2a : Nat → BitVec 128 := fun k => word128OfBytesLE stack2a (16 * k)
      let sb2aInit : SymBuf := { base := ab 0, len := 34800, chunk16 := some (fChunk2bOf i s2Val s3ValRaw s4ValRaw fRest2a) }
      let bases2a : Nat → BitVec 64 := symBases [sb2aInit]
      have hBasesEq2a : bases2a = bases1 := by funext j; cases j <;> rfl
      have hAlloca2a : ∀ slot sv, allocaMap slot = some sv → sv.eval bases2a = .int .w64 (ab slot) := by
        rw [hBasesEq2a]; exact hAlloca1
      have hSym2a : ∀ s sv, symEmpty s = some sv → sv.eval bases2a = .int .w64 (envCtx.symAddr s) :=
        fun _ _ h => nomatch h
      have hOrig2a : ∀ k, 16 * k + 16 ≤ 34800 →
          (stack2a.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunk2bOf i s2Val s3ValRaw s4ValRaw fRest2a k)) :=
        hOrig2a_of_outs hLen2a
          (slice16_eq_of_get_cache16 hMRec2a hOut2064)
          (slice16_eq_of_get_cache16 hMRec2a hOut2096)
          (by rw [list_slice_eq_of_getElem? (xs := stack2a) (ys := stack1) (off := 2176) (len := 16)
                fun j ha hb => hPres2a j (by omega) (by omega) (by omega)]
              exact slice16_eq_of_get_cache16 hMRec1 hSc136)
          (by rw [list_slice_eq_of_getElem? (xs := stack2a) (ys := stack1) (off := 2192) (len := 16)
                fun j ha hb => hPres2a j (by omega) (by omega) (by omega)]
              exact slice16_eq_of_get_cache16 hMRec1 hSc137)
          (slice16_eq_of_get_cache16 hMRec2a hOutRH16)
          (slice16_eq_of_get_cache16 hMRec2a hOutRH17)
          (fun m => by
            have hA := congrArg (fun l => l[m.val]?) hRHatLo2a
            have hFr : (List.finRange 12)[m.val]? = some m := by
              rw [List.getElem?_eq_getElem (by simp)]; simp
            simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hA
            exact slice16_eq_of_get_cache16 hMRec2a hA)
      have hM2aInit : SymBufsMatch [sb2aInit] [.init sb2a.base sb2a.dq stack2a] := by
        rw [hBase2a, hDq2a]
        exact symBufsMatch_cons
          (by dsimp only [sb2aInit]; rw [← hLen2a]; exact init_chunk16_noConst (by omega) (by rw [hLen2a]; exact hOrig2a))
          symBufsMatch_nil
      rcases Option.bind_eq_some_iff.mp (b258_cut2b_sim (ab 0) i s2Val s3ValRaw s4ValRaw fRest2a pShV rHat16V zPtrV i1vV)
        with ⟨⟨b2, a2, bs2⟩, hRun2, hEq2⟩
      cases bs2 with
      | nil => cases hEq2
      | cons sb2 r2 =>
        cases r2 with
        | cons _ _ => cases hEq2
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq2
          rcases hEq2 with ⟨rfl, rfl, hL2, hDq2, hChS2, hWr2, hRHatHi2⟩
          rw [hS4M, hS4Raw] at hRHatHi2 hRun2
          rw [← hBasesEq2a]
          refine bufReaches_runBrChain 2 (symBases_agree [sb2aInit]) hSym2a hAlloca2a hRun2 hM2aInit ?_
          intro m2 hM2
          rcases symBufsMatch_cons_elim hM2 with ⟨c2, mR2, rfl, hMC2, hMR2⟩
          rw [symBufsMatch_nil_elim hMR2]
          rcases hMC2 with ⟨stack2, rfl, hSL2, hSB2, hSCo2, hSC16_2, hSC8_2, hSCh2⟩
          have hBase2 : sb2.base = ab 0 := (runBrChain_preserves_bases 2 hRun2 (symBases_agree [sb2aInit])) 0 sb2 rfl
          have hLen2 : stack2.length = 34800 := by rw [hSL2, hL2]
          have hChOr2a : ∀ sb, ([sb2aInit] : List SymBuf)[0]? = some sb →
              sb.chunk16 = some (fChunk2bOf i s2Val s3ValRaw s4ValRaw fRest2a) ∨ sb.chunk16 = none := by
            intro sb h; cases h; exact Or.inl rfl
          have hEndCh2 : sb2.chunk16 = some (fChunk2bOf i s2Val s3ValRaw s4ValRaw fRest2a) :=
            chunk16_eq_some_of_or_none ((runBrChain_preserves_chunk16_or_none 2 hRun2 hChOr2a) sb2 rfl) hChS2
          have hMRec2 : sb2.Matches (.init sb2.base sb2.dq stack2) :=
            ⟨stack2, rfl, hSL2, hSB2, hSCo2, hSC16_2, hSC8_2, hSCh2⟩
          have hPres2b : ∀ idx < 34800,
              ¬ (26448 + 512 * i.val + 192 ≤ idx ∧ idx < 26448 + 512 * i.val + 512) →
              stack2[idx]? = stack2a[idx]? := by
            intro idx hLt hOut
            refine stack_getElem?_eq_of_chunk16 hMRec2 hEndCh2 (by rw [hL2]; exact hOrig2a)
              (by rw [hL2]) (by rw [hL2]; exact hLt) ?_
            refine lookupNat_none_of_all sb2.cache16 (16 * (idx / 16)) ?_
            rw [List.all_eq_true]; intro p hp
            have hP := List.all_eq_true.mp hWr2 p hp
            simp only [Bool.and_eq_true, Nat.ble_eq] at hP
            simp only [Bool.not_eq_true']
            exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
          have hPres2 : ∀ idx < 34800,
              ¬ (1920 ≤ idx ∧ idx < 2208) →
              ¬ (26448 + 512 * i.val ≤ idx ∧ idx < 26448 + 512 * i.val + 512) →
              stack2[idx]? = stack1[idx]? := by
            intro idx hLt hOut1 hOut2
            exact (hPres2b idx hLt (by omega)).trans (hPres2a idx hLt (by omega) hOut2)
          have hRo2120_2 : (stack2.drop 400).take 16 = Val.encodeLE .w128 (.v128 ro2120V) := by
            have hEq := list_slice_eq_of_getElem? (xs := stack2) (ys := stack) (off := 400) (len := 16)
              fun j ha hb => (hPres2 j (by omega) (by omega) (by omega)).trans (hPres1 j (by omega) (by omega))
            rw [hEq, hRo2120, val_encodeLE_w128_chunk (by decide)]
            simp [show cst16_off2120Atom.bytes.length = 16 from rfl]
          let fRest2 : Nat → BitVec 128 := fun k => word128OfBytesLE stack2 (16 * k)
          let sb2Init : SymBuf := { base := ab 0, len := 34800, chunk16 := some (fChunk3Of i s4Val ro2120V fRest2) }
          let bases2 : Nat → BitVec 64 := symBases [sb2Init]
          have hBasesEq2 : bases2 = bases2a := by funext j; cases j <;> rfl
          have hAlloca2 : ∀ slot sv, allocaMap slot = some sv → sv.eval bases2 = .int .w64 (ab slot) := by
            rw [hBasesEq2]; exact hAlloca2a
          have hSym2 : ∀ s sv, symEmpty s = some sv → sv.eval bases2 = .int .w64 (envCtx.symAddr s) :=
            fun _ _ h => nomatch h
          have hOrig2 : ∀ k, 16 * k + 16 ≤ 34800 →
              (stack2.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunk3Of i s4Val ro2120V fRest2 k)) := by
            intro k hk
            dsimp only [fChunk3Of]
            by_cases hk25 : Nat.beq k 25 = true
            · simp only [hk25, ↓reduceIte]
              have hkEq : k = 25 := Nat.beq_eq.mp hk25
              subst hkEq; exact hRo2120_2
            · simp only [hk25, Bool.false_eq_true, ↓reduceIte]
              by_cases hIn : (Nat.ble (1653 + 32 * i.val) k && Nat.ble k (1653 + 32 * i.val + 31)) = true
              · simp only [hIn, ↓reduceIte]
                simp only [Bool.and_eq_true, Nat.ble_eq] at hIn
                let j : Fin 32 := ⟨k - (1653 + 32 * i.val), by omega⟩
                have hOff : 16 * k = 26448 + 512 * i.val + 16 * j.val := by dsimp only [j]; omega
                change (stack2.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (s4Val.get j))
                rw [hOff]
                by_cases hj12 : j.val < 12
                · have hEqS := list_slice_eq_of_getElem? (xs := stack2) (ys := stack2a)
                    (off := 26448 + 512 * i.val + 16 * j.val) (len := 16)
                    fun idx ha hb => hPres2b idx (by omega) (by omega)
                  rw [hEqS]
                  let m : Fin 12 := ⟨j.val, hj12⟩
                  have hA := congrArg (fun l => l[m.val]?) hRHatLo2a
                  have hFr : (List.finRange 12)[m.val]? = some m := by
                    rw [List.getElem?_eq_getElem (by simp)]; simp
                  simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hA
                  have hSl := slice16_eq_of_get_cache16 hMRec2a hA
                  rw [hwFwdStage3Raw_eq, hwFwdStage4Raw_eq] at hSl
                  exact hSl
                · let m : Fin 20 := ⟨j.val - 12, by omega⟩
                  have hA := congrArg (fun l => l[m.val]?) hRHatHi2
                  have hFr : (List.finRange 20)[m.val]? = some m := by
                    rw [List.getElem?_eq_getElem (by simp)]; simp
                  simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hA
                  have hOff2 : 26448 + 512 * i.val + 16 * j.val = 26448 + 512 * i.val + 192 + 16 * m.val := by
                    dsimp only [m]; omega
                  have hJeq : (⟨12 + m.val, by omega⟩ : Fin 32) = j := Fin.ext (by dsimp only [m]; omega)
                  rw [hOff2]
                  rw [hJeq] at hA
                  exact slice16_eq_of_get_cache16 hMRec2 hA
              · simp only [hIn, Bool.false_eq_true, ↓reduceIte]
                exact (val_encodeLE_w128_chunk (by rw [hLen2]; exact hk)).symm
          have hM2Init : SymBufsMatch [sb2Init] [.init sb2.base sb2.dq stack2] := by
            rw [hBase2, hDq2]
            exact symBufsMatch_cons
              (by dsimp only [sb2Init]; rw [← hLen2]; exact init_chunk16_noConst (by omega) (by rw [hLen2]; exact hOrig2))
              symBufsMatch_nil
          rcases Option.bind_eq_some_iff.mp (b260_cut3_sim (ab 0) i s4Val ro2120V fRest2 pShV rHat16V zPtrV i1vV)
            with ⟨⟨b3, a3, bs3⟩, hRun3, hEq3⟩
          cases bs3 with
          | nil => cases hEq3
          | cons sb3 r3 =>
            cases r3 with
            | cons _ _ => cases hEq3
            | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hEq3
              rcases hEq3 with ⟨rfl, rfl, hL3, hDq3, hChS3, hWr3, hRHat3⟩
              rw [← hBasesEq2]
              refine bufReaches_runBrChain 3 (symBases_agree [sb2Init]) hSym2 hAlloca2 hRun3 hM2Init ?_
              intro m3 hM3
              rcases symBufsMatch_cons_elim hM3 with ⟨c3, mR3, rfl, hMC3, hMR3⟩
              rw [symBufsMatch_nil_elim hMR3]
              rcases hMC3 with ⟨stack3, rfl, hSL3, hSB3, hSCo3, hSC16_3, hSC8_3, hSCh3⟩
              have hBase3 : sb3.base = ab 0 := (runBrChain_preserves_bases 3 hRun3 (symBases_agree [sb2Init])) 0 sb3 rfl
              have hLen3 : stack3.length = 34800 := by rw [hSL3, hL3]
              have hChOr2 : ∀ sb, ([sb2Init] : List SymBuf)[0]? = some sb →
                  sb.chunk16 = some (fChunk3Of i s4Val ro2120V fRest2) ∨ sb.chunk16 = none := by
                intro sb h; cases h; exact Or.inl rfl
              have hEndCh3 : sb3.chunk16 = some (fChunk3Of i s4Val ro2120V fRest2) :=
                chunk16_eq_some_of_or_none ((runBrChain_preserves_chunk16_or_none 3 hRun3 hChOr2) sb3 rfl) hChS3
              have hMRec3 : sb3.Matches (.init sb3.base sb3.dq stack3) :=
                ⟨stack3, rfl, hSL3, hSB3, hSCo3, hSC16_3, hSC8_3, hSCh3⟩
              have hZeroOr : (0#64 ||| rHat16V) = rHat16V := BitVec.zero_or
              have hPtrRHat : (SymVal.ptr 0 (26448 + 512 * i.val)).eval bases2 =
                  .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)) := by
                fin_cases i <;> rfl
              have hB2 : bases2 0 = ab 0 := rfl
              have hOutArgs :
                  (kyberDecB263OutSymArgs ro2120V pShV rHat16V zPtrV i1vV i).map
                      (SymVal.eval bases2) = kyberDecB263Args envCtx ab i 0 := by
                simp only [kyberDecB263OutSymArgs, List.map_cons, List.map_nil, hPtrRHat]
                simp only [SymVal.eval, hB2, hZeroOr, kyberDecB263Args, pShV, rHat16V, zPtrV, i1vV,
                  ro2120V, Nat.mul_zero, Nat.add_zero]
              have hOuts3 : ∀ k : Fin 32, (stack3.drop (26448 + 512 * i.val + 16 * k.val)).take 16 =
                  Val.encodeLE .w128 (.v128 (Decaps768ReencNoiseNttPure.hwFwdStages1To5Vecs p0Vec k)) := by
                intro k
                have hA := congrArg (fun l => l[k.val]?) hRHat3
                have hFr : (List.finRange 32)[k.val]? = some k := by
                  rw [List.getElem?_eq_getElem (by simp)]; simp
                simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hA
                exact slice16_eq_of_get_cache16 hMRec3 hA
              have hPres3 : ∀ idx < 34800,
                  ¬ (1920 ≤ idx ∧ idx < 2208) →
                  ¬ (26448 + 512 * i.val ≤ idx ∧ idx < 26448 + 512 * i.val + 512) →
                  stack3[idx]? = stack[idx]? := by
                intro idx hLt hOut1 hOut2
                have hS3 : stack3[idx]? = stack2[idx]? := by
                  refine stack_getElem?_eq_of_chunk16 hMRec3 hEndCh3 (by rw [hL3]; exact hOrig2)
                    (by rw [hL3]) (by rw [hL3]; exact hLt) ?_
                  refine lookupNat_none_of_all sb3.cache16 (16 * (idx / 16)) ?_
                  rw [List.all_eq_true]; intro p hp
                  have hP := List.all_eq_true.mp hWr3 p hp
                  simp only [Bool.and_eq_true, Nat.ble_eq] at hP
                  simp only [Bool.not_eq_true']
                  exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by omega)
                rw [hS3, hPres2 idx hLt hOut1 hOut2, hPres1 idx hLt hOut1]
              exact BufReaches.done _ _ _ _ ⟨stack3, by rw [hOutArgs], by rw [hBase3, hDq3],
                ⟨hLen3, hOuts3, hPres3⟩⟩

/-! ### Part 6d–6f: `b263` (Layer 6) → `b264..b265` (Layer 7) → `b266..b268` (Stage 8 Barrett) → `b243`/`b269` -/

private theorem bvInsertBits_64_or_self_eq_simdIns64 (a b : BitVec 128) :
    bvInsertBits 64 64 (a ||| a) b = simdIns64 a 1 (lane64 b 0) := by
  rw [BitVec.or_self]
  unfold bvInsertBits simdIns64 LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64 lane64
  dsimp only
  bv_solve

private theorem arm64WpPromotedBlock_of_rHatZeta_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {b nb : BlockId} {args nextArgs : List Val} {regs : RegEnv}
    {stack : List (BitVec 8)} {i : Fin 4} {P : List (BitVec 8) → Prop}
    (hLen : stack.length = 34800)
    (hReach : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ rHat' : List (BitVec 8),
        out = .jump nb nextArgs regs ∧
        m' = [.init (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)) .full rHat',
              .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∧
        rHat'.length = 512 ∧ P rHat')
      b args regs
      [.init (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)) .full
        ((stack.drop (26448 + 512 * i.val)).take 512),
       .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes]
      arm64BufRawSem)
    (hCont : ∀ rHat' : List (BitVec 8), rHat'.length = 512 → P rHat' →
      (ptsTo (ab 0) .full (updateBytes stack (26448 + 512 * i.val) rHat') ∗
       ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost nb nextArgs regs) :
    (ptsTo (ab 0) .full stack ∗
     ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost b args regs := by
  have hSplit := ptsTo_split_slice (base := ab 0) (bs := stack)
    (off := 26448 + 512 * i.val) (len := 512) (by omega) (by omega)
  have hM0 :
      (ptsTo (ab 0) .full stack ∗
       ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) =
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)) .full
           ((stack.drop (26448 + 512 * i.val)).take 512),
         .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∗
       (ptsTo (ab 0) .full (stack.take (26448 + 512 * i.val)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val + 512)) .full
          (stack.drop (26448 + 512 * i.val + 512)) ∗ F)) := by
    rw [hSplit]; simp [interpBufMem, interpBufCell]; sep_perm
  rw [hM0]
  refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencNoise_keptPlan_valid
    (bufReaches_keptAllocaPlan hReach) ?_ ?_
  · intro nb' nvs' nrs' m' ⟨rHat', hOut, hM', hRL, hP⟩
    cases hOut; subst hM'
    have hMerge := ptsTo_merge_slice (base := ab 0) (bs := stack) (patch := rHat')
      (off := 26448 + 512 * i.val) (len := 512) (by omega) (by omega) hRL
    have hEq :
        (interpBufMem arm64V4Arch.logic
          [.init (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)) .full rHat',
           .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∗
         (ptsTo (ab 0) .full (stack.take (26448 + 512 * i.val)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val + 512)) .full
            (stack.drop (26448 + 512 * i.val + 512)) ∗ F)) =
        (ptsTo (ab 0) .full (updateBytes stack (26448 + 512 * i.val) rHat') ∗
         ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) := by
      rw [← hMerge]; simp [interpBufMem, interpBufCell]; sep_perm
    rw [hEq]
    exact hCont rHat' hRL hP
  · intro _ _ _ ⟨_, hOut, _⟩; cases hOut

private theorem arm64WpPromotedBlock_of_rHat_bufReaches
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {b nb : BlockId} {args nextArgs : List Val} {regs : RegEnv}
    {stack : List (BitVec 8)} {i : Fin 4} {P : List (BitVec 8) → Prop}
    (hLen : stack.length = 34800)
    (hReach : BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
      envCtx.symAddr ab cfg.tlsBase
      (fun out m' => ∃ rHat' : List (BitVec 8),
        out = .jump nb nextArgs regs ∧
        m' = [.init (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)) .full rHat'] ∧
        rHat'.length = 512 ∧ P rHat')
      b args regs
      [.init (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)) .full
        ((stack.drop (26448 + 512 * i.val)).take 512)]
      arm64BufRawSem)
    (hCont : ∀ rHat' : List (BitVec 8), rHat'.length = 512 → P rHat' →
      (ptsTo (ab 0) .full (updateBytes stack (26448 + 512 * i.val) rHat') ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost nb nextArgs regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost b args regs := by
  have hSplit := ptsTo_split_slice (base := ab 0) (bs := stack)
    (off := 26448 + 512 * i.val) (len := 512) (by omega) (by omega)
  have hM0 :
      (ptsTo (ab 0) .full stack ∗ F) =
      (interpBufMem arm64V4Arch.logic
        [.init (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)) .full
           ((stack.drop (26448 + 512 * i.val)).take 512)] ∗
       (ptsTo (ab 0) .full (stack.take (26448 + 512 * i.val)) ∗
        ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val + 512)) .full
          (stack.drop (26448 + 512 * i.val + 512)) ∗ F)) := by
    rw [hSplit]; simp [interpBufMem, interpBufCell]; sep_perm
  rw [hM0]
  refine arm64WpPromotedBlock_of_bufReaches kyberDecV5_reencNoise_keptPlan_valid
    (bufReaches_keptAllocaPlan hReach) ?_ ?_
  · intro nb' nvs' nrs' m' ⟨rHat', hOut, hM', hRL, hP⟩
    cases hOut; subst hM'
    have hMerge := ptsTo_merge_slice (base := ab 0) (bs := stack) (patch := rHat')
      (off := 26448 + 512 * i.val) (len := 512) (by omega) (by omega) hRL
    have hEq :
        (interpBufMem arm64V4Arch.logic
          [.init (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)) .full rHat'] ∗
         (ptsTo (ab 0) .full (stack.take (26448 + 512 * i.val)) ∗
          ptsTo (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val + 512)) .full
            (stack.drop (26448 + 512 * i.val + 512)) ∗ F)) =
        (ptsTo (ab 0) .full (updateBytes stack (26448 + 512 * i.val) rHat') ∗ F) := by
      rw [← hMerge]; simp [interpBufMem, interpBufCell]; sep_perm
    rw [hEq]
    exact hCont rHat' hRL hP
  · intro _ _ _ ⟨_, hOut, _⟩; cases hOut

private def kyberDecB264Args (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (i : Fin 4) : List Val :=
  [ .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)),
    .int .w64 411#64,
    .int .w64 (ab 0 + 14560#64),
    .int .w64 18426#64,
    .int .w64 1017#64,
    .int .w64 (envCtx.symAddr 6),
    .int .w64 55004#64,
    .int .w64 (ab 0 + 34864#64),
    .v128 (dup8x16 62209#16),
    .int .w64 37463#64,
    .int .w64 24313#64,
    .int .w64 732#64,
    .int .w64 608#64,
    .int .w64 8800#64,
    .int .w64 8859#64,
    .v128 (dup8x16 3329#16),
    .int .w64 26675#64,
    .int .w64 63965#64,
    .int .w64 49373#64,
    .int .w64 62209#64,
    .int .w64 20159#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)),
    .int .w64 (BitVec.ofNat 64 (i.val + 1)),
    .int .w64 64434#64,
    .int .w64 63934#64,
    .int .w64 21438#64,
    .int .w64 39294#64,
    .int .w64 64855#64,
    .int .w64 63994#64 ]

private def kyberDecB265Args (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (i : Fin 4) (c : Nat) : List Val :=
  [ .int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val + 32 * c)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)),
    .int .w64 (BitVec.ofNat 64 (8 * c)),
    .int .w64 411#64,
    .int .w64 (ab 0 + 14560#64),
    .int .w64 18426#64,
    .int .w64 1017#64,
    .int .w64 (envCtx.symAddr 6),
    .int .w64 55004#64,
    .int .w64 (ab 0 + 34864#64),
    .v128 (dup8x16 62209#16),
    .int .w64 37463#64,
    .int .w64 24313#64,
    .int .w64 732#64,
    .int .w64 608#64,
    .int .w64 8800#64,
    .int .w64 8859#64,
    .v128 (word128OfBytesLE cst16_off2130Atom.bytes 0),
    .v128 (dup8x16 3329#16),
    .int .w64 26675#64,
    .int .w64 63965#64,
    .int .w64 49373#64,
    .int .w64 62209#64,
    .int .w64 20159#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)),
    .int .w64 (BitVec.ofNat 64 (i.val + 1)),
    .int .w64 64434#64,
    .int .w64 63934#64,
    .int .w64 21438#64,
    .int .w64 39294#64,
    .int .w64 64855#64,
    .int .w64 63994#64 ]

private def kyberDecB266Args (envCtx : Arm64EnvCtx) (ab : AllocaId → BitVec 64)
    (i : Fin 4) : List Val :=
  [ .int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)),
    .int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)),
    .int .w64 411#64,
    .int .w64 (ab 0 + 14560#64),
    .int .w64 18426#64,
    .int .w64 1017#64,
    .int .w64 (envCtx.symAddr 6),
    .int .w64 55004#64,
    .int .w64 (ab 0 + 34864#64),
    .int .w64 37463#64,
    .int .w64 24313#64,
    .int .w64 732#64,
    .int .w64 608#64,
    .int .w64 8800#64,
    .int .w64 8859#64,
    .int .w64 26675#64,
    .int .w64 63965#64,
    .int .w64 49373#64,
    .int .w64 62209#64,
    .int .w64 20159#64,
    .int .w64 (ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)),
    .int .w64 (BitVec.ofNat 64 (i.val + 1)),
    .int .w64 64434#64,
    .int .w64 63934#64,
    .int .w64 21438#64,
    .int .w64 39294#64,
    .int .w64 64855#64,
    .int .w64 63994#64 ]

private def hwFwdLayer4PairRaw (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := simdZip1_2d vLo vHi
  let b := simdZip2_2d vLo vHi
  let t := Decaps768ReencNoiseNttPure.hwMontMulFwd8h b zTbl
  let a' := simdAdd8h t a
  let b' := simdSub8h a t
  (bvInsertBits 64 64 (a' ||| a') b', simdZip2_2d a' b')

private theorem hwFwdLayer4PairRaw_eq (vLo vHi zTbl : BitVec 128) :
    hwFwdLayer4PairRaw vLo vHi zTbl = Decaps768ReencNoiseNttPure.hwFwdLayer4Pair vLo vHi zTbl := by
  unfold hwFwdLayer4PairRaw Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
  dsimp only
  rw [bvInsertBits_64_or_self_eq_simdIns64]

private theorem b263_step_sim (base0 base1 : BitVec 64) (c : Fin 16)
    (f : Nat → BitVec 128) (pSh rHat16 p14560 x29 rHat0 i1v : BitVec 64) :
    let sb0 : SymBuf := { base := base0, len := 512, chunk16 := some f }
    let sb1 : SymBuf := { base := base1, len := 256, dq := .discarded, constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }
    let roV := word128OfBytesLE cst16_off2120Atom.bytes 0
    let args : List SymVal :=
      [.val (.int .w64 (BitVec.ofNat 64 (4 * c.val))), .val (.int .w64 pSh), .val (.int .w64 rHat16),
       .ptr 0 (16 + 32 * c.val), .val (.int .w64 411#64), .val (.int .w64 p14560),
       .val (.int .w64 18426#64), .val (.int .w64 1017#64), .ptr 1 0, .val (.int .w64 55004#64),
       .val (.int .w64 x29), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
       .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64),
       .val (.int .w64 8859#64), .val (.v128 roV), .val (.v128 (dup8x16 3329#16)),
       .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
       .val (.int .w64 62209#64), .val (.int .w64 20159#64), .val (.int .w64 rHat0),
       .val (.int .w64 i1v), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
       .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 64855#64),
       .val (.int .w64 63994#64)]
    (mlkemV5KyberDec_l1.blocks[263]?).bind (fun blk =>
    (stepMlKemOpsFast (fun _ => none) (fun _ => none) blk.ops args.reverse [sb0, sb1]).bind fun (env', bs') =>
    match blk.term, bs' with
    | .condBr condVar tBlk tArgs fBlk fArgs, [sb0', sb1'] =>
        let taken := decide (c.val < 15)
        let nextArgs := (if taken then tArgs else fArgs).map (symEnvGet env')
        let wrOk := sb0'.cache16.all fun p => (p.1 == 32 * c.val) || (p.1 == 32 * c.val + 16)
        some (tBlk, fBlk, symEnvGet env' condVar, nextArgs,
          sb0'.len, sb0'.dq, sb0'.chunk16.isSome, wrOk,
          lookupNat sb0'.cache16 (32 * c.val), lookupNat sb0'.cache16 (32 * c.val + 16),
          (sb1'.base, sb1'.len, sb1'.dq, sb1'.constBytes))
    | _, _ => none) =
    some (263, 264, .val (.bool (decide (c.val < 15))),
      (if c.val < 15 then
        [.val (.int .w64 (BitVec.ofNat 64 (4 * (c.val + 1)))), .val (.int .w64 pSh), .val (.int .w64 rHat16),
         .ptr 0 (16 + 32 * (c.val + 1)), .val (.int .w64 411#64), .val (.int .w64 p14560),
         .val (.int .w64 18426#64), .val (.int .w64 1017#64), .ptr 1 0, .val (.int .w64 55004#64),
         .val (.int .w64 x29), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
         .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64),
         .val (.int .w64 8859#64), .val (.v128 roV), .val (.v128 (dup8x16 3329#16)),
         .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
         .val (.int .w64 62209#64), .val (.int .w64 20159#64), .val (.int .w64 rHat0),
         .val (.int .w64 i1v), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
         .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 64855#64),
         .val (.int .w64 63994#64)]
       else
        [.val (.int .w64 pSh), .val (.int .w64 rHat16), .val (.int .w64 411#64),
         .val (.int .w64 p14560), .val (.int .w64 18426#64), .val (.int .w64 1017#64),
         .ptr 1 0, .val (.int .w64 55004#64), .val (.int .w64 x29),
         .val (.v128 (dup8x16 62209#16)),
         .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64),
         .val (.int .w64 608#64), .val (.int .w64 8800#64), .val (.int .w64 8859#64),
         .val (.v128 (dup8x16 3329#16)), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
         .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
         .val (.int .w64 rHat0), .val (.int .w64 i1v), .val (.int .w64 64434#64),
         .val (.int .w64 63934#64), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
         .val (.int .w64 64855#64), .val (.int .w64 63994#64)]),
      512, .full, true, true,
      some (hwFwdLayer4PairRaw (f (2 * c.val)) (f (2 * c.val + 1))
        (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c.val)).1,
      some (hwFwdLayer4PairRaw (f (2 * c.val)) (f (2 * c.val + 1))
        (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c.val)).2,
      (base1, 256, .discarded, some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes)) := by
  simp only [decBlk_eq_tree, stepMlKemOpsFast_ofArgs_eq_FE, opt_bind_map,
    noiseEnvGet_toList, noiseEnvGet_toList_apply]
  fin_cases c <;> rfl

/-- Part 6d (`b263` × 16 → `b264`): in-place FwdNTT Layer 6 (`hwFwdLayer4Pair`) on
    `r_hat[i]` (`[26448 + 512*i .. +512)`). -/
private theorem b263_loop_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack : List (BitVec 8)}
    {v5 : Fin 32 → BitVec 128} {i : Fin 4}
    (hLen : stack.length = 34800)
    (hV5 : ∀ k : Fin 32, (stack.drop (26448 + 512 * i.val + 16 * k.val)).take 16 =
      Val.encodeLE .w128 (.v128 (v5 k)))
    (hCont : ∀ (stack' : List (BitVec 8)) (v6 : Fin 32 → BitVec 128),
      stack'.length = 34800 →
      (∀ (c : Nat) (hc : c < 16),
        (v6 ⟨2 * c, by omega⟩, v6 ⟨2 * c + 1, by omega⟩) =
          Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
            (v5 ⟨2 * c, by omega⟩) (v5 ⟨2 * c + 1, by omega⟩)
            (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c)) →
      (∀ k : Fin 32, (stack'.drop (26448 + 512 * i.val + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (v6 k))) →
      (∀ idx < 34800,
        ¬ (26448 + 512 * i.val ≤ idx ∧ idx < 26448 + 512 * i.val + 512) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗
       ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 264 (kyberDecB264Args envCtx ab i) regs) :
    (ptsTo (ab 0) .full stack ∗
     ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 263 (kyberDecB263Args envCtx ab i 0) regs := by
  let v6 : Fin 32 → BitVec 128 := fun k =>
    let pair := Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
      (v5 ⟨2 * (k.val / 2), by omega⟩) (v5 ⟨2 * (k.val / 2) + 1, by omega⟩)
      (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 (k.val / 2))
    if k.val % 2 = 0 then pair.1 else pair.2
  have hv6Spec : ∀ (c : Nat) (hc : c < 16),
      (v6 ⟨2 * c, by omega⟩, v6 ⟨2 * c + 1, by omega⟩) =
        Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
          (v5 ⟨2 * c, by omega⟩) (v5 ⟨2 * c + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c) := by
    intro c hc
    dsimp only [v6]
    have h1 : (2 * c) / 2 = c := by omega
    have h2 : (2 * c) % 2 = 0 := by omega
    have h3 : (2 * c + 1) / 2 = c := by omega
    have h4 : (2 * c + 1) % 2 ≠ 0 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
  let rHatBase : BitVec 64 := ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)
  have hBaseOff : ∀ n : Nat,
      rHatBase + BitVec.ofNat 64 (16 + 32 * n) = ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val + 32 * n) := by
    intro n
    dsimp only [rHatBase]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  let stepF : Nat → List (BitVec 8) → Prop := fun c rHat =>
    rHat.length = 512 ∧
    ∀ k : Fin 32, (rHat.drop (16 * k.val)).take 16 =
      Val.encodeLE .w128 (.v128 (if k.val < 2 * c then v6 k else v5 k))
  have hPtr0 : ∀ (bs : Nat → BitVec 64) (idx : Nat), (SymVal.ptr idx 0).eval bs = .int .w64 (bs idx) :=
    fun _ _ => rfl
  have hLoop : ∀ (rem : Nat) (c : Nat) (hc : c < 16) (hSum : c + rem = 16) (rHat : List (BitVec 8)),
      stepF c rHat →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
        envCtx.symAddr ab cfg.tlsBase
        (fun out m' => ∃ rHat' : List (BitVec 8),
          out = .jump 264 (kyberDecB264Args envCtx ab i) regs ∧
          m' = [.init rHatBase .full rHat',
                .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∧
          rHat'.length = 512 ∧
          ∀ k : Fin 32, (rHat'.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v6 k)))
        263 (kyberDecB263Args envCtx ab i c) regs
        [.init rHatBase .full rHat,
         .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes]
        arm64BufRawSem := by
    intro rem
    induction rem with
    | zero => intro c hc hSum; omega
    | succ rem' ih =>
      intro c hc hSum rHat ⟨hRL, hChunks⟩
      let cFin : Fin 16 := ⟨c, hc⟩
      let fCur : Nat → BitVec 128 := fun k =>
        if hk : k < 32 then (if k < 2 * c then v6 ⟨k, hk⟩ else v5 ⟨k, hk⟩) else 0#128
      let sb0 : SymBuf := { base := rHatBase, len := 512, chunk16 := some fCur }
      let sb1 : SymBuf := { base := envCtx.symAddr 6, len := 256, dq := .discarded, constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }
      let bases : Nat → BitVec 64 := symBases [sb0, sb1]
      have hB0 : bases 0 = rHatBase := rfl
      have hB1 : bases 1 = envCtx.symAddr 6 := rfl
      have hOrig : ∀ k, 16 * k + 16 ≤ 512 →
          (rHat.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fCur k)) := by
        intro k hk
        have hk32 : k < 32 := by omega
        dsimp only [fCur]; simp only [hk32, ↓reduceDIte]
        exact hChunks ⟨k, hk32⟩
      have hM0 : SymBufsMatch [sb0, sb1]
          [.init rHatBase .full rHat,
           .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] :=
        symBufsMatch_cons
          (by dsimp only [sb0]; rw [← hRL]; exact init_chunk16_noConst (by omega) (by rw [hRL]; exact hOrig))
          (symBufsMatch_cons (SymBuf.Matches.init_constBytes (by decide)) symBufsMatch_nil)
      have hSim := b263_step_sim rHatBase (envCtx.symAddr 6) cFin fCur
        (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val))
        (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val))
        (ab 0 + 14560#64) (ab 0 + 34864#64) rHatBase (BitVec.ofNat 64 (i.val + 1))
      rcases Option.bind_eq_some_iff.mp hSim with ⟨blk, hBlk, hSim1⟩
      rcases Option.bind_eq_some_iff.mp hSim1 with ⟨⟨env', bs'⟩, hStep, hEq⟩
      cases hTerm : blk.term with
      | condBr condVar tBlk tArgs fBlk fArgs =>
        rw [hTerm] at hEq
        cases bs' with
        | nil => cases hEq
        | cons sb0' r1 =>
          cases r1 with
          | nil => cases hEq
          | cons sb1' r2 =>
            cases r2 with
            | cons _ _ => cases hEq
            | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hEq
              rcases hEq with ⟨rfl, rfl, hCond, hNextA, hL0', hDq0', hChS0', hWr0', hLo', hHi', hB1', hL1', hDq1', hCo1'⟩
              have hArgsIn : kyberDecB263Args envCtx ab i c =
                  ([.val (.int .w64 (BitVec.ofNat 64 (4 * cFin.val))),
                    .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val))),
                    .val (.int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val))),
                    .ptr 0 (16 + 32 * cFin.val), .val (.int .w64 411#64), .val (.int .w64 (ab 0 + 14560#64)),
                    .val (.int .w64 18426#64), .val (.int .w64 1017#64), .ptr 1 0, .val (.int .w64 55004#64),
                    .val (.int .w64 (ab 0 + 34864#64)), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
                    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64),
                    .val (.int .w64 8859#64), .val (.v128 (word128OfBytesLE cst16_off2120Atom.bytes 0)),
                    .val (.v128 (dup8x16 3329#16)), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
                    .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
                    .val (.int .w64 rHatBase), .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))),
                    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
                    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)].map
                      (SymVal.eval bases)) := by
                simp only [kyberDecB263Args, List.map_cons, List.map_nil, hPtr0, symVal_eval_ptr]
                simp only [SymVal.eval, hB0, hB1, cFin]
                simp only [hBaseOff]
                simp only [rHatBase]
              rw [hArgsIn]
              refine bufReaches_condBr_of_stepMlKemOpsFast (symMap := fun _ => none) (allocaMap := fun _ => none)
                hBlk hTerm (symBases_agree [sb0, sb1])
                (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) hStep (by rw [hCond]; rfl) hM0 ?_
              intro m' hM'
              rcases symBufsMatch_cons_elim hM' with ⟨c0', mR1, rfl, hMC0', hMR1⟩
              rcases symBufsMatch_cons_elim hMR1 with ⟨c1', mR2, rfl, hMC1', hMR2⟩
              rw [symBufsMatch_nil_elim hMR2]
              rcases hMC0' with ⟨rHat1, rfl, hRL1, hSB0', hSCo0', hSC16_0', hSC8_0', hSCh0'⟩
              have hBase0' : sb0'.base = rHatBase :=
                (MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep (symBases_agree [sb0, sb1])) 0 sb0' rfl
              have hC1' : c1' = .init (envCtx.symAddr 6) .discarded
                  lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes := by
                rcases hMC1' with ⟨bs1, rfl, _, _, hCo1, _, _, _⟩
                rw [hB1', hDq1', hCo1 _ hCo1']
              rw [hC1', hBase0', hDq0']
              have hLen1 : rHat1.length = 512 := by rw [hRL1, hL0']
              have hChOr0 : ∀ sb, ([sb0, sb1] : List SymBuf)[0]? = some sb →
                  sb.chunk16 = some fCur ∨ sb.chunk16 = none := by
                intro sb h; cases h; exact Or.inl rfl
              have hEndCh0 : sb0'.chunk16 = some fCur :=
                chunk16_eq_some_of_or_none
                  ((stepMlKemOpsFast_preserves_chunk16_or_none blk.ops hStep hChOr0) sb0' rfl) hChS0'
              have hMRec0' : sb0'.Matches (.init sb0'.base sb0'.dq rHat1) :=
                ⟨rHat1, rfl, hRL1, hSB0', hSCo0', hSC16_0', hSC8_0', hSCh0'⟩
              have hPairEq : hwFwdLayer4PairRaw (fCur (2 * c)) (fCur (2 * c + 1))
                  (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c) =
                  (v6 ⟨2 * c, by omega⟩, v6 ⟨2 * c + 1, by omega⟩) := by
                rw [hwFwdLayer4PairRaw_eq, hv6Spec c hc]
                have hA : fCur (2 * c) = v5 ⟨2 * c, by omega⟩ := by
                  dsimp only [fCur]; simp [show 2 * c < 32 by omega]
                have hB : fCur (2 * c + 1) = v5 ⟨2 * c + 1, by omega⟩ := by
                  dsimp only [fCur]; simp [show 2 * c + 1 < 32 by omega, show ¬ (2 * c + 1 < 2 * c) by omega]
                rw [hA, hB]
              have hChunks1 : ∀ k : Fin 32, (rHat1.drop (16 * k.val)).take 16 =
                  Val.encodeLE .w128 (.v128 (if k.val < 2 * (c + 1) then v6 k else v5 k)) := by
                intro k
                by_cases hkLo : k.val = 2 * c
                · have hkEq : k = ⟨2 * c, by omega⟩ := Fin.ext hkLo
                  rw [hkEq]
                  simp only [show 2 * c < 2 * (c + 1) by omega, ↓reduceIte]
                  have hSl := slice16_eq_of_get_cache16 hMRec0' hLo'
                  have hOff : 16 * (2 * c) = 32 * cFin.val := by dsimp only [cFin]; omega
                  rw [hOff, hSl, show cFin.val = c from rfl, hPairEq]
                · by_cases hkHi : k.val = 2 * c + 1
                  · have hkEq : k = ⟨2 * c + 1, by omega⟩ := Fin.ext hkHi
                    rw [hkEq]
                    simp only [show 2 * c + 1 < 2 * (c + 1) by omega, ↓reduceIte]
                    have hSl := slice16_eq_of_get_cache16 hMRec0' hHi'
                    have hOff : 16 * (2 * c + 1) = 32 * cFin.val + 16 := by dsimp only [cFin]; omega
                    rw [hOff, hSl, show cFin.val = c from rfl, hPairEq]
                  · have hNot : (k.val < 2 * (c + 1)) ↔ (k.val < 2 * c) := by omega
                    have hPresK : (rHat1.drop (16 * k.val)).take 16 = (rHat.drop (16 * k.val)).take 16 := by
                      refine list_slice_eq_of_getElem? fun idx ha hb => ?_
                      refine stack_getElem?_eq_of_chunk16 hMRec0' hEndCh0 (by rw [hL0']; exact hOrig)
                        (by rw [hL0']) (by rw [hL0']; omega) ?_
                      refine lookupNat_none_of_all sb0'.cache16 (16 * (idx / 16)) ?_
                      rw [List.all_eq_true]; intro p hp
                      have hP := List.all_eq_true.mp hWr0' p hp
                      simp only [Bool.or_eq_true, beq_iff_eq] at hP
                      simp only [Bool.not_eq_true']
                      exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by dsimp only [cFin] at hP; omega)
                    rw [hPresK, hChunks k]; simp only [hNot]
              by_cases hLt15 : c < 15
              · simp only [show cFin.val < 15 from hLt15, decide_true, ↓reduceIte] at hNextA ⊢
                have hMapNext : (tArgs.map (symEnvGet env')).map (SymVal.eval bases) =
                    kyberDecB263Args envCtx ab i (c + 1) := by
                  rw [hNextA]
                  simp only [kyberDecB263Args, List.map_cons, List.map_nil, hPtr0, symVal_eval_ptr]
                  simp only [SymVal.eval, hB0, hB1, cFin]
                  simp only [hBaseOff]
                  simp only [rHatBase]
                rw [hMapNext]
                exact ih (c + 1) (by omega) (by omega) rHat1 ⟨hLen1, hChunks1⟩
              · have hc15 : c = 15 := by omega
                simp only [show ¬ (cFin.val < 15) by dsimp only [cFin]; omega, decide_false,
                  Bool.false_eq_true, ↓reduceIte] at hNextA ⊢
                have hMapExit : (fArgs.map (symEnvGet env')).map (SymVal.eval bases) =
                    kyberDecB264Args envCtx ab i := by
                  rw [hNextA]
                  simp only [kyberDecB264Args, List.map_cons, List.map_nil, hPtr0]
                  simp only [SymVal.eval, hB1, rHatBase]
                refine BufReaches.done _ _ _ _ ⟨rHat1, by rw [hMapExit], rfl, hLen1, ?_⟩
                intro k
                have hk32 : k.val < 2 * (c + 1) := by omega
                simpa only [hk32, ↓reduceIte] using hChunks1 k
      | _ => rw [hTerm] at hEq; cases hEq
  refine arm64WpPromotedBlock_of_rHatZeta_bufReaches (i := i)
    (nb := 264) (nextArgs := kyberDecB264Args envCtx ab i)
    (P := fun rHat' => ∀ k : Fin 32, (rHat'.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v6 k)))
    hLen ?_ ?_
  · refine hLoop 16 0 (by decide) rfl ((stack.drop (26448 + 512 * i.val)).take 512) ⟨?_, ?_⟩
    · rw [List.length_take, List.length_drop, hLen]; omega
    · intro k
      simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte]
      rw [slice_of_slice (by omega)]
      exact hV5 k
  · intro rHat' hRL' hChunks'
    refine hCont (updateBytes stack (26448 + 512 * i.val) rHat') v6
      (by rw [updateBytes_length (by rw [hRL', hLen]; have := i.isLt; omega), hLen]) hv6Spec ?_ ?_
    · intro k
      have hSl := slice_of_slice (bs := updateBytes stack (26448 + 512 * i.val) rHat')
        (o1 := 26448 + 512 * i.val) (l1 := 512) (o2 := 16 * k.val) (l2 := 16) (by omega)
      rw [← hSl, show (512 : Nat) = rHat'.length from hRL'.symm,
        updateBytes_slice_eq (by rw [hRL', hLen]; have := i.isLt; omega)]
      exact hChunks' k
    · intro idx hLt hOut
      exact updateBytes_getElem?_of_disjoint (by omega) (by omega)

/-- Part 6e.1 (`b264` → `b265`): loads pre-spilled `ro2130` from `[384..400)` with 0 stores. -/
private theorem b264_step_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack : List (BitVec 8)} {i : Fin 4}
    (hLen : stack.length = 34800)
    (hRo2130 : (stack.drop 384).take 16 = cst16_off2130Atom.bytes)
    (hCont : (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 265 (kyberDecB265Args envCtx ab i 0) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 264 (kyberDecB264Args envCtx ab i) regs := by
  let allocaMap : AllocaId → Option SymVal := fun s => if s == 0 then some (.ptr 0 0) else none
  let symEmpty : SymId → Option SymVal := fun _ => none
  let ro2130V : BitVec 128 := word128OfBytesLE cst16_off2130Atom.bytes 0
  let fChunk : Nat → BitVec 128 := fun k => if Nat.beq k 24 then ro2130V else word128OfBytesLE stack (16 * k)
  let sb0 : SymBuf := { base := ab 0, len := 34800, chunk16 := some fChunk }
  let bases0 : Nat → BitVec 64 := symBases [sb0]
  have hSim : ∀ (f : Nat → BitVec 128) (pSh rHat16 zPtr rHat0 i1v : BitVec 64),
      let sb : SymBuf := { base := ab 0, len := 34800, chunk16 := some f }
      runBrChain mlkemV5KyberDec_l1 symEmpty allocaMap 1 264
        [.val (.int .w64 pSh), .val (.int .w64 rHat16), .val (.int .w64 411#64), .ptr 0 14560,
         .val (.int .w64 18426#64), .val (.int .w64 1017#64), .val (.int .w64 zPtr),
         .val (.int .w64 55004#64), .ptr 0 34864, .val (.v128 (dup8x16 62209#16)),
         .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64),
         .val (.int .w64 608#64), .val (.int .w64 8800#64), .val (.int .w64 8859#64),
         .val (.v128 (dup8x16 3329#16)), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
         .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
         .val (.int .w64 rHat0), .val (.int .w64 i1v), .val (.int .w64 64434#64),
         .val (.int .w64 63934#64), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
         .val (.int .w64 64855#64), .val (.int .w64 63994#64)]
        [sb] =
      some (265,
        [.val (.int .w64 (0#64 ||| rHat16)), .val (.int .w64 pSh), .val (.int .w64 rHat16),
         .val (.int .w64 0#64), .val (.int .w64 411#64), .ptr 0 14560,
         .val (.int .w64 18426#64), .val (.int .w64 1017#64), .val (.int .w64 zPtr),
         .val (.int .w64 55004#64), .ptr 0 34864, .val (.v128 (dup8x16 62209#16)),
         .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64),
         .val (.int .w64 608#64), .val (.int .w64 8800#64), .val (.int .w64 8859#64),
         .val (.v128 (f 24)), .val (.v128 (dup8x16 3329#16)),
         .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
         .val (.int .w64 62209#64), .val (.int .w64 20159#64), .val (.int .w64 rHat0),
         .val (.int .w64 i1v), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
         .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 64855#64),
         .val (.int .w64 63994#64)],
        [sb]) := by intro _ _ _ _ _ _; simp only [runBrChain_eq_FE]; rfl
  refine arm64WpPromotedBlock_of_stack_bufReaches
    (nb := 265) (nextArgs := kyberDecB265Args envCtx ab i 0) (P := fun s' => s' = stack) ?_
    (fun s' hEq => by subst hEq; exact hCont)
  have hAlloca0 : ∀ slot sv, allocaMap slot = some sv → sv.eval bases0 = .int .w64 (ab slot) := by
    intro slot sv h; cases slot <;> simp [allocaMap] at h; subst h; rfl
  have hOrig0 : ∀ k, 16 * k + 16 ≤ 34800 →
      (stack.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fChunk k)) := by
    intro k hk
    dsimp only [fChunk]
    by_cases hk24 : Nat.beq k 24 = true
    · simp only [hk24, ↓reduceIte]
      have hkEq : k = 24 := Nat.beq_eq.mp hk24
      subst hkEq
      rw [show 16 * 24 = 384 by decide, hRo2130, val_encodeLE_w128_chunk (by decide)]
      simp [show cst16_off2130Atom.bytes.length = 16 from rfl]
    · simp only [hk24, Bool.false_eq_true, ↓reduceIte]
      exact (val_encodeLE_w128_chunk (by rw [hLen]; exact hk)).symm
  have hM0 : SymBufsMatch [sb0] [.init (ab 0) .full stack] :=
    symBufsMatch_cons
      (by dsimp only [sb0]; rw [← hLen]; exact init_chunk16_noConst (by omega) (by rw [hLen]; exact hOrig0))
      symBufsMatch_nil
  have hF24 : fChunk 24 = ro2130V := rfl
  let pShV : BitVec 64 := ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val)
  let rHat16V : BitVec 64 := ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val)
  let zPtrV : BitVec 64 := envCtx.symAddr 6
  let rHat0V : BitVec 64 := ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)
  let i1vV : BitVec 64 := BitVec.ofNat 64 (i.val + 1)
  have hArgs0 : kyberDecB264Args envCtx ab i =
      ([.val (.int .w64 pShV), .val (.int .w64 rHat16V), .val (.int .w64 411#64), .ptr 0 14560,
        .val (.int .w64 18426#64), .val (.int .w64 1017#64), .val (.int .w64 zPtrV),
        .val (.int .w64 55004#64), .ptr 0 34864, .val (.v128 (dup8x16 62209#16)),
        .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64),
        .val (.int .w64 608#64), .val (.int .w64 8800#64), .val (.int .w64 8859#64),
        .val (.v128 (dup8x16 3329#16)), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
        .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
        .val (.int .w64 rHat0V), .val (.int .w64 i1vV), .val (.int .w64 64434#64),
        .val (.int .w64 63934#64), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
        .val (.int .w64 64855#64), .val (.int .w64 63994#64)].map (SymVal.eval bases0)) := rfl
  have hSym0 : ∀ s sv, symEmpty s = some sv → sv.eval bases0 = .int .w64 (envCtx.symAddr s) :=
    fun _ _ h => nomatch h
  rw [hArgs0]
  refine bufReaches_runBrChain 1 (symBases_agree [sb0]) hSym0 hAlloca0
    (hSim fChunk pShV rHat16V zPtrV rHat0V i1vV) hM0 ?_
  intro m1 hM1
  rcases symBufsMatch_cons_elim hM1 with ⟨c1, mR1, rfl, hMC1, hMR1⟩
  rw [symBufsMatch_nil_elim hMR1]
  rcases hMC1 with ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16_1, hSC8_1, hSCh1⟩
  have hMRec1 : sb0.Matches (.init sb0.base sb0.dq stack1) :=
    ⟨stack1, rfl, hSL1, hSB1, hSCo1, hSC16_1, hSC8_1, hSCh1⟩
  have hLen1 : stack1.length = 34800 := hSL1
  have hStackEq : stack1 = stack := by
    apply List.ext_getElem?
    intro idx
    by_cases hLt : idx < 34800
    · have hMod16 : sb0.len % 16 = 0 := by change 34800 % 16 = 0; decide
      exact stack_getElem?_eq_of_chunk16 hMRec1 rfl hOrig0 hMod16 hLt rfl
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hZeroOr : (0#64 ||| rHat16V) = rHat16V := BitVec.zero_or
  have hB0 : bases0 0 = ab 0 := rfl
  refine BufReaches.done _ _ _ _ ⟨stack1, ?_, rfl, hStackEq⟩
  simp only [List.map_cons, List.map_nil, SymVal.eval, hB0,
    hZeroOr, hF24, kyberDecB265Args, pShV, rHat16V, zPtrV, rHat0V, i1vV, ro2130V,
    Nat.mul_zero, Nat.add_zero]

private theorem b265_step_sim (base0 base1 : BitVec 64) (c : Fin 16)
    (f : Nat → BitVec 128) (pSh rHat16 p14560 x29 rHat0 i1v : BitVec 64) :
    let sb0 : SymBuf := { base := base0, len := 512, chunk16 := some f }
    let sb1 : SymBuf := { base := base1, len := 256, dq := .discarded, constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }
    let roV := word128OfBytesLE cst16_off2130Atom.bytes 0
    let args : List SymVal :=
      [.ptr 0 (16 + 32 * c.val), .val (.int .w64 pSh), .val (.int .w64 rHat16),
       .val (.int .w64 (BitVec.ofNat 64 (8 * c.val))), .val (.int .w64 411#64),
       .val (.int .w64 p14560), .val (.int .w64 18426#64), .val (.int .w64 1017#64),
       .ptr 1 0, .val (.int .w64 55004#64), .val (.int .w64 x29),
       .val (.v128 (dup8x16 62209#16)), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
       .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64),
       .val (.int .w64 8859#64), .val (.v128 roV), .val (.v128 (dup8x16 3329#16)),
       .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
       .val (.int .w64 62209#64), .val (.int .w64 20159#64), .val (.int .w64 rHat0),
       .val (.int .w64 i1v), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
       .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 64855#64),
       .val (.int .w64 63994#64)]
    (mlkemV5KyberDec_l1.blocks[265]?).bind (fun blk =>
    (stepMlKemOpsFast (fun _ => none) (fun _ => none) blk.ops args.reverse [sb0, sb1]).bind fun (env', bs') =>
    match blk.term, bs' with
    | .condBr condVar tBlk tArgs fBlk fArgs, [sb0', sb1'] =>
        let taken := decide (c.val < 15)
        let nextArgs := (if taken then tArgs else fArgs).map (symEnvGet env')
        let wrOk := sb0'.cache16.all fun p => (p.1 == 32 * c.val) || (p.1 == 32 * c.val + 16)
        some (tBlk, fBlk, symEnvGet env' condVar, nextArgs,
          sb0'.len, sb0'.dq, sb0'.chunk16.isSome, wrOk,
          lookupNat sb0'.cache16 (32 * c.val), lookupNat sb0'.cache16 (32 * c.val + 16),
          (sb1'.base, sb1'.len, sb1'.dq, sb1'.constBytes))
    | _, _ => none) =
    some (265, 266, .val (.bool (decide (c.val < 15))),
      (if c.val < 15 then
        [.ptr 0 (16 + 32 * (c.val + 1)), .val (.int .w64 pSh), .val (.int .w64 rHat16),
         .val (.int .w64 (BitVec.ofNat 64 (8 * (c.val + 1)))), .val (.int .w64 411#64),
         .val (.int .w64 p14560), .val (.int .w64 18426#64), .val (.int .w64 1017#64),
         .ptr 1 0, .val (.int .w64 55004#64), .val (.int .w64 x29),
         .val (.v128 (dup8x16 62209#16)), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
         .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64),
         .val (.int .w64 8859#64), .val (.v128 roV), .val (.v128 (dup8x16 3329#16)),
         .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
         .val (.int .w64 62209#64), .val (.int .w64 20159#64), .val (.int .w64 rHat0),
         .val (.int .w64 i1v), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
         .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 64855#64),
         .val (.int .w64 63994#64)]
       else
        [.val (.int .w64 pSh), .val (.int .w64 rHat16), .val (.int .w64 411#64),
         .val (.int .w64 p14560), .val (.int .w64 18426#64), .val (.int .w64 1017#64),
         .ptr 1 0, .val (.int .w64 55004#64), .val (.int .w64 x29),
         .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64),
         .val (.int .w64 608#64), .val (.int .w64 8800#64), .val (.int .w64 8859#64),
         .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
         .val (.int .w64 62209#64), .val (.int .w64 20159#64), .val (.int .w64 rHat0),
         .val (.int .w64 i1v), .val (.int .w64 64434#64), .val (.int .w64 63934#64),
         .val (.int .w64 21438#64), .val (.int .w64 39294#64), .val (.int .w64 64855#64),
         .val (.int .w64 63994#64)]),
      512, .full, true, true,
      some (Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f (2 * c.val)) (f (2 * c.val + 1))
        (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c.val)).1,
      some (Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (f (2 * c.val)) (f (2 * c.val + 1))
        (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c.val)).2,
      (base1, 256, .discarded, some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes)) := by
  simp only [decBlk_eq_tree, stepMlKemOpsFast_ofArgs_eq_FE, opt_bind_map,
    noiseEnvGet_toList, noiseEnvGet_toList_apply]
  fin_cases c <;> rfl

/-- Part 6e.2 (`b265` × 16 → `b266`): in-place FwdNTT Layer 7 (`hwFwdLayer2Pair`) on
    `r_hat[i]` (`[26448 + 512*i .. +512)`). -/
private theorem b265_loop_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack : List (BitVec 8)}
    {v6 : Fin 32 → BitVec 128} {i : Fin 4}
    (hLen : stack.length = 34800)
    (hV6 : ∀ k : Fin 32, (stack.drop (26448 + 512 * i.val + 16 * k.val)).take 16 =
      Val.encodeLE .w128 (.v128 (v6 k)))
    (hCont : ∀ (stack' : List (BitVec 8)) (v7 : Fin 32 → BitVec 128),
      stack'.length = 34800 →
      (∀ (c : Nat) (hc : c < 16),
        (v7 ⟨2 * c, by omega⟩, v7 ⟨2 * c + 1, by omega⟩) =
          Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
            (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩)
            (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c)) →
      (∀ k : Fin 32, (stack'.drop (26448 + 512 * i.val + 16 * k.val)).take 16 =
        Val.encodeLE .w128 (.v128 (v7 k))) →
      (∀ idx < 34800,
        ¬ (26448 + 512 * i.val ≤ idx ∧ idx < 26448 + 512 * i.val + 512) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗
       ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 266 (kyberDecB266Args envCtx ab i) regs) :
    (ptsTo (ab 0) .full stack ∗
     ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 265 (kyberDecB265Args envCtx ab i 0) regs := by
  let v7 : Fin 32 → BitVec 128 := fun k =>
    let pair := Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
      (v6 ⟨2 * (k.val / 2), by omega⟩) (v6 ⟨2 * (k.val / 2) + 1, by omega⟩)
      (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 (k.val / 2))
    if k.val % 2 = 0 then pair.1 else pair.2
  have hv7Spec : ∀ (c : Nat) (hc : c < 16),
      (v7 ⟨2 * c, by omega⟩, v7 ⟨2 * c + 1, by omega⟩) =
        Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
          (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c) := by
    intro c hc
    dsimp only [v7]
    have h1 : (2 * c) / 2 = c := by omega
    have h2 : (2 * c) % 2 = 0 := by omega
    have h3 : (2 * c + 1) / 2 = c := by omega
    have h4 : (2 * c + 1) % 2 ≠ 0 := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte]
  let rHatBase : BitVec 64 := ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)
  have hBaseOff : ∀ n : Nat,
      rHatBase + BitVec.ofNat 64 (16 + 32 * n) = ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val + 32 * n) := by
    intro n
    dsimp only [rHatBase]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  let stepF : Nat → List (BitVec 8) → Prop := fun c rHat =>
    rHat.length = 512 ∧
    ∀ k : Fin 32, (rHat.drop (16 * k.val)).take 16 =
      Val.encodeLE .w128 (.v128 (if k.val < 2 * c then v7 k else v6 k))
  have hPtr0 : ∀ (bs : Nat → BitVec 64) (idx : Nat), (SymVal.ptr idx 0).eval bs = .int .w64 (bs idx) :=
    fun _ _ => rfl
  have hLoop : ∀ (rem : Nat) (c : Nat) (hc : c < 16) (hSum : c + rem = 16) (rHat : List (BitVec 8)),
      stepF c rHat →
      BufReaches (promoteFn mlkemV5KyberDec_l1 Mem2RegPlan.empty)
        envCtx.symAddr ab cfg.tlsBase
        (fun out m' => ∃ rHat' : List (BitVec 8),
          out = .jump 266 (kyberDecB266Args envCtx ab i) regs ∧
          m' = [.init rHatBase .full rHat',
                .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] ∧
          rHat'.length = 512 ∧
          ∀ k : Fin 32, (rHat'.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v7 k)))
        265 (kyberDecB265Args envCtx ab i c) regs
        [.init rHatBase .full rHat,
         .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes]
        arm64BufRawSem := by
    intro rem
    induction rem with
    | zero => intro c hc hSum; omega
    | succ rem' ih =>
      intro c hc hSum rHat ⟨hRL, hChunks⟩
      let cFin : Fin 16 := ⟨c, hc⟩
      let fCur : Nat → BitVec 128 := fun k =>
        if hk : k < 32 then (if k < 2 * c then v7 ⟨k, hk⟩ else v6 ⟨k, hk⟩) else 0#128
      let sb0 : SymBuf := { base := rHatBase, len := 512, chunk16 := some fCur }
      let sb1 : SymBuf := { base := envCtx.symAddr 6, len := 256, dq := .discarded, constBytes := some lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes }
      let bases : Nat → BitVec 64 := symBases [sb0, sb1]
      have hB0 : bases 0 = rHatBase := rfl
      have hB1 : bases 1 = envCtx.symAddr 6 := rfl
      have hOrig : ∀ k, 16 * k + 16 ≤ 512 →
          (rHat.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (fCur k)) := by
        intro k hk
        have hk32 : k < 32 := by omega
        dsimp only [fCur]; simp only [hk32, ↓reduceDIte]
        exact hChunks ⟨k, hk32⟩
      have hM0 : SymBufsMatch [sb0, sb1]
          [.init rHatBase .full rHat,
           .init (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes] :=
        symBufsMatch_cons
          (by dsimp only [sb0]; rw [← hRL]; exact init_chunk16_noConst (by omega) (by rw [hRL]; exact hOrig))
          (symBufsMatch_cons (SymBuf.Matches.init_constBytes (by decide)) symBufsMatch_nil)
      have hSim := b265_step_sim rHatBase (envCtx.symAddr 6) cFin fCur
        (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val))
        (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val))
        (ab 0 + 14560#64) (ab 0 + 34864#64) rHatBase (BitVec.ofNat 64 (i.val + 1))
      rcases Option.bind_eq_some_iff.mp hSim with ⟨blk, hBlk, hSim1⟩
      rcases Option.bind_eq_some_iff.mp hSim1 with ⟨⟨env', bs'⟩, hStep, hEq⟩
      cases hTerm : blk.term with
      | condBr condVar tBlk tArgs fBlk fArgs =>
        rw [hTerm] at hEq
        cases bs' with
        | nil => cases hEq
        | cons sb0' r1 =>
          cases r1 with
          | nil => cases hEq
          | cons sb1' r2 =>
            cases r2 with
            | cons _ _ => cases hEq
            | nil =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hEq
              rcases hEq with ⟨rfl, rfl, hCond, hNextA, hL0', hDq0', hChS0', hWr0', hLo', hHi', hB1', hL1', hDq1', hCo1'⟩
              have hArgsIn : kyberDecB265Args envCtx ab i c =
                  ([.ptr 0 (16 + 32 * cFin.val),
                    .val (.int .w64 (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val))),
                    .val (.int .w64 (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val))),
                    .val (.int .w64 (BitVec.ofNat 64 (8 * cFin.val))),
                    .val (.int .w64 411#64), .val (.int .w64 (ab 0 + 14560#64)),
                    .val (.int .w64 18426#64), .val (.int .w64 1017#64), .ptr 1 0,
                    .val (.int .w64 55004#64), .val (.int .w64 (ab 0 + 34864#64)),
                    .val (.v128 (dup8x16 62209#16)), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
                    .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64),
                    .val (.int .w64 8859#64), .val (.v128 (word128OfBytesLE cst16_off2130Atom.bytes 0)),
                    .val (.v128 (dup8x16 3329#16)), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
                    .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
                    .val (.int .w64 rHatBase), .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))),
                    .val (.int .w64 64434#64), .val (.int .w64 63934#64), .val (.int .w64 21438#64),
                    .val (.int .w64 39294#64), .val (.int .w64 64855#64), .val (.int .w64 63994#64)].map
                      (SymVal.eval bases)) := by
                simp only [kyberDecB265Args, List.map_cons, List.map_nil, hPtr0, symVal_eval_ptr]
                simp only [SymVal.eval, hB0, hB1, cFin]
                simp only [hBaseOff]
                simp only [rHatBase]
              rw [hArgsIn]
              refine bufReaches_condBr_of_stepMlKemOpsFast (symMap := fun _ => none) (allocaMap := fun _ => none)
                hBlk hTerm (symBases_agree [sb0, sb1])
                (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) hStep (by rw [hCond]; rfl) hM0 ?_
              intro m' hM'
              rcases symBufsMatch_cons_elim hM' with ⟨c0', mR1, rfl, hMC0', hMR1⟩
              rcases symBufsMatch_cons_elim hMR1 with ⟨c1', mR2, rfl, hMC1', hMR2⟩
              rw [symBufsMatch_nil_elim hMR2]
              rcases hMC0' with ⟨rHat1, rfl, hRL1, hSB0', hSCo0', hSC16_0', hSC8_0', hSCh0'⟩
              have hBase0' : sb0'.base = rHatBase :=
                (MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep (symBases_agree [sb0, sb1])) 0 sb0' rfl
              have hC1' : c1' = .init (envCtx.symAddr 6) .discarded
                  lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes := by
                rcases hMC1' with ⟨bs1, rfl, _, _, hCo1, _, _, _⟩
                rw [hB1', hDq1', hCo1 _ hCo1']
              rw [hC1', hBase0', hDq0']
              have hLen1 : rHat1.length = 512 := by rw [hRL1, hL0']
              have hChOr0 : ∀ sb, ([sb0, sb1] : List SymBuf)[0]? = some sb →
                  sb.chunk16 = some fCur ∨ sb.chunk16 = none := by
                intro sb h; cases h; exact Or.inl rfl
              have hEndCh0 : sb0'.chunk16 = some fCur :=
                chunk16_eq_some_of_or_none
                  ((stepMlKemOpsFast_preserves_chunk16_or_none blk.ops hStep hChOr0) sb0' rfl) hChS0'
              have hMRec0' : sb0'.Matches (.init sb0'.base sb0'.dq rHat1) :=
                ⟨rHat1, rfl, hRL1, hSB0', hSCo0', hSC16_0', hSC8_0', hSCh0'⟩
              have hPairEq : Decaps768ReencNoiseNttPure.hwFwdLayer2Pair (fCur (2 * c)) (fCur (2 * c + 1))
                  (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c) =
                  (v7 ⟨2 * c, by omega⟩, v7 ⟨2 * c + 1, by omega⟩) := by
                rw [hv7Spec c hc]
                have hA : fCur (2 * c) = v6 ⟨2 * c, by omega⟩ := by
                  dsimp only [fCur]; simp [show 2 * c < 32 by omega]
                have hB : fCur (2 * c + 1) = v6 ⟨2 * c + 1, by omega⟩ := by
                  dsimp only [fCur]; simp [show 2 * c + 1 < 32 by omega, show ¬ (2 * c + 1 < 2 * c) by omega]
                rw [hA, hB]
              have hChunks1 : ∀ k : Fin 32, (rHat1.drop (16 * k.val)).take 16 =
                  Val.encodeLE .w128 (.v128 (if k.val < 2 * (c + 1) then v7 k else v6 k)) := by
                intro k
                by_cases hkLo : k.val = 2 * c
                · have hkEq : k = ⟨2 * c, by omega⟩ := Fin.ext hkLo
                  rw [hkEq]
                  simp only [show 2 * c < 2 * (c + 1) by omega, ↓reduceIte]
                  have hSl := slice16_eq_of_get_cache16 hMRec0' hLo'
                  have hOff : 16 * (2 * c) = 32 * cFin.val := by dsimp only [cFin]; omega
                  rw [hOff, hSl, show cFin.val = c from rfl, hPairEq]
                · by_cases hkHi : k.val = 2 * c + 1
                  · have hkEq : k = ⟨2 * c + 1, by omega⟩ := Fin.ext hkHi
                    rw [hkEq]
                    simp only [show 2 * c + 1 < 2 * (c + 1) by omega, ↓reduceIte]
                    have hSl := slice16_eq_of_get_cache16 hMRec0' hHi'
                    have hOff : 16 * (2 * c + 1) = 32 * cFin.val + 16 := by dsimp only [cFin]; omega
                    rw [hOff, hSl, show cFin.val = c from rfl, hPairEq]
                  · have hNot : (k.val < 2 * (c + 1)) ↔ (k.val < 2 * c) := by omega
                    have hPresK : (rHat1.drop (16 * k.val)).take 16 = (rHat.drop (16 * k.val)).take 16 := by
                      refine list_slice_eq_of_getElem? fun idx ha hb => ?_
                      refine stack_getElem?_eq_of_chunk16 hMRec0' hEndCh0 (by rw [hL0']; exact hOrig)
                        (by rw [hL0']) (by rw [hL0']; omega) ?_
                      refine lookupNat_none_of_all sb0'.cache16 (16 * (idx / 16)) ?_
                      rw [List.all_eq_true]; intro p hp
                      have hP := List.all_eq_true.mp hWr0' p hp
                      simp only [Bool.or_eq_true, beq_iff_eq] at hP
                      simp only [Bool.not_eq_true']
                      exact show (p.1 == 16 * (idx / 16)) = false from beq_false_of_ne (by dsimp only [cFin] at hP; omega)
                    rw [hPresK, hChunks k]; simp only [hNot]
              by_cases hLt15 : c < 15
              · simp only [show cFin.val < 15 from hLt15, decide_true, ↓reduceIte] at hNextA ⊢
                have hMapNext : (tArgs.map (symEnvGet env')).map (SymVal.eval bases) =
                    kyberDecB265Args envCtx ab i (c + 1) := by
                  rw [hNextA]
                  simp only [kyberDecB265Args, List.map_cons, List.map_nil, hPtr0, symVal_eval_ptr]
                  simp only [SymVal.eval, hB0, hB1, cFin]
                  simp only [hBaseOff]
                  simp only [rHatBase]
                rw [hMapNext]
                exact ih (c + 1) (by omega) (by omega) rHat1 ⟨hLen1, hChunks1⟩
              · have hc15 : c = 15 := by omega
                simp only [show ¬ (cFin.val < 15) by dsimp only [cFin]; omega, decide_false,
                  Bool.false_eq_true, ↓reduceIte] at hNextA ⊢
                have hMapExit : (fArgs.map (symEnvGet env')).map (SymVal.eval bases) =
                    kyberDecB266Args envCtx ab i := by
                  rw [hNextA]
                  simp only [kyberDecB266Args, List.map_cons, List.map_nil, hPtr0]
                  simp only [SymVal.eval, hB1, rHatBase]
                refine BufReaches.done _ _ _ _ ⟨rHat1, by rw [hMapExit], rfl, hLen1, ?_⟩
                intro k
                have hk32 : k.val < 2 * (c + 1) := by omega
                simpa only [hk32, ↓reduceIte] using hChunks1 k
      | _ => rw [hTerm] at hEq; cases hEq
  refine arm64WpPromotedBlock_of_rHatZeta_bufReaches (i := i)
    (nb := 266) (nextArgs := kyberDecB266Args envCtx ab i)
    (P := fun rHat' => ∀ k : Fin 32, (rHat'.drop (16 * k.val)).take 16 = Val.encodeLE .w128 (.v128 (v7 k)))
    hLen ?_ ?_
  · refine hLoop 16 0 (by decide) rfl ((stack.drop (26448 + 512 * i.val)).take 512) ⟨?_, ?_⟩
    · rw [List.length_take, List.length_drop, hLen]; omega
    · intro k
      simp only [Nat.mul_zero, Nat.not_lt_zero, ↓reduceIte]
      rw [slice_of_slice (by omega)]
      exact hV6 k
  · intro rHat' hRL' hChunks'
    refine hCont (updateBytes stack (26448 + 512 * i.val) rHat') v7
      (by rw [updateBytes_length (by rw [hRL', hLen]; have := i.isLt; omega), hLen]) hv7Spec ?_ ?_
    · intro k
      have hSl := slice_of_slice (bs := updateBytes stack (26448 + 512 * i.val) rHat')
        (o1 := 26448 + 512 * i.val) (l1 := 512) (o2 := 16 * k.val) (l2 := 16) (by omega)
      rw [← hSl, show (512 : Nat) = rHat'.length from hRL'.symm,
        updateBytes_slice_eq (by rw [hRL', hLen]; have := i.isLt; omega)]
      exact hChunks' k
    · intro idx hLt hOut
      exact updateBytes_getElem?_of_disjoint (by omega) (by omega)

private def hwBarrettRaw8h (v : BitVec 128) : BitVec 128 :=
  simdMla8h v
    (simdSshr8h (simdAdd8h (simdSqdmulh8h v (dup8x16 20159#16)) 5316993114016037027336470557871834112#128) 11)
    323002139300386343124531078118684750591#128

private theorem hwBarrettRaw8h_eq (v : BitVec 128) :
    hwBarrettRaw8h v = Decaps768InvNttPure.hwBarrett8h v := by
  have h1 : (5316993114016037027336470557871834112#128 : BitVec 128) = dup8x16 1024#16 := rfl
  have h2 : (323002139300386343124531078118684750591#128 : BitVec 128) = dup8x16 0xf2ff#16 := rfl
  unfold hwBarrettRaw8h
  rw [h1, h2, simdBarrett8h_eq_mla, Decaps768InvNttPure.hwBarrett8h_eq]

private def kyberDecB266InSymArgs (i : Fin 4) (pSh rHat16 p14560 zPtr x29 : BitVec 64) : List SymVal :=
  [.val (.int .w64 pSh), .val (.int .w64 rHat16), .val (.int .w64 411#64),
   .val (.int .w64 p14560), .val (.int .w64 18426#64), .val (.int .w64 1017#64),
   .val (.int .w64 zPtr), .val (.int .w64 55004#64), .val (.int .w64 x29),
   .val (.int .w64 37463#64), .val (.int .w64 24313#64), .val (.int .w64 732#64),
   .val (.int .w64 608#64), .val (.int .w64 8800#64), .val (.int .w64 8859#64),
   .val (.int .w64 26675#64), .val (.int .w64 63965#64), .val (.int .w64 49373#64),
   .val (.int .w64 62209#64), .val (.int .w64 20159#64), .ptr 0 0,
   .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))), .val (.int .w64 64434#64),
   .val (.int .w64 63934#64), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
   .val (.int .w64 64855#64), .val (.int .w64 63994#64)]

private def kyberDecB266OutSymArgs (i : Fin 4) (pSh rHat16 p14560 zPtr x29 : BitVec 64) : List SymVal :=
  if i.val < 3 then
    [.val (.int .w64 (pSh + 128#64)), .val (.int .w64 (rHat16 + 512#64)),
     .val (.int .w64 411#64), .val (.int .w64 p14560), .val (.int .w64 18426#64),
     .val (.int .w64 1017#64), .val (.int .w64 zPtr), .val (.int .w64 55004#64),
     .val (.int .w64 x29), .val (.int .w64 37463#64), .val (.int .w64 24313#64),
     .val (.int .w64 732#64), .val (.int .w64 608#64), .val (.int .w64 8800#64),
     .val (.int .w64 8859#64), .val (.int .w64 26675#64), .val (.int .w64 63965#64),
     .val (.int .w64 49373#64), .val (.int .w64 62209#64), .val (.int .w64 20159#64),
     .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))), .val (.int .w64 64434#64),
     .val (.int .w64 63934#64), .val (.int .w64 21438#64), .val (.int .w64 39294#64),
     .val (.int .w64 64855#64), .val (.int .w64 63994#64)]
  else [.val (.int .w64 x29)]

private theorem b266_to_b268_sim_0 (base0 : BitVec 64)
    (f : Nat → BitVec 128) (pSh rHat16 p14560 zPtr x29 : BitVec 64) :
    let sb0 : SymBuf := { base := base0, len := 512, chunk16 := some f }
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun _ => none) 2 266
      (kyberDecB266InSymArgs ⟨0, by decide⟩ pSh rHat16 p14560 zPtr x29) [sb0]).bind
      (fun (bMid, aMid, bsMid) =>
      (mlkemV5KyberDec_l1.blocks[268]?).bind fun blk268 =>
      (stepMlKemOpsFast (fun _ => none) (fun _ => none) blk268.ops aMid.reverse bsMid).bind fun (env', bs') =>
      match blk268.term, bs' with
      | .condBr condVar tBlk tArgs fBlk fArgs, [sbEnd] =>
          let nextArgs := tArgs.map (symEnvGet env')
          let outs := (List.finRange 32).map fun k => lookupNat sbEnd.cache16 (16 * k.val)
          some (bMid, tBlk, fBlk, symEnvGet env' condVar, nextArgs, sbEnd.len, sbEnd.dq, outs)
      | _, _ => none) =
    some (268, 243, 269, .val (.bool true),
      kyberDecB266OutSymArgs ⟨0, by decide⟩ pSh rHat16 p14560 zPtr x29,
      512, .full, (List.finRange 32).map fun k => some (hwBarrettRaw8h (f k.val))) := by
  set_option maxRecDepth 8192 in
  simp only [runBrChain_eq_FE, decBlk_eq_tree, stepMlKemOpsFast_ofArgs_eq_FE, opt_bind_map,
    noiseEnvGet_toList, noiseEnvGet_toList_apply]; rfl

private theorem b266_to_b268_sim_1 (base0 : BitVec 64)
    (f : Nat → BitVec 128) (pSh rHat16 p14560 zPtr x29 : BitVec 64) :
    let sb0 : SymBuf := { base := base0, len := 512, chunk16 := some f }
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun _ => none) 2 266
      (kyberDecB266InSymArgs ⟨1, by decide⟩ pSh rHat16 p14560 zPtr x29) [sb0]).bind
      (fun (bMid, aMid, bsMid) =>
      (mlkemV5KyberDec_l1.blocks[268]?).bind fun blk268 =>
      (stepMlKemOpsFast (fun _ => none) (fun _ => none) blk268.ops aMid.reverse bsMid).bind fun (env', bs') =>
      match blk268.term, bs' with
      | .condBr condVar tBlk tArgs fBlk fArgs, [sbEnd] =>
          let nextArgs := tArgs.map (symEnvGet env')
          let outs := (List.finRange 32).map fun k => lookupNat sbEnd.cache16 (16 * k.val)
          some (bMid, tBlk, fBlk, symEnvGet env' condVar, nextArgs, sbEnd.len, sbEnd.dq, outs)
      | _, _ => none) =
    some (268, 243, 269, .val (.bool true),
      kyberDecB266OutSymArgs ⟨1, by decide⟩ pSh rHat16 p14560 zPtr x29,
      512, .full, (List.finRange 32).map fun k => some (hwBarrettRaw8h (f k.val))) := by
  set_option maxRecDepth 8192 in
  simp only [runBrChain_eq_FE, decBlk_eq_tree, stepMlKemOpsFast_ofArgs_eq_FE, opt_bind_map,
    noiseEnvGet_toList, noiseEnvGet_toList_apply]; rfl

private theorem b266_to_b268_sim_2 (base0 : BitVec 64)
    (f : Nat → BitVec 128) (pSh rHat16 p14560 zPtr x29 : BitVec 64) :
    let sb0 : SymBuf := { base := base0, len := 512, chunk16 := some f }
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun _ => none) 2 266
      (kyberDecB266InSymArgs ⟨2, by decide⟩ pSh rHat16 p14560 zPtr x29) [sb0]).bind
      (fun (bMid, aMid, bsMid) =>
      (mlkemV5KyberDec_l1.blocks[268]?).bind fun blk268 =>
      (stepMlKemOpsFast (fun _ => none) (fun _ => none) blk268.ops aMid.reverse bsMid).bind fun (env', bs') =>
      match blk268.term, bs' with
      | .condBr condVar tBlk tArgs fBlk fArgs, [sbEnd] =>
          let nextArgs := tArgs.map (symEnvGet env')
          let outs := (List.finRange 32).map fun k => lookupNat sbEnd.cache16 (16 * k.val)
          some (bMid, tBlk, fBlk, symEnvGet env' condVar, nextArgs, sbEnd.len, sbEnd.dq, outs)
      | _, _ => none) =
    some (268, 243, 269, .val (.bool true),
      kyberDecB266OutSymArgs ⟨2, by decide⟩ pSh rHat16 p14560 zPtr x29,
      512, .full, (List.finRange 32).map fun k => some (hwBarrettRaw8h (f k.val))) := by
  set_option maxRecDepth 8192 in
  simp only [runBrChain_eq_FE, decBlk_eq_tree, stepMlKemOpsFast_ofArgs_eq_FE, opt_bind_map,
    noiseEnvGet_toList, noiseEnvGet_toList_apply]; rfl

private theorem b266_to_b268_sim_3 (base0 : BitVec 64)
    (f : Nat → BitVec 128) (pSh rHat16 p14560 zPtr x29 : BitVec 64) :
    let sb0 : SymBuf := { base := base0, len := 512, chunk16 := some f }
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun _ => none) 2 266
      (kyberDecB266InSymArgs ⟨3, by decide⟩ pSh rHat16 p14560 zPtr x29) [sb0]).bind
      (fun (bMid, aMid, bsMid) =>
      (mlkemV5KyberDec_l1.blocks[268]?).bind fun blk268 =>
      (stepMlKemOpsFast (fun _ => none) (fun _ => none) blk268.ops aMid.reverse bsMid).bind fun (env', bs') =>
      match blk268.term, bs' with
      | .condBr condVar tBlk tArgs fBlk fArgs, [sbEnd] =>
          let nextArgs := fArgs.map (symEnvGet env')
          let outs := (List.finRange 32).map fun k => lookupNat sbEnd.cache16 (16 * k.val)
          some (bMid, tBlk, fBlk, symEnvGet env' condVar, nextArgs, sbEnd.len, sbEnd.dq, outs)
      | _, _ => none) =
    some (268, 243, 269, .val (.bool false),
      kyberDecB266OutSymArgs ⟨3, by decide⟩ pSh rHat16 p14560 zPtr x29,
      512, .full, (List.finRange 32).map fun k => some (hwBarrettRaw8h (f k.val))) := by
  set_option maxRecDepth 8192 in
  simp only [runBrChain_eq_FE, decBlk_eq_tree, stepMlKemOpsFast_ofArgs_eq_FE, opt_bind_map,
    noiseEnvGet_toList, noiseEnvGet_toList_apply]; rfl

private theorem b266_to_b268_sim (base0 : BitVec 64) (i : Fin 4)
    (f : Nat → BitVec 128) (pSh rHat16 p14560 zPtr x29 : BitVec 64) :
    let sb0 : SymBuf := { base := base0, len := 512, chunk16 := some f }
    (runBrChain mlkemV5KyberDec_l1 (fun _ => none) (fun _ => none) 2 266
      (kyberDecB266InSymArgs i pSh rHat16 p14560 zPtr x29) [sb0]).bind
      (fun (bMid, aMid, bsMid) =>
      (mlkemV5KyberDec_l1.blocks[268]?).bind fun blk268 =>
      (stepMlKemOpsFast (fun _ => none) (fun _ => none) blk268.ops aMid.reverse bsMid).bind fun (env', bs') =>
      match blk268.term, bs' with
      | .condBr condVar tBlk tArgs fBlk fArgs, [sbEnd] =>
          let taken := decide (i.val < 3)
          let nextArgs := (if taken then tArgs else fArgs).map (symEnvGet env')
          let outs := (List.finRange 32).map fun k => lookupNat sbEnd.cache16 (16 * k.val)
          some (bMid, tBlk, fBlk, symEnvGet env' condVar, nextArgs,
            sbEnd.len, sbEnd.dq, outs)
      | _, _ => none) =
    some (268, 243, 269, .val (.bool (decide (i.val < 3))),
      kyberDecB266OutSymArgs i pSh rHat16 p14560 zPtr x29,
      512, .full,
      (List.finRange 32).map fun k => some (hwBarrettRaw8h (f k.val))) := by
  fin_cases i
  · exact b266_to_b268_sim_0 base0 f pSh rHat16 p14560 zPtr x29
  · exact b266_to_b268_sim_1 base0 f pSh rHat16 p14560 zPtr x29
  · exact b266_to_b268_sim_2 base0 f pSh rHat16 p14560 zPtr x29
  · exact b266_to_b268_sim_3 base0 f pSh rHat16 p14560 zPtr x29

/-- Part 6f (`b266..b268` → `b243` for `i < 3` / `b269` for `i = 3`): in-place Stage 8 Barrett
    reduction on `r_hat[i]`, closing `kyberEncRHat coins i` via `hwFwdNttBinomialFull_polyVec128`. -/
private theorem b266_to_b243_or_b269_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    {v6 v7 : Fin 32 → BitVec 128} {i : Fin 4}
    (hLen : stack.length = 34800)
    (hV6 : ∀ (c : Nat) (hc : c < 16),
      (v6 ⟨2 * c, by omega⟩, v6 ⟨2 * c + 1, by omega⟩) =
        Decaps768ReencNoiseNttPure.hwFwdLayer4Pair
          (Decaps768ReencNoiseNttPure.hwFwdStages1To5Vecs
            (PolyVec128 (neonCbd2Poly16 (shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])))) ⟨2 * c, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwFwdStages1To5Vecs
            (PolyVec128 (neonCbd2Poly16 (shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])))) ⟨2 * c + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd4 c))
    (hV7 : ∀ (c : Nat) (hc : c < 16),
      (v7 ⟨2 * c, by omega⟩, v7 ⟨2 * c + 1, by omega⟩) =
        Decaps768ReencNoiseNttPure.hwFwdLayer2Pair
          (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩)
          (Decaps768ReencNoiseNttPure.hwZetaTblFwd2 c))
    (hStackV7 : ∀ k : Fin 32, (stack.drop (26448 + 512 * i.val + 16 * k.val)).take 16 =
      Val.encodeLE .w128 (.v128 (v7 k)))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (stack'.drop (26448 + 512 * i.val)).take 512 = Encaps2Defs.poly16ToBytes (kyberEncRHat coins i) →
      (∀ idx < 34800,
        ¬ (26448 + 512 * i.val ≤ idx ∧ idx < 26448 + 512 * i.val + 512) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost
          (if i.val < 3 then 243 else 269)
          (if h : i.val < 3 then kyberDecB243Args envCtx ab ⟨i.val + 1, by omega⟩
           else [.int .w64 (ab 0 + 34864#64)]) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 266 (kyberDecB266Args envCtx ab i) regs := by
  let shI := shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])
  let p0 := neonCbd2Poly16 shI
  have hp0Sz : p0.size = 256 := FromSeedCbdPure.neonCbd2Poly16_size shI
  have hFull := Decaps768ReencNoiseNttPure.hwFwdNttBinomialFull_polyVec128 hp0Sz hV6 hV7
  let rHatBase : BitVec 64 := ab 0 + BitVec.ofNat 64 (26448 + 512 * i.val)
  let f7 : Nat → BitVec 128 := fun k => if hk : k < 32 then v7 ⟨k, hk⟩ else 0#128
  let sb0 : SymBuf := { base := rHatBase, len := 512, chunk16 := some f7 }
  let bases0 : Nat → BitVec 64 := symBases [sb0]
  have hPtr0 : (SymVal.ptr 0 0).eval bases0 = .int .w64 rHatBase := rfl
  refine arm64WpPromotedBlock_of_rHat_bufReaches (i := i) hLen
    (nb := if i.val < 3 then 243 else 269)
    (nextArgs := if h : i.val < 3 then kyberDecB243Args envCtx ab ⟨i.val + 1, by omega⟩
                 else [.int .w64 (ab 0 + 34864#64)])
    (P := fun rHat' => rHat' = Encaps2Defs.poly16ToBytes (kyberEncRHat coins i)) ?_ ?_
  · have hSim := b266_to_b268_sim rHatBase i f7
      (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val))
      (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val))
      (ab 0 + 14560#64) (envCtx.symAddr 6) (ab 0 + 34864#64)
    rcases Option.bind_eq_some_iff.mp hSim with ⟨⟨bMid, aMid, bsMid⟩, hRun2, hSim1⟩
    rcases Option.bind_eq_some_iff.mp hSim1 with ⟨blk268, hBlk268, hSim2⟩
    rcases Option.bind_eq_some_iff.mp hSim2 with ⟨⟨env', bs'⟩, hStep268, hEq⟩
    cases hTerm : blk268.term with
    | condBr condVar tBlk tArgs fBlk fArgs =>
      rw [hTerm] at hEq
      cases bs' with
      | nil => cases hEq
      | cons sbEnd rEnd =>
        cases rEnd with
        | cons _ _ => cases hEq
        | nil =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl, hCond, hNextA, hLEnd, hDqEnd, hOuts⟩
          have hOrig : ∀ k, 16 * k + 16 ≤ 512 →
              (((stack.drop (26448 + 512 * i.val)).take 512).drop (16 * k)).take 16 =
                Val.encodeLE .w128 (.v128 (f7 k)) := by
            intro k hk
            have hk32 : k < 32 := by omega
            dsimp only [f7]; simp only [hk32, ↓reduceDIte]
            rw [slice_of_slice (by omega)]
            exact hStackV7 ⟨k, hk32⟩
          have hSliceLen : ((stack.drop (26448 + 512 * i.val)).take 512).length = 512 := by
            rw [List.length_take, List.length_drop, hLen]; omega
          have hM0_0 : sb0.Matches (.init rHatBase .full ((stack.drop (26448 + 512 * i.val)).take 512)) := by
            have h := init_chunk16_noConst (base := rHatBase) (dq := .full)
              (bs := (stack.drop (26448 + 512 * i.val)).take 512) (f := f7)
              (by rw [hSliceLen]; omega) (by rw [hSliceLen]; exact hOrig)
            simpa only [sb0, hSliceLen] using h
          have hM0 : SymBufsMatch [sb0]
              [.init rHatBase .full ((stack.drop (26448 + 512 * i.val)).take 512)] :=
            symBufsMatch_cons hM0_0 symBufsMatch_nil
          have hArgsIn : kyberDecB266Args envCtx ab i =
              (kyberDecB266InSymArgs i
                (ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val))
                (ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val))
                (ab 0 + 14560#64) (envCtx.symAddr 6) (ab 0 + 34864#64)).map (SymVal.eval bases0) := by
            simp only [kyberDecB266Args, kyberDecB266InSymArgs, List.map_cons, List.map_nil, hPtr0]
            simp only [SymVal.eval, rHatBase]
          rw [hArgsIn]
          have hBasesMid := runBrChain_preserves_bases 2 hRun2 (symBases_agree [sb0])
          have hBasesEnd := MlKemV5BufSim.stepMlKemOpsFast_preserves_bases hStep268 hBasesMid
          refine bufReaches_runBrChain (symMap := fun _ => none) (allocaMap := fun _ => none)
            2 (symBases_agree [sb0]) (fun _ _ h => nomatch h)
            (fun _ _ h => nomatch h) hRun2 hM0 ?_
          intro mMid hMMid
          refine bufReaches_condBr_of_stepMlKemOpsFast (symMap := fun _ => none) (allocaMap := fun _ => none)
            hBlk268 hTerm hBasesMid
            (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) hStep268 (by rw [hCond]; rfl) hMMid ?_
          intro mEnd hMEnd
          rcases symBufsMatch_cons_elim hMEnd with ⟨cEnd, mR, rfl, hMCEnd, hMR⟩
          rw [symBufsMatch_nil_elim hMR]
          rcases hMCEnd with ⟨rHat', rfl, hRL', hSB', hSCo', hSC16', hSC8', hSCh'⟩
          have hBaseEnd : sbEnd.base = rHatBase := hBasesEnd 0 sbEnd rfl
          have hLen' : rHat'.length = 512 := by rw [hRL', hLEnd]
          have hMRec' : sbEnd.Matches (.init sbEnd.base sbEnd.dq rHat') :=
            ⟨rHat', rfl, hRL', hSB', hSCo', hSC16', hSC8', hSCh'⟩
          have hRHatEq : rHat' = Encaps2Defs.poly16ToBytes (kyberEncRHat coins i) := by
            refine poly16ToBytes_eq_of_chunks32 hLen' fun k => ?_
            have hA := congrArg (fun l => l[k.val]?) hOuts
            have hFr : (List.finRange 32)[k.val]? = some k := by
              rw [List.getElem?_eq_getElem (by simp)]; simp
            simp only [List.getElem?_map, hFr, Option.map_some, Option.some.injEq] at hA
            have hSl := slice16_eq_of_get_cache16 hMRec' hA
            rw [hSl, hwBarrettRaw8h_eq]
            have hFk : f7 k.val = v7 k := by dsimp only [f7]; simp [k.isLt]
            rw [hFk]
            have hFullK := congrFun hFull k
            have hBarr : Decaps768InvNttPure.hwBarrett8h (v7 k) =
                (Decaps768InvNttPure.hwStage8Barrett (Vec32.ofFn v7)).get k := by
              fin_cases k <;> rfl
            rw [hBarr, hFullK]; rfl
          by_cases hLt3 : i.val < 3
          · simp only [kyberDecB266OutSymArgs, hLt3, decide_true, ↓reduceIte, ↓reduceDIte] at hNextA ⊢
            have hAdd1 : ab 0 + BitVec.ofNat 64 (30576 + 128 * i.val) + 128#64 =
                ab 0 + BitVec.ofNat 64 (30576 + 128 * (i.val + 1)) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
            have hAdd2 : ab 0 + BitVec.ofNat 64 (26464 + 512 * i.val) + 512#64 =
                ab 0 + BitVec.ofNat 64 (26464 + 512 * (i.val + 1)) := by
              rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 1
            have hOutMap : (tArgs.map (symEnvGet env')).map (SymVal.eval bases0) =
                kyberDecB243Args envCtx ab ⟨i.val + 1, by omega⟩ := by
              rw [hNextA]
              simp only [kyberDecB243Args, List.map_cons, List.map_nil, SymVal.eval, hAdd1, hAdd2]
            exact BufReaches.done _ _ _ _ ⟨rHat', by rw [hOutMap], by rw [hBaseEnd, hDqEnd], hLen', hRHatEq⟩
          · simp only [kyberDecB266OutSymArgs, hLt3, decide_false, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hNextA ⊢
            have hOutMap : (fArgs.map (symEnvGet env')).map (SymVal.eval bases0) =
                [.int .w64 (ab 0 + 34864#64)] := by
              rw [hNextA]; rfl
            exact BufReaches.done _ _ _ _ ⟨rHat', by rw [hOutMap], by rw [hBaseEnd, hDqEnd], hLen', hRHatEq⟩
    | _ => rw [hTerm] at hEq; cases hEq
  · intro rHat' hRL' hEq'
    refine hCont (updateBytes stack (26448 + 512 * i.val) rHat')
      (by rw [updateBytes_length (by rw [hRL', hLen]; have := i.isLt; omega), hLen]) ?_ ?_
    · rw [show (512 : Nat) = rHat'.length from hRL'.symm,
          updateBytes_slice_eq (by rw [hRL', hLen]; have := i.isLt; omega), hEq']
    · intro idx hLt hOut
      exact updateBytes_getElem?_of_disjoint (by omega) (by omega)

/-- Single outer polynomial iteration (`b243..b268` → `b243 (i+1)` / `b269`) computing
    `r_hat[i] = kyberEncRHat coins i` into `[26448 + 512*i .. +512)`. -/
private theorem b243_iter_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)} {i : Fin 4}
    (hLen : stack.length = 34800)
    (hCsts : stackHasDecCbd2Csts stack)
    (hRo2130 : (stack.drop 384).take 16 = cst16_off2130Atom.bytes)
    (hRo2120 : (stack.drop 400).take 16 = cst16_off2120Atom.bytes)
    (hShI : (stack.drop (30576 + 128 * i.val)).take 128 =
      shake256List 128 (coins ++ [BitVec.ofNat 8 i.val]))
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (stack'.drop (26448 + 512 * i.val)).take 512 = Encaps2Defs.poly16ToBytes (kyberEncRHat coins i) →
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2208) →
        ¬ (14560 ≤ idx ∧ idx < 15072) →
        ¬ (26448 + 512 * i.val ≤ idx ∧ idx < 26448 + 512 * i.val + 512) →
        ¬ (34792 ≤ idx ∧ idx < 34800) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗
       ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost
          (if i.val < 3 then 243 else 269)
          (if h : i.val < 3 then kyberDecB243Args envCtx ab ⟨i.val + 1, by omega⟩
           else [.int .w64 (ab 0 + 34864#64)]) regs) :
    (ptsTo (ab 0) .full stack ∗
     ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 243 (kyberDecB243Args envCtx ab i) regs := by
  refine b243_to_b250_wp hLen hCsts hShI ?_
  intro s1 hL1 hP0 hPr1
  have hRo2120_1 : (s1.drop 400).take 16 = cst16_off2120Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => hPr1 j (by omega) (by omega) (by omega) (by omega)]
    exact hRo2120
  refine b250_to_b263_wp hL1 hRo2120_1 hP0 ?_
  intro s2 hL2 hV5 hPr2
  refine b263_loop_wp hL2 hV5 ?_
  intro s3 v6 hL3 hV6Spec hV6Chunks hPr3
  have hRo2130_3 : (s3.drop 384).take 16 = cst16_off2130Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb =>
      (hPr3 j (by omega) (by omega)).trans ((hPr2 j (by omega) (by omega) (by omega)).trans
        (hPr1 j (by omega) (by omega) (by omega) (by omega)))]
    exact hRo2130
  refine b264_step_wp hL3 hRo2130_3 ?_
  refine b265_loop_wp hL3 hV6Chunks ?_
  intro s4 v7 hL4 hV7Spec hV7Chunks hPr4
  refine b266_to_b243_or_b269_wp hL4 hV6Spec hV7Spec hV7Chunks ?_
  intro s5 hL5 hRHatI hPr5
  refine hCont s5 hL5 hRHatI ?_
  intro idx hLt h1 h2 h3 h4
  rw [hPr5 idx hLt h3, hPr4 idx hLt h3, hPr3 idx hLt h3, hPr2 idx hLt (by omega) h3, hPr1 idx hLt h1 h2 h4]

/-- Complete `b240..b268` → `b269` transition: spills the 22 `.rodata` CBD2/NTT shuffle
    constants to `[2208..2560)` and computes `r_hat[0..3]` into `[26448..28496)`. -/
private theorem b240_to_b269_wp
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins : List (BitVec 8)}
    (hLen : stack.length = 34800)
    (hRo2130 : (stack.drop 384).take 16 = cst16_off2130Atom.bytes)
    (hRo2120 : (stack.drop 400).take 16 = cst16_off2120Atom.bytes)
    (hSh0 : (stack.drop 33664).take 128 = shake256List 128 (coins ++ [0#8]))
    (hSh1 : (stack.drop 34016).take 128 = shake256List 128 (coins ++ [1#8]))
    (hSh2 : (stack.drop 33136).take 128 = shake256List 128 (coins ++ [2#8]))
    (hSh3 : (stack.drop 14560).take 128 = shake256List 128 (coins ++ [3#8]))
    (hSh0_1 : (stack.drop 30592).take 16 = ((shake256List 128 (coins ++ [0#8])).drop 16).take 16)
    (hSh0_4 : (stack.drop 30640).take 16 = ((shake256List 128 (coins ++ [0#8])).drop 64).take 16)
    (hSh0_6 : (stack.drop 30672).take 16 = ((shake256List 128 (coins ++ [0#8])).drop 96).take 16)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      stackHasDecCbd2Csts stack' →
      (∀ i : Fin 4, (stack'.drop (26448 + 512 * i.val)).take 512 =
        Encaps2Defs.poly16ToBytes (kyberEncRHat coins i)) →
      (∀ idx < 34800,
        ¬ (1792 ≤ idx ∧ idx < 2560) →
        ¬ (14560 ≤ idx ∧ idx < 15072) →
        ¬ (26448 ≤ idx ∧ idx < 28496) →
        ¬ (30576 ≤ idx ∧ idx < 31088) →
        ¬ (34792 ≤ idx ∧ idx < 34800) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ kyberDecReencNoiseRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 269 [.int .w64 (ab 0 + 34864#64)] regs) :
    (ptsTo (ab 0) .full stack ∗ kyberDecReencNoiseRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 240
        ([.ptrPage 4 0, .ptrPage 5 0, .ptr 0 14560, .ptrPage 11 0, .ptr 0 26448,
          .ptr 0 34864, .val (.v128 (word128OfBytesLE (shake256List 128 (coins ++ [0#8])) 80)),
          .ptrPage 12 0,
          .val (.v128 (word128OfBytesLE (shake256List 128 (coins ++ [0#8])) 112)),
          .ptrPage 2 0, .ptrPage 3 0, .ptrPage 6 0, .ptrPage 7 0, .ptrPage 8 0,
          .ptrPage 9 0, .ptrPage 10 0].map
            (SymVal.eval (kyberDecNoiseBases envCtx ab))) regs := by
  let roRest : SepProp :=
    ptsTo (envCtx.symAddr 23) .discarded cst16_off2210Atom.bytes ∗
    ptsTo (envCtx.symAddr 24) .discarded cst16_off2250Atom.bytes ∗
    ptsTo (envCtx.symAddr 25) .discarded cst16_off2260Atom.bytes ∗
    ptsTo (envCtx.symAddr 26) .discarded cst16_off2270Atom.bytes ∗
    ptsTo (envCtx.symAddr 27) .discarded cst16_off2280Atom.bytes ∗
    ptsTo (envCtx.symAddr 28) .discarded cst16_off2290Atom.bytes ∗
    ptsTo (envCtx.symAddr 29) .discarded cst16_off22a0Atom.bytes ∗
    ptsTo (envCtx.symAddr 30) .discarded cst16_off22b0Atom.bytes ∗
    ptsTo (envCtx.symAddr 31) .discarded cst16_off22c0Atom.bytes ∗
    ptsTo (envCtx.symAddr 32) .discarded cst16_off22d0Atom.bytes ∗
    ptsTo (envCtx.symAddr 33) .discarded cst16_off22e0Atom.bytes ∗
    ptsTo (envCtx.symAddr 34) .discarded cst16_off22f0Atom.bytes ∗
    ptsTo (envCtx.symAddr 35) .discarded cst16_off2300Atom.bytes ∗
    ptsTo (envCtx.symAddr 36) .discarded cst16_off2310Atom.bytes ∗
    ptsTo (envCtx.symAddr 37) .discarded cst16_off21d0Atom.bytes ∗
    ptsTo (envCtx.symAddr 38) .discarded cst16_off21e0Atom.bytes ∗
    ptsTo (envCtx.symAddr 39) .discarded cst16_off21f0Atom.bytes ∗
    ptsTo (envCtx.symAddr 40) .discarded cst16_off2200Atom.bytes ∗
    ptsTo (envCtx.symAddr 41) .discarded cst16_off2220Atom.bytes ∗
    ptsTo (envCtx.symAddr 42) .discarded cst16_off2230Atom.bytes ∗
    ptsTo (envCtx.symAddr 43) .discarded cst16_off2240Atom.bytes ∗
    ptsTo (envCtx.symAddr 44) .discarded cst16_off2320Atom.bytes
  have hSplitRo : ∀ s : List (BitVec 8),
      (ptsTo (ab 0) .full s ∗ kyberDecReencNoiseRoSep envCtx ∗ F) =
      (ptsTo (ab 0) .full s ∗
       ptsTo (envCtx.symAddr 6) .discarded lanon_20fd3809e27370e8d94213001821c248_0Atom.bytes ∗
       (roRest ∗ F)) := by
    intro s; dsimp only [kyberDecReencNoiseRoSep, roRest]; sep_perm
  refine b240_to_b243_wp hLen hSh0 hSh1 hSh2 hSh3 hSh0_1 hSh0_4 hSh0_6 ?_
  intro s0 hL0 hCsts0 hShAll0 hPr0
  rw [hSplitRo]
  have hRo2130_0 : (s0.drop 384).take 16 = cst16_off2130Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => hPr0 j (by omega) (by omega) (by omega)]
    exact hRo2130
  have hRo2120_0 : (s0.drop 400).take 16 = cst16_off2120Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb => hPr0 j (by omega) (by omega) (by omega)]
    exact hRo2120
  refine b243_iter_wp (i := ⟨0, by decide⟩) hL0 hCsts0 hRo2130_0 hRo2120_0 (hShAll0 ⟨0, by decide⟩) ?_
  intro s1 hL1 hR0 hPr1
  simp only [show (0 : Nat) < 3 by decide, ↓reduceIte, ↓reduceDIte]
  have hCsts1 : stackHasDecCbd2Csts s1 :=
    stackHasDecCbd2Csts_of_pres hCsts0 fun j ha hb => hPr1 j (by omega) (by omega) (by omega) (by omega) (by omega)
  have hRo2130_1 : (s1.drop 384).take 16 = cst16_off2130Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := s0) fun j ha hb => hPr1 j (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hRo2130_0
  have hRo2120_1 : (s1.drop 400).take 16 = cst16_off2120Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := s0) fun j ha hb => hPr1 j (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hRo2120_0
  have hSh1_1 : (s1.drop (30576 + 128 * 1)).take 128 = shake256List 128 (coins ++ [1#8]) := by
    rw [list_slice_eq_of_getElem? (ys := s0) fun j ha hb => hPr1 j (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hShAll0 ⟨1, by decide⟩
  refine b243_iter_wp (i := ⟨1, by decide⟩) hL1 hCsts1 hRo2130_1 hRo2120_1 hSh1_1 ?_
  intro s2 hL2 hR1 hPr2
  simp only [show (1 : Nat) < 3 by decide, ↓reduceIte, ↓reduceDIte]
  have hCsts2 : stackHasDecCbd2Csts s2 :=
    stackHasDecCbd2Csts_of_pres hCsts1 fun j ha hb => hPr2 j (by omega) (by omega) (by omega) (by omega) (by omega)
  have hRo2130_2 : (s2.drop 384).take 16 = cst16_off2130Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb => hPr2 j (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hRo2130_1
  have hRo2120_2 : (s2.drop 400).take 16 = cst16_off2120Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb => hPr2 j (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hRo2120_1
  have hSh2_2 : (s2.drop (30576 + 128 * 2)).take 128 = shake256List 128 (coins ++ [2#8]) := by
    rw [list_slice_eq_of_getElem? (ys := s0) fun j ha hb =>
      (hPr2 j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (hPr1 j (by omega) (by omega) (by omega) (by omega) (by omega))]
    exact hShAll0 ⟨2, by decide⟩
  refine b243_iter_wp (i := ⟨2, by decide⟩) hL2 hCsts2 hRo2130_2 hRo2120_2 hSh2_2 ?_
  intro s3 hL3 hR2 hPr3
  simp only [show (2 : Nat) < 3 by decide, ↓reduceIte, ↓reduceDIte]
  have hCsts3 : stackHasDecCbd2Csts s3 :=
    stackHasDecCbd2Csts_of_pres hCsts2 fun j ha hb => hPr3 j (by omega) (by omega) (by omega) (by omega) (by omega)
  have hRo2130_3 : (s3.drop 384).take 16 = cst16_off2130Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := s2) fun j ha hb => hPr3 j (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hRo2130_2
  have hRo2120_3 : (s3.drop 400).take 16 = cst16_off2120Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := s2) fun j ha hb => hPr3 j (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hRo2120_2
  have hSh3_3 : (s3.drop (30576 + 128 * 3)).take 128 = shake256List 128 (coins ++ [3#8]) := by
    rw [list_slice_eq_of_getElem? (ys := s0) fun j ha hb =>
      (hPr3 j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((hPr2 j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
          (hPr1 j (by omega) (by omega) (by omega) (by omega) (by omega)))]
    exact hShAll0 ⟨3, by decide⟩
  refine b243_iter_wp (i := ⟨3, by decide⟩) hL3 hCsts3 hRo2130_3 hRo2120_3 hSh3_3 ?_
  intro s4 hL4 hR3 hPr4
  simp only [show ¬ ((3 : Nat) < 3) by decide, ↓reduceIte, ↓reduceDIte]
  rw [← hSplitRo]
  refine hCont s4 hL4
    (stackHasDecCbd2Csts_of_pres hCsts3 fun j ha hb => hPr4 j (by omega) (by omega) (by omega) (by omega) (by omega))
    ?_ ?_
  · intro idx
    fin_cases idx
    · change (s4.drop (26448 + 512 * 0)).take 512 = Encaps2Defs.poly16ToBytes (kyberEncRHat coins ⟨0, by decide⟩)
      rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb =>
        (hPr4 j (by omega) (by omega) (by omega) (by dsimp only; omega) (by omega)).trans
          ((hPr3 j (by omega) (by omega) (by omega) (by dsimp only; omega) (by omega)).trans
            (hPr2 j (by omega) (by omega) (by omega) (by dsimp only; omega) (by omega)))]
      exact hR0
    · change (s4.drop (26448 + 512 * 1)).take 512 = Encaps2Defs.poly16ToBytes (kyberEncRHat coins ⟨1, by decide⟩)
      rw [list_slice_eq_of_getElem? (ys := s2) fun j ha hb =>
        (hPr4 j (by omega) (by omega) (by omega) (by dsimp only; omega) (by omega)).trans
          (hPr3 j (by omega) (by omega) (by omega) (by dsimp only; omega) (by omega))]
      exact hR1
    · change (s4.drop (26448 + 512 * 2)).take 512 = Encaps2Defs.poly16ToBytes (kyberEncRHat coins ⟨2, by decide⟩)
      rw [list_slice_eq_of_getElem? (ys := s3) fun j ha hb =>
        hPr4 j (by omega) (by omega) (by omega) (by dsimp only; omega) (by omega)]
      exact hR2
    · exact hR3
  · intro idx hLt h1 h2 h3 h4 h5
    rw [hPr4 idx hLt (by omega) h2 (by dsimp only; omega) h5,
        hPr3 idx hLt (by omega) h2 (by dsimp only; omega) h5,
        hPr2 idx hLt (by omega) h2 (by dsimp only; omega) h5,
        hPr1 idx hLt (by omega) h2 (by dsimp only; omega) h5,
        hPr0 idx hLt (by omega) h4]

/-! ## 7. Public Top-Level Phase 6 Theorem (`b238..b287` → `b288`) -/

public section

/-- **Wave 4C Phase 6 (`b238..b287` → `b288`)** of `neon::kyber_decapsulate` on ProofLib V5
    under `keptAllocaPlan 34800`:
    - Copies `atSlice` (`10272` B `A^T || t_hat[0..3] || tailZero32`) from `[14560..24832)` to
      `[4288..14560)` (`memcpy`),
    - Zeroes `ct_reenc` (`1568` B) at `[24832..26400)` (`memset`),
    - Samples and NTT-transforms `r_hat[0..3] = kyberEncRHat coins` into `[26448..28496)`,
    - Samples `e1[0..3] = kyberEncE1 coins` into `[28496..30544)`,
    - Samples `e2 = kyberEncE2 coins` into `[14560..15072)`,
    - Preserves every stack byte outside `kyberDecReencNoiseWritten` byte-for-byte, and
    - Enters block `288` with `kyberDecB288Args (ab 0)` (`[ab 0 + 34864#64]`) and unchanged `regs`. -/
theorem kyberDecV5_reencNoise_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {regs : RegEnv} {stack coins atSlice : List (BitVec 8)}
    (hMemcpy : KyberDecReencMemcpy10272Ok envCtx)
    (hMemset1568 : KyberDecReencMemset1568Ok envCtx)
    (hMemset2048 : KyberDecReencMemset2048Ok envCtx)
    (hKeccak : KyberDecReencKeccak136_1fOk envCtx)
    (hAb : (ab 0).toNat + 34800 ≤ 2 ^ 64)
    (hStackLen : stack.length = 34800)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 2656).take 32 = coins)
    (hAtLen : atSlice.length = 10272)
    (hAt : (stack.drop 14560).take 10272 = atSlice)
    (hRo2130 : (stack.drop 384).take 16 = cst16_off2130Atom.bytes)
    (hRo2120 : (stack.drop 400).take 16 = cst16_off2120Atom.bytes)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 34800 →
      (stack'.drop 4288).take 10272 = atSlice →
      (stack'.drop 24832).take 1568 = List.replicate 1568 0#8 →
      (∀ i : Fin 4, (stack'.drop (26448 + 512 * i.val)).take 512 =
        Encaps2Defs.poly16ToBytes (kyberEncRHat coins i)) →
      (∀ i : Fin 4, (stack'.drop (28496 + 512 * i.val)).take 512 =
        Encaps2Defs.poly16ToBytes (kyberEncE1 coins i)) →
      (stack'.drop 14560).take 512 = Encaps2Defs.poly16ToBytes (kyberEncE2 coins) →
      (∀ idx < 34800, ¬ kyberDecReencNoiseWritten idx → stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ kyberDecReencNoiseRoSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
          (keptAllocaPlan 34800) post tailPost 288 (kyberDecB288Args (ab 0)) regs) :
    (ptsTo (ab 0) .full stack ∗ kyberDecReencNoiseRoSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5KyberDec_l1
        (keptAllocaPlan 34800) post tailPost 238 (kyberDecB238Args (ab 0)) regs := by
  refine b238_wp hMemcpy hMemset1568 hMemset2048 hAb hStackLen hCoinsLen hCoins hAtLen hAt ?_
  intro s1 hL1 hAt1 hCt1 hCoins26400_1 hC0 hC1 hC2 hC3 hPr1
  refine b239_wp hKeccak hAb hL1 hCoinsLen hC0 hC1 hC2 hC3 ?_
  intro s2; dsimp only; intro hL2 hSh0 hSh1 hSh2 hSh3 hSh0_1 hSh0_4 hSh0_6 hPr2
  have hRo2130_2 : (s2.drop 384).take 16 = cst16_off2130Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb =>
      (hPr2 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (hPr1 j (by omega) (by omega) (by omega) (by omega) (by omega))]
    exact hRo2130
  have hRo2120_2 : (s2.drop 400).take 16 = cst16_off2120Atom.bytes := by
    rw [list_slice_eq_of_getElem? (ys := stack) fun j ha hb =>
      (hPr2 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (hPr1 j (by omega) (by omega) (by omega) (by omega) (by omega))]
    exact hRo2120
  refine b240_to_b269_wp hL2 hRo2130_2 hRo2120_2 hSh0 hSh1 hSh2 hSh3 hSh0_1 hSh0_4 hSh0_6 ?_
  intro s3 hL3 hCsts3 hRHat3 hPr3
  have hCoins3 : (s3.drop 26400).take 32 = coins := by
    rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb =>
      (hPr3 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (hPr2 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
    exact hCoins26400_1
  refine b269_wp hMemset2048 hAb hL3 hCoinsLen hCoins3 ?_
  intro s4 hL4 hC4 hC5 hC6 hC7 hPr4
  refine b270_wp hKeccak hAb hL4 hCoinsLen hC4 hC5 hC6 hC7 ?_
  intro s5; dsimp only; intro hL5 hSh4 hSh5_0 hSh5_1 hSh5_4 hSh5_5 hSh5_6 hSh5_7 hSh6 hSh7 hPr5
  have hCsts5 : stackHasDecCbd2Csts s5 :=
    stackHasDecCbd2Csts_of_pres hCsts3 fun j ha hb =>
      (hPr5 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (hPr4 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
  refine b271_to_b280_wp hL5 hCsts5 hSh4 hSh5_0 hSh5_1 hSh5_4 hSh5_5 hSh5_6 hSh5_7 hSh6 hSh7 ?_
  intro s6 hL6 hE1_6 hPr6
  have hCoins6 : (s6.drop 26400).take 32 = coins := by
    rw [list_slice_eq_of_getElem? (ys := s3) fun j ha hb =>
      (hPr6 j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        ((hPr5 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
          (hPr4 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))]
    exact hCoins3
  refine b280_wp hKeccak hAb hL6 hCoinsLen hCoins6 ?_
  intro s7 hL7 hSh8 hPr7
  have hCsts7 : stackHasDecCbd2Csts s7 :=
    stackHasDecCbd2Csts_of_pres hCsts5 fun j ha hb =>
      (hPr7 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
        (hPr6 j (by omega) (by omega) (by omega) (by omega) (by omega))
  have hB281Args :
      ([.val (.int .w64 0#64), .ptr 0 34592, .ptr 0 14560, .ptr 0 34864,
        .val (.v128 0#128)].map (SymVal.eval (kyberDecNoiseBases envCtx ab))) =
      [.int .w64 0#64, .int .w64 (ab 0 + 34592#64), .int .w64 (ab 0 + 14560#64),
       .int .w64 (ab 0 + 34864#64), .v128 0#128] := rfl
  rw [hB281Args]
  refine b281_to_b288_wp hL7 hCsts7 hSh8 ?_
  intro s8 hL8 hE2_8 hPr8
  refine hCont s8 hL8 ?_ ?_ ?_ ?_ hE2_8 ?_
  · rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb =>
      (hPr8 j (by omega) (by omega) (by omega)).trans
      ((hPr7 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hPr6 j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hPr5 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hPr4 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hPr3 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
       (hPr2 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))))]
    exact hAt1
  · rw [list_slice_eq_of_getElem? (ys := s1) fun j ha hb =>
      (hPr8 j (by omega) (by omega) (by omega)).trans
      ((hPr7 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hPr6 j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hPr5 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hPr4 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hPr3 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
       (hPr2 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))))]
    exact hCt1
  · intro i
    rw [list_slice_eq_of_getElem? (ys := s3) fun j ha hb =>
      (hPr8 j (by omega) (by omega) (by omega)).trans
      ((hPr7 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hPr6 j (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      ((hPr5 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
       (hPr4 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))]
    exact hRHat3 i
  · intro i
    rw [list_slice_eq_of_getElem? (ys := s6) fun j ha hb =>
      (hPr8 j (by omega) (by omega) (by omega)).trans
       (hPr7 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))]
    exact hE1_6 i
  · intro idx hLt hNotW
    unfold kyberDecReencNoiseWritten at hNotW
    rw [hPr8 idx hLt (by omega) (by omega),
        hPr7 idx hLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        hPr6 idx hLt (by omega) (by omega) (by omega) (by omega),
        hPr5 idx hLt (by omega) (by omega) (by omega) (by omega) (by omega),
        hPr4 idx hLt (by omega) (by omega) (by omega) (by omega) (by omega),
        hPr3 idx hLt (by omega) (by omega) (by omega) (by omega) (by omega),
        hPr2 idx hLt (by omega) (by omega) (by omega) (by omega) (by omega),
        hPr1 idx hLt (by omega) (by omega) (by omega) (by omega)]

end

end LibsignalBinary.Proofs.Crypto.MlKem.KyberDecV5ReencNoise
