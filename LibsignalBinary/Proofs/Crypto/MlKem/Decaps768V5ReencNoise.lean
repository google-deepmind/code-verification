/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.Tier1.Mem2Reg
public import ProofLib.Arm64.V5.Arm64Bridge
-- proof-setup: allow-public-import
public import GeneratedLean.VDec.MlKemV5Decaps768DecompShards.Meta
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt
-- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem

import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SymEngine
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Common.FastSep

/-!
# ProofLib V5 Verification of `decapsulate_compressed_key` Phase 6 (`b224..b272 -> b273`)

Proves re-encryption noise sampling (`b224..b272 -> b273`) for `mlkemV5Decaps768_l1`
under `keptAllocaPlan 25792`:
- Part A (`b224..b253 -> b254`): copies `t_hat || A^T` (`6176` B) from `[11984..18160)` to
  `[5808..11984)`, zeroes `ct'` (`[18160..19248)`), samples `coins‖0,1,2` via SHAKE-256
  (`keccak2_136_1f`), applies CBD2 + forward binomial NTT, and writes `rHat[0..2]` at
  `[19296, 19808, 20320]`.
- Part B (`b254..b272 -> b273`): samples `coins‖3,4,5,6` via SHAKE-256 (`keccak2_136_1f`),
  applies CBD2, and writes `e1[0..2]` at `[20832, 21344, 21856]` and `e2` at `[11984..12496)`.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxRecDepth 8192

open AsmCore (leBytes128 leBytes64)
open AsmCore.Process (ProcessOutcome)
open AtomSep (Dfrac Entails SepProp emp ptsTo ptsTo_append ptsTo_nil
  pure_sepConj_elim_left pure_sepConj_intro_left sepConj)
open CryptoGames.MLKEM (Poly Poly16 polyNtt samplePolyCbd2 sampleVecCbd2 zeroPoly)
open CryptoGames.SHA3 (shake256List)
open GeneratedLean.VDec.MlKemV5Decaps768Decomp (mlkemV5Decaps768_l1)
open LibsignalBinary.Generated.Crypto
  (libcrux_ml_kem_cst16_off3d0Atom libcrux_ml_kem_cst16_off3e0Atom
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
   libcrux_ml_kem_cst16_off5a0Atom libcrux_ml_kem_cst16_off5b0Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs
  (bytesToPoly16_vec32ToBytes poly16ToBytes poly16ToBytes_bytesToPoly16
   vec32ToBytes vec32ToBytes_length vec32ToBytes_slice16 zetasAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
  (hwCbd2Full_eq_polyVec128 hwCbd2OutVec hwCbd2PartA hwCbd2PartB)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure
  (hwFwdLayer2Pair hwFwdLayer4Pair hwFwdNttBinomialFull_polyVec128 hwFwdStages1To5Vecs
   hwZetaTblFwd2 hwZetaTblFwd4 neonPolyNttBinomial16_cbd2_spec polyBounded16_mono)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sampleVecCbd2_3_getD)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure
  (sampleVecCbd2_sHat_getD)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeon72Pad (memcpyFullV4Spec)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (keccakSlicePairBytes)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim
  (SymBuf SymBufsMatch SymVal arm64WpFuncM_of_stepMlKemOpsFast
   bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
   bufReaches_keptAllocaPlan bufReaches_of_blocks_eq bufReaches_runBrChain
   disjointRange keptAllocaPlan lookupNat runBrChain stepMlKemOp stepMlKemOps
   stepMlKemOpsFast stepMlKemOpsFast_eq stepMlKemOpsFast_preserves_bases
   stepMlKemPure symBases symBases_agree symBufsMatch_cons symBufsMatch_cons_elim
   symBufsMatch_nil symBufsMatch_nil_elim symEnvGet)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16 neonCbd2Poly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (neonPolyNttBinomial16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencNoise

open scoped LibsignalBinary.Proofs.Common.FastSep

open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4
open ProofLib.Core.V5 ProofLib.Arm64.V5

public section

/-- V4 `memset` specification over initialized destination bytes (`sym 1`, `ccId 1`). -/
@[expose] def reencNoiseMemsetFullV4Spec (ccId : CallConvId) (dstBs : List (BitVec 8)) :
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

/-- V4 `keccak2<136, 0x1f>` (`SHAKE-256`) specification for two distinct input buffers
    (`sym 19`, `ccId 3`). -/
@[expose] def reencNoiseKeccak136_1fFullV4Spec (ccId : CallConvId) (outLen : Nat)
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

/-- V4 `keccak2<136, 0x1f>` (`SHAKE-256`) specification for a single aliased input buffer
    (`p0 = p1`, `sym 19`, `ccId 3`). -/
@[expose] def reencNoiseKeccak136_1fSingleFullV4Spec (ccId : CallConvId) (outLen : Nat)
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

/-- External callee assumptions needed by Phase 6 (`b224..b272`):
    `sym 0` = `memcpy` (`ccId 1`), `sym 1` = `memset` (`ccId 1`),
    `sym 19` = `keccak2<136, 0x1f>` (`ccId 3`, two-buffer and single-buffer). -/
structure Decaps768ReencNoiseCallsOk (envCtx : Arm64EnvCtx) : Prop where
  memcpy_ok : ∀ dstBs srcBs : List (BitVec 8),
    envCtx.calls 0 1 (memcpyFullV4Spec 1 .full dstBs srcBs)
  memset_ok : ∀ dstBs : List (BitVec 8),
    envCtx.calls 1 1 (reencNoiseMemsetFullV4Spec 1 dstBs)
  keccak1f_ok : ∀ (outLen : Nat) (p0 p1 : BitVec 64) (msg0 msg1 old0 old1 : List (BitVec 8)),
    envCtx.calls 19 3 (reencNoiseKeccak136_1fFullV4Spec 3 outLen .full .full .full p0 p1 msg0 msg1 old0 old1)
  keccak1fSingle_ok : ∀ (outLen : Nat) (p : BitVec 64) (msg old0 old1 : List (BitVec 8)),
    envCtx.calls 19 3 (reencNoiseKeccak136_1fSingleFullV4Spec 3 outLen .full .full p msg old0 old1)

/-- The 22 `.rodata` 16-byte shuffle constants (`sym 24..45`) read in `b225..b227`. -/
@[expose] def decaps768ReencNoiseRodataSep (envCtx : Arm64EnvCtx) : SepProp :=
  ptsTo (envCtx.symAddr 24) .discarded libcrux_ml_kem_cst16_off4a0Atom.bytes ∗
  ptsTo (envCtx.symAddr 25) .discarded libcrux_ml_kem_cst16_off4e0Atom.bytes ∗
  ptsTo (envCtx.symAddr 26) .discarded libcrux_ml_kem_cst16_off4f0Atom.bytes ∗
  ptsTo (envCtx.symAddr 27) .discarded libcrux_ml_kem_cst16_off500Atom.bytes ∗
  ptsTo (envCtx.symAddr 28) .discarded libcrux_ml_kem_cst16_off510Atom.bytes ∗
  ptsTo (envCtx.symAddr 29) .discarded libcrux_ml_kem_cst16_off520Atom.bytes ∗
  ptsTo (envCtx.symAddr 30) .discarded libcrux_ml_kem_cst16_off530Atom.bytes ∗
  ptsTo (envCtx.symAddr 31) .discarded libcrux_ml_kem_cst16_off540Atom.bytes ∗
  ptsTo (envCtx.symAddr 32) .discarded libcrux_ml_kem_cst16_off550Atom.bytes ∗
  ptsTo (envCtx.symAddr 33) .discarded libcrux_ml_kem_cst16_off560Atom.bytes ∗
  ptsTo (envCtx.symAddr 34) .discarded libcrux_ml_kem_cst16_off570Atom.bytes ∗
  ptsTo (envCtx.symAddr 35) .discarded libcrux_ml_kem_cst16_off580Atom.bytes ∗
  ptsTo (envCtx.symAddr 36) .discarded libcrux_ml_kem_cst16_off460Atom.bytes ∗
  ptsTo (envCtx.symAddr 37) .discarded libcrux_ml_kem_cst16_off590Atom.bytes ∗
  ptsTo (envCtx.symAddr 38) .discarded libcrux_ml_kem_cst16_off470Atom.bytes ∗
  ptsTo (envCtx.symAddr 39) .discarded libcrux_ml_kem_cst16_off5a0Atom.bytes ∗
  ptsTo (envCtx.symAddr 40) .discarded libcrux_ml_kem_cst16_off480Atom.bytes ∗
  ptsTo (envCtx.symAddr 41) .discarded libcrux_ml_kem_cst16_off490Atom.bytes ∗
  ptsTo (envCtx.symAddr 42) .discarded libcrux_ml_kem_cst16_off4b0Atom.bytes ∗
  ptsTo (envCtx.symAddr 43) .discarded libcrux_ml_kem_cst16_off4c0Atom.bytes ∗
  ptsTo (envCtx.symAddr 44) .discarded libcrux_ml_kem_cst16_off4d0Atom.bytes ∗
  ptsTo (envCtx.symAddr 45) .discarded libcrux_ml_kem_cst16_off5b0Atom.bytes

/-- Stack offsets in `alloca 0` (`[0, 25792)`) written during Phase 6 (`b224..b272`).
    Every byte outside `reencNoiseWritten` (including `8..136` `m'`, `136` `sretPtr`,
    `144..176` SIMD constants, `576..608` NTT masks, `2384`/`3472` `ct`, `4624` `K_bar`,
    `4720` `z||ct`, `12496..18160` untouched upper region, and `25744..25776` `K_rej`)
    is preserved byte-for-byte from `b224` to `b273`. -/
@[expose] def reencNoiseWritten (idx : Nat) : Prop :=
  (1616 ≤ idx ∧ idx < 2384) ∨
  (5808 ≤ idx ∧ idx < 12496) ∨
  (18160 ≤ idx ∧ idx < 19281) ∨
  (19296 ≤ idx ∧ idx < 22496) ∨
  (22528 ≤ idx ∧ idx < 22912) ∨
  (24576 ≤ idx ∧ idx < 24704) ∨
  (25104 ≤ idx ∧ idx < 25232) ∨
  (25424 ≤ idx ∧ idx < 25552) ∨
  (25784 ≤ idx ∧ idx < 25792)

/-- Concrete `Poly16` computed for `rHat[i]` (`i : Fin 3`) from `coins`. -/
@[expose] def reencNoiseRHat (coins : List (BitVec 8)) (i : Fin 3) : Poly16 :=
  neonPolyNttBinomial16 (neonCbd2Poly16 (shake256List 128 (coins ++ [BitVec.ofNat 8 i.val])))

/-- Concrete `Poly16` computed for `e1[i]` (`i : Fin 3`) from `coins`. -/
@[expose] def reencNoiseE1 (coins : List (BitVec 8)) (i : Fin 3) : Poly16 :=
  neonCbd2Poly16 (shake256List 128 (coins ++ [BitVec.ofNat 8 (3 + i.val)]))

/-- Concrete `Poly16` computed for `e2` from `coins`. -/
@[expose] def reencNoiseE2 (coins : List (BitVec 8)) : Poly16 :=
  neonCbd2Poly16 (shake256List 128 (coins ++ [6#8]))

/-- Pure correctness of `reencNoiseRHat`, `reencNoiseE1`, and `reencNoiseE2` against the
    ML-KEM-768 functional specification (`sampleVecCbd2` / `polyNtt` / `samplePolyCbd2`). -/
theorem reencNoisePoly_spec {coins : List (BitVec 8)} (hCoins : coins.length = 32) :
    (∀ i : Fin 3,
      (reencNoiseRHat coins i).size = 256 ∧
      PolyBounded16 1664 (reencNoiseRHat coins i) ∧
      PolyBounded16 4095 (reencNoiseRHat coins i) ∧
      PolyRepresents (reencNoiseRHat coins i) (((sampleVecCbd2 3 coins 0).map polyNtt).getD i.val zeroPoly)) ∧
    (∀ i : Fin 3,
      (reencNoiseE1 coins i).size = 256 ∧
      PolyBounded16 2 (reencNoiseE1 coins i) ∧
      PolyRepresents (reencNoiseE1 coins i) ((sampleVecCbd2 3 coins 3).getD i.val zeroPoly)) ∧
    ((reencNoiseE2 coins).size = 256 ∧
     PolyBounded16 2 (reencNoiseE2 coins) ∧
     PolyRepresents (reencNoiseE2 coins) (samplePolyCbd2 (shake256List 128 (coins ++ [6#8])))) := by
  have hR := sampleVecCbd2_sHat_getD hCoins
  have hE := sampleVecCbd2_3_getD hCoins
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · have hstep (b : BitVec 8) :
        let bs := shake256List 128 (coins ++ [b])
        (neonPolyNttBinomial16 (neonCbd2Poly16 bs)).size = 256 ∧
        PolyBounded16 1664 (neonPolyNttBinomial16 (neonCbd2Poly16 bs)) ∧
        PolyBounded16 4095 (neonPolyNttBinomial16 (neonCbd2Poly16 bs)) ∧
        PolyRepresents (neonPolyNttBinomial16 (neonCbd2Poly16 bs)) (polyNtt (samplePolyCbd2 bs)) := by
      intro bs
      have hcbd := neonCbd2Poly16_spec (bs := bs) (by simp [bs, shake256List_length])
      have hntt := neonPolyNttBinomial16_cbd2_spec hcbd.1 hcbd.2 (by simp [samplePolyCbd2])
      exact ⟨hntt.1, hntt.2.1, polyBounded16_mono (by omega) hntt.2.1, hntt.2.2⟩
    fin_cases i
    · simpa [reencNoiseRHat, hR.1] using hstep 0#8
    · simpa [reencNoiseRHat, hR.2.1] using hstep 1#8
    · simpa [reencNoiseRHat, hR.2.2] using hstep 2#8
  · fin_cases i
    · have hcbd := neonCbd2Poly16_spec (bs := shake256List 128 (coins ++ [3#8]))
        (by simp [shake256List_length])
      simpa [reencNoiseE1, hE.1] using And.intro hcbd.1.1 (And.intro hcbd.1 hcbd.2)
    · have hcbd := neonCbd2Poly16_spec (bs := shake256List 128 (coins ++ [4#8]))
        (by simp [shake256List_length])
      simpa [reencNoiseE1, hE.2.1] using And.intro hcbd.1.1 (And.intro hcbd.1 hcbd.2)
    · have hcbd := neonCbd2Poly16_spec (bs := shake256List 128 (coins ++ [5#8]))
        (by simp [shake256List_length])
      simpa [reencNoiseE1, hE.2.2] using And.intro hcbd.1.1 (And.intro hcbd.1 hcbd.2)
  · have hcbd := neonCbd2Poly16_spec (bs := shake256List 128 (coins ++ [6#8]))
      (by simp [shake256List_length])
    exact ⟨hcbd.1.1, hcbd.1, hcbd.2⟩

end

/-! ## 2. Private Pure & Symbolic-Buffer Helpers -/

private theorem bv128_eq_of_lane8 {a b : BitVec 128}
    (h : ∀ e : Fin 16,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 a e =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 b e) : a = b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have he := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) (h ⟨i / 8, by omega⟩)
  simp only [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8,
    BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and] at he
  have hidx : 8 * (i / 8) + i % 8 = i := by omega
  simpa [hidx] using he

private theorem simdDeinterleave4_16b_eq_ld4 (bs64 : List (BitVec 8)) (sIdx : Fin 4) :
    MlKemV5SimdBridgesWave4.simdDeinterleave4_16b sIdx
      (AsmCore.word128OfBytesLE bs64 0) (AsmCore.word128OfBytesLE bs64 16)
      (AsmCore.word128OfBytesLE bs64 32) (AsmCore.word128OfBytesLE bs64 48) =
    AsmCore.simdDeinterleaveReg true 0#2 4 sIdx.val
      (AsmCore.word128OfBytesLE bs64 0) (AsmCore.word128OfBytesLE bs64 16)
      (AsmCore.word128OfBytesLE bs64 32) (AsmCore.word128OfBytesLE bs64 48) := by
  apply bv128_eq_of_lane8
  intro e
  rw [MlKemV5SimdBridgesWave4.lane8_simdDeinterleave4_16b,
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase.lane8_simdDeinterleaveReg_ld4 bs64 sIdx.val sIdx.isLt e]
  by_cases h1 : e.val < 4
  · rw [ite_eq_left h1, LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase.lane8_word128OfBytesLE]
    dsimp only; congr 1; omega
  · rw [ite_eq_right h1]
    by_cases h2 : e.val < 8
    · rw [ite_eq_left h2, LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase.lane8_word128OfBytesLE]
      dsimp only; congr 1; omega
    · rw [ite_eq_right h2]
      by_cases h3 : e.val < 12
      · rw [ite_eq_left h3, LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase.lane8_word128OfBytesLE]
        dsimp only; congr 1; omega
      · rw [ite_eq_right h3, LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase.lane8_word128OfBytesLE]
        dsimp only; congr 1; omega

private def cbd2SpillCacheVars
    (k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
     k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 : BitVec 128) :
    List (Nat × BitVec 128) :=
  [(2032, k5b0), (2048, k5a0), (2064, k590), (2080, k580), (2096, k570), (2112, k560),
   (2128, k550), (2144, k540), (2160, k530), (2176, k520), (2192, k510), (2208, k500),
   (2224, k4f0), (2240, k4d0), (2256, k4a0), (2272, k490), (2288, k480), (2304, k470),
   (2320, k460), (2336, k4e0), (2352, k4c0), (2368, k4b0)]

private def cbd2SpillCache : List (Nat × BitVec 128) :=
  cbd2SpillCacheVars
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)
    (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0)

private def allocaMap0 : AllocaId → Option SymVal
  | 0 => some (.ptr 0 0)
  | _ => none

private def emptySymMap : SymId → Option SymVal := fun _ => none

private def d768BlkTree : ProofLib.Arm64.V4.IdxTree V4Block :=
  MlKemV5SymEngine.idxTreeOfList mlkemV5Decaps768_l1.blocks

private def d768Blk (b : Nat) : V4Block :=
  (d768BlkTree.get? b).getD { params := [], ops := [], term := .unreachable }

private theorem d768Blk_eq_tree (b : Nat) :
    mlkemV5Decaps768_l1.blocks[b]? = d768BlkTree.get? b := by
  simp only [d768BlkTree, MlKemV5SymEngine.get?_idxTreeOfList]

private theorem d768Blocks_len : mlkemV5Decaps768_l1.blocks.length = 369 := by decide

private theorem d768Blk_lookup {b : Nat} (hb : b < 369) :
    mlkemV5Decaps768_l1.blocks[b]? = some (d768Blk b) := by
  have hLt : b < mlkemV5Decaps768_l1.blocks.length := by rw [d768Blocks_len]; exact hb
  simp only [d768Blk, d768BlkTree, MlKemV5SymEngine.get?_idxTreeOfList,
    List.getElem?_eq_getElem hLt, Option.getD_some]

private structure D768Chunk8 (α : Type) where
  a0 : α
  a1 : α
  a2 : α
  a3 : α
  a4 : α
  a5 : α
  a6 : α
  a7 : α

private def D768Chunk8.get {α : Type} (c : D768Chunk8 α) (k : Nat) : α :=
  match k with
  | 0 => c.a0 | 1 => c.a1 | 2 => c.a2 | 3 => c.a3
  | 4 => c.a4 | 5 => c.a5 | 6 => c.a6 | _ => c.a7

private def d768ChunksToList {α : Type} : List (D768Chunk8 α) → List α
  | [] => []
  | c :: rest => c.a0 :: c.a1 :: c.a2 :: c.a3 :: c.a4 :: c.a5 :: c.a6 :: c.a7 :: d768ChunksToList rest

private def d768ChunksGetD {α : Type} (dflt : α) : List (D768Chunk8 α) → Nat → Nat → α
  | [], _, _ => dflt
  | c :: _, 0, m => c.get m
  | _ :: rest, q + 1, m => d768ChunksGetD dflt rest q m

private theorem d768ChunksGetD_eq {α : Type} (dflt : α) :
    ∀ (cs : List (D768Chunk8 α)) (j : Nat),
      d768ChunksGetD dflt cs (Nat.div j 8) (Nat.mod j 8) = (d768ChunksToList cs).getD j dflt
  | [], j => by simp [d768ChunksGetD, d768ChunksToList]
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
        exact d768ChunksGetD_eq dflt rest k

private inductive D768ChunkEnv (α : Type) where
  | c0 (r : List (D768Chunk8 α))
  | c1 (a0 : α) (r : List (D768Chunk8 α))
  | c2 (a0 a1 : α) (r : List (D768Chunk8 α))
  | c3 (a0 a1 a2 : α) (r : List (D768Chunk8 α))
  | c4 (a0 a1 a2 a3 : α) (r : List (D768Chunk8 α))
  | c5 (a0 a1 a2 a3 a4 : α) (r : List (D768Chunk8 α))
  | c6 (a0 a1 a2 a3 a4 a5 : α) (r : List (D768Chunk8 α))
  | c7 (a0 a1 a2 a3 a4 a5 a6 : α) (r : List (D768Chunk8 α))

private def D768ChunkEnv.push {α : Type} (e : D768ChunkEnv α) (v : α) : D768ChunkEnv α :=
  match e with
  | .c0 r => .c1 v r
  | .c1 a0 r => .c2 v a0 r
  | .c2 a0 a1 r => .c3 v a0 a1 r
  | .c3 a0 a1 a2 r => .c4 v a0 a1 a2 r
  | .c4 a0 a1 a2 a3 r => .c5 v a0 a1 a2 a3 r
  | .c5 a0 a1 a2 a3 a4 r => .c6 v a0 a1 a2 a3 a4 r
  | .c6 a0 a1 a2 a3 a4 a5 r => .c7 v a0 a1 a2 a3 a4 a5 r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => .c0 (⟨v, a0, a1, a2, a3, a4, a5, a6⟩ :: r)

private def D768ChunkEnv.pushList {α : Type} (e : D768ChunkEnv α) : List α → D768ChunkEnv α
  | [] => e
  | v :: vs => pushList (e.push v) vs

private def D768ChunkEnv.ofArgs {α : Type} (args : List α) : D768ChunkEnv α :=
  (D768ChunkEnv.c0 []).pushList args

private def D768ChunkEnv.getD {α : Type} (e : D768ChunkEnv α) (i : Nat) (dflt : α) : α :=
  match e with
  | .c0 r => d768ChunksGetD dflt r (Nat.div i 8) (Nat.mod i 8)
  | .c1 a0 r => match i with | 0 => a0 | j + 1 => d768ChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c2 a0 a1 r => match i with | 0 => a0 | 1 => a1 | j + 2 => d768ChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c3 a0 a1 a2 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | j + 3 => d768ChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c4 a0 a1 a2 a3 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | j + 4 => d768ChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c5 a0 a1 a2 a3 a4 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | j + 5 => d768ChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c6 a0 a1 a2 a3 a4 a5 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | j + 6 => d768ChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => match i with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | 5 => a5 | 6 => a6 | j + 7 => d768ChunksGetD dflt r (Nat.div j 8) (Nat.mod j 8)

private def D768ChunkEnv.toList {α : Type} : D768ChunkEnv α → List α
  | .c0 r => d768ChunksToList r
  | .c1 a0 r => a0 :: d768ChunksToList r
  | .c2 a0 a1 r => a0 :: a1 :: d768ChunksToList r
  | .c3 a0 a1 a2 r => a0 :: a1 :: a2 :: d768ChunksToList r
  | .c4 a0 a1 a2 a3 r => a0 :: a1 :: a2 :: a3 :: d768ChunksToList r
  | .c5 a0 a1 a2 a3 a4 r => a0 :: a1 :: a2 :: a3 :: a4 :: d768ChunksToList r
  | .c6 a0 a1 a2 a3 a4 a5 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: d768ChunksToList r
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: d768ChunksToList r

private theorem D768ChunkEnv.toList_push {α : Type} (e : D768ChunkEnv α) (v : α) :
    (e.push v).toList = v :: e.toList := by
  cases e <;> rfl

private theorem D768ChunkEnv.toList_pushList {α : Type} :
    ∀ (e : D768ChunkEnv α) (vs : List α), (e.pushList vs).toList = vs.reverse ++ e.toList
  | _, [] => rfl
  | e, v :: vs => by simp [D768ChunkEnv.pushList, toList_pushList, toList_push, List.reverse_cons, List.append_assoc]

private theorem D768ChunkEnv.toList_ofArgs {α : Type} (args : List α) :
    (D768ChunkEnv.ofArgs args).toList = args.reverse := by
  rw [D768ChunkEnv.ofArgs, toList_pushList]; exact List.append_nil _

private theorem D768ChunkEnv.getD_eq {α : Type} (e : D768ChunkEnv α) (i : Nat) (dflt : α) :
    e.getD i dflt = e.toList.getD i dflt := by
  cases e with
  | c0 _ => exact d768ChunksGetD_eq dflt _ i
  | c1 _ _ => rcases i with _ | j <;> first | rfl | exact d768ChunksGetD_eq dflt _ j
  | c2 _ _ _ => rcases i with _ | _ | j <;> first | rfl | exact d768ChunksGetD_eq dflt _ j
  | c3 _ _ _ _ => rcases i with _ | _ | _ | j <;> first | rfl | exact d768ChunksGetD_eq dflt _ j
  | c4 _ _ _ _ _ => rcases i with _ | _ | _ | _ | j <;> first | rfl | exact d768ChunksGetD_eq dflt _ j
  | c5 _ _ _ _ _ _ => rcases i with _ | _ | _ | _ | _ | j <;> first | rfl | exact d768ChunksGetD_eq dflt _ j
  | c6 _ _ _ _ _ _ _ => rcases i with _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact d768ChunksGetD_eq dflt _ j
  | c7 _ _ _ _ _ _ _ _ => rcases i with _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | exact d768ChunksGetD_eq dflt _ j

private def d768EnvGetFE (fe : D768ChunkEnv SymVal) (v : VarId) : SymVal :=
  fe.getD v (.val (.int .w64 0#64))

private theorem d768EnvGetFE_eq {fe : D768ChunkEnv SymVal} {senv : List SymVal}
    (hE : fe.toList = senv) (v : VarId) : d768EnvGetFE fe v = symEnvGet senv v := by
  rw [← hE]; exact fe.getD_eq v (.val (.int .w64 0#64))

private def strictD768SymVal {β : Type} (sv : SymVal) (k : SymVal → β) : β :=
  match sv with
  | .val v => k (.val v) | .ptr i o => k (.ptr i o)
  | .ptrPage i o => k (.ptrPage i o) | .ptrPageOff i o => k (.ptrPageOff i o)

private def strictD768SymValList {β : Type} : List SymVal → (List SymVal → β) → β
  | [], k => k []
  | sv :: rest, k => strictD768SymVal sv fun sv' => strictD768SymValList rest fun rest' => k (sv' :: rest')

private theorem strictD768SymVal_eq {β : Type} (sv : SymVal) (k : SymVal → β) :
    strictD768SymVal sv k = k sv := by cases sv <;> rfl

private theorem strictD768SymValList_eq {β : Type} (l : List SymVal) (k : List SymVal → β) :
    strictD768SymValList l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons sv rest ih => dsimp only [strictD768SymValList]; rw [strictD768SymVal_eq, ih]

private def strictD768FE {β : Type} (fe : D768ChunkEnv SymVal) (k : D768ChunkEnv SymVal → β) : β :=
  match fe with
  | .c0 r => k (.c0 r) | .c1 a0 r => k (.c1 a0 r)
  | .c2 a0 a1 r => k (.c2 a0 a1 r) | .c3 a0 a1 a2 r => k (.c3 a0 a1 a2 r)
  | .c4 a0 a1 a2 a3 r => k (.c4 a0 a1 a2 a3 r) | .c5 a0 a1 a2 a3 a4 r => k (.c5 a0 a1 a2 a3 a4 r)
  | .c6 a0 a1 a2 a3 a4 a5 r => k (.c6 a0 a1 a2 a3 a4 a5 r)
  | .c7 a0 a1 a2 a3 a4 a5 a6 r => k (.c7 a0 a1 a2 a3 a4 a5 a6 r)

private theorem strictD768FE_eq {β : Type} (fe : D768ChunkEnv SymVal) (k : D768ChunkEnv SymVal → β) :
    strictD768FE fe k = k fe := by cases fe <;> rfl

private def stepMlKemOpFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (fe : D768ChunkEnv SymVal) (sbufs : List SymBuf) :
    Option (D768ChunkEnv SymVal × List SymBuf) :=
  match op with
  | .pure p argVars =>
      (stepMlKemPure symMap allocaMap p (argVars.map (d768EnvGetFE fe))).map fun sv => (fe.push sv, sbufs)
  | .assert condVar =>
      match d768EnvGetFE fe condVar with | .val (.bool true) => some (fe, sbufs) | _ => none
  | .isaRaw id argVars =>
      (MlKemV5BufSim.extractVals (argVars.map (d768EnvGetFE fe))).bind fun vals =>
        (MlKemV5BufSim.evalMlKemRaw id vals).map fun outs => (fe.pushList (outs.map .val), sbufs)
  | .load w addrVar =>
      match d768EnvGetFE fe addrVar with
      | .ptr i off =>
          (sbufs[i]?).bind fun sb => (MlKemV5BufSim.symBufLoad sb w off).map fun v => (fe.push (.val v), sbufs)
      | _ => none
  | .store w addrVar valVar =>
      match d768EnvGetFE fe addrVar with
      | .ptr i off =>
          (sbufs[i]?).bind fun sb =>
            (MlKemV5BufSim.symBufStore sb w off (d768EnvGetFE fe valVar)).map fun sb' => (fe, sbufs.set i sb')
      | _ => none
  | _ => none

private def stepMlKemOpsFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    List Op → D768ChunkEnv SymVal → List SymBuf → Option (D768ChunkEnv SymVal × List SymBuf)
  | [], fe, sbufs => some (fe, sbufs)
  | op :: rest, fe, sbufs =>
      match stepMlKemOpFE symMap allocaMap op fe sbufs with
      | none => none
      | some (fe', sbufs') =>
          match op with
          | .store _ _ _ => MlKemV5BufSim.strictSymBufs sbufs' fun sbufs'' =>
              stepMlKemOpsFE symMap allocaMap rest fe' sbufs''
          | _ => strictD768FE fe' fun fe'' =>
              stepMlKemOpsFE symMap allocaMap rest fe'' sbufs'

private def stepBlockBrFE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf) :
    Option (BlockId × List SymVal × List SymBuf) :=
  match d768BlkTree.get? b with
  | some blk =>
      match blk.term with
      | .br nextBlk nextArgs =>
          match stepMlKemOpsFE symMap allocaMap blk.ops (D768ChunkEnv.ofArgs sargs) sbufs with
          | none => none
          | some (fe', sbufs') =>
              strictD768SymValList (nextArgs.map (d768EnvGetFE fe')) fun a' =>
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

private theorem stepMlKemOpFE_eq
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {op : Op} {fe : D768ChunkEnv SymVal} {senv : List SymVal} {sbufs : List SymBuf}
    (hE : fe.toList = senv) :
    match stepMlKemOpFE symMap allocaMap op fe sbufs, stepMlKemOp symMap allocaMap op senv sbufs with
    | none, none => True
    | some (fe', sb1), some (senv', sb2) => fe'.toList = senv' ∧ sb1 = sb2
    | _, _ => False := by
  have hMap : ∀ vs : List VarId, vs.map (d768EnvGetFE fe) = vs.map (symEnvGet senv) := fun vs =>
    List.map_congr_left fun v _ => d768EnvGetFE_eq hE v
  cases op with
  | pure p argVars =>
      simp only [stepMlKemOpFE, stepMlKemOp, hMap]
      cases stepMlKemPure symMap allocaMap p (argVars.map (symEnvGet senv)) with
      | none => trivial
      | some sv => exact ⟨by rw [D768ChunkEnv.toList_push, hE], rfl⟩
  | assert condVar =>
      simp only [stepMlKemOpFE, stepMlKemOp, d768EnvGetFE_eq hE]
      cases symEnvGet senv condVar with
      | val v => cases v with
        | bool b => cases b with | false => trivial | true => exact ⟨hE, rfl⟩
        | _ => trivial
      | _ => trivial
  | isaRaw id argVars =>
      simp only [stepMlKemOpFE, stepMlKemOp, hMap]
      cases MlKemV5BufSim.extractVals (argVars.map (symEnvGet senv)) with
      | none => trivial
      | some vals =>
          dsimp only [Option.bind]
          cases MlKemV5BufSim.evalMlKemRaw id vals with
          | none => trivial
          | some outs => exact ⟨by rw [D768ChunkEnv.toList_pushList, List.map_reverse, hE], rfl⟩
  | load w addrVar =>
      simp only [stepMlKemOpFE, stepMlKemOp, d768EnvGetFE_eq hE]
      cases symEnvGet senv addrVar with
      | ptr i off =>
          dsimp only
          cases sbufs[i]? with
          | none => trivial
          | some sb =>
              dsimp only [Option.bind]
              cases MlKemV5BufSim.symBufLoad sb w off with
              | none => trivial
              | some v => exact ⟨by rw [D768ChunkEnv.toList_push, hE], rfl⟩
      | _ => trivial
  | store w addrVar valVar =>
      simp only [stepMlKemOpFE, stepMlKemOp, d768EnvGetFE_eq hE]
      cases symEnvGet senv addrVar with
      | ptr i off =>
          dsimp only
          cases sbufs[i]? with
          | none => trivial
          | some sb =>
              dsimp only [Option.bind]
              cases MlKemV5BufSim.symBufStore sb w off (symEnvGet senv valVar) with
              | none => trivial
              | some sb' => exact ⟨hE, rfl⟩
      | _ => trivial
  | _ => trivial

private def D768ChunkEnv.ofList {α : Type} (xs : List α) : D768ChunkEnv α :=
  D768ChunkEnv.ofArgs xs.reverse

private theorem D768ChunkEnv.toList_ofList {α : Type} (xs : List α) :
    (D768ChunkEnv.ofList xs).toList = xs := by
  rw [D768ChunkEnv.ofList, D768ChunkEnv.toList_ofArgs, List.reverse_reverse]

private theorem d768StrictSymBufs_eq {β : Type} (l : List SymBuf) (k : List SymBuf → β) :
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

private theorem stepMlKemOpsFE_sound
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal} :
    ∀ {ops : List Op} {fe fe' : D768ChunkEnv SymVal} {senv : List SymVal} {sbufs sbufs' : List SymBuf},
      fe.toList = senv →
      stepMlKemOpsFE symMap allocaMap ops fe sbufs = some (fe', sbufs') →
      stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (fe'.toList, sbufs')
  | [], fe, fe', senv, sbufs, sbufs', hE, h => by
      cases h; rw [hE]; rfl
  | op :: rest, fe, fe', senv, sbufs, sbufs', hE, h => by
      dsimp only [stepMlKemOpsFE] at h
      have hOp := stepMlKemOpFE_eq (symMap := symMap) (allocaMap := allocaMap) (op := op) (sbufs := sbufs) hE
      cases h1 : stepMlKemOpFE symMap allocaMap op fe sbufs with
      | none => rw [h1] at h; cases h
      | some p1 =>
          rcases p1 with ⟨fe1, sb1⟩; rw [h1] at h hOp
          cases h2 : stepMlKemOp symMap allocaMap op senv sbufs with
          | none => rw [h2] at hOp; exact False.elim hOp
          | some p2 =>
              rcases p2 with ⟨se2, sb2⟩; rw [h2] at hOp; rcases hOp with ⟨hE1, rfl⟩
              rw [stepMlKemOpsFast_eq]; dsimp only [stepMlKemOps]; rw [h2]; dsimp only [Option.bind]
              rw [← stepMlKemOpsFast_eq]
              cases op with
              | store _ _ _ =>
                  dsimp only at h
                  rw [d768StrictSymBufs_eq] at h
                  exact stepMlKemOpsFE_sound hE1 h
              | _ =>
                  dsimp only at h
                  rw [strictD768FE_eq] at h
                  exact stepMlKemOpsFE_sound hE1 h

private theorem stepMlKemOpsFE_ofArgs_elim
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {sargs : List SymVal} {sbufs : List SymBuf}
    {fe' : D768ChunkEnv SymVal} {sbufs' : List SymBuf}
    (h : stepMlKemOpsFE symMap allocaMap ops (D768ChunkEnv.ofArgs sargs) sbufs = some (fe', sbufs')) :
    stepMlKemOpsFast symMap allocaMap ops sargs.reverse sbufs = some (fe'.toList, sbufs') ∧
    (∀ v, symEnvGet fe'.toList v = d768EnvGetFE fe' v) :=
  ⟨stepMlKemOpsFE_sound (D768ChunkEnv.toList_ofArgs sargs) h, fun v => (d768EnvGetFE_eq rfl v).symm⟩

private theorem stepMlKemOpsFE_ofList_elim
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv : List SymVal} {sbufs : List SymBuf}
    {fe' : D768ChunkEnv SymVal} {sbufs' : List SymBuf}
    (h : stepMlKemOpsFE symMap allocaMap ops (D768ChunkEnv.ofList senv) sbufs = some (fe', sbufs')) :
    stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (fe'.toList, sbufs') ∧
    (∀ v, symEnvGet fe'.toList v = d768EnvGetFE fe' v) :=
  ⟨stepMlKemOpsFE_sound (D768ChunkEnv.toList_ofList senv) h, fun v => (d768EnvGetFE_eq rfl v).symm⟩

private theorem runBrChainFE_sound
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal} :
    ∀ {n : Nat} {b bEnd : BlockId} {sargs sargsEnd : List SymVal} {sbufs sbufsEnd : List SymBuf},
      runBrChainFE symMap allocaMap n b sargs sbufs = some (bEnd, sargsEnd, sbufsEnd) →
      runBrChain mlkemV5Decaps768_l1 symMap allocaMap n b sargs sbufs = some (bEnd, sargsEnd, sbufsEnd)
  | 0, _, _, _, _, _, _, h => h
  | n + 1, b, bEnd, sargs, sargsEnd, sbufs, sbufsEnd, h => by
      dsimp only [runBrChainFE] at h
      cases hStep : stepBlockBrFE symMap allocaMap b sargs sbufs with
      | none => rw [hStep] at h; cases h
      | some tri =>
          rcases tri with ⟨b1, a1, s1⟩; rw [hStep] at h
          dsimp only [stepBlockBrFE] at hStep
          have hTree : d768BlkTree.get? b = mlkemV5Decaps768_l1.blocks[b]? := by
            simp only [d768BlkTree, MlKemV5SymEngine.get?_idxTreeOfList]
          rw [hTree] at hStep
          cases hBlk : mlkemV5Decaps768_l1.blocks[b]? with
          | none => rw [hBlk] at hStep; cases hStep
          | some blk =>
              rw [hBlk] at hStep
              dsimp only at hStep
              cases hTerm : blk.term with
              | br nb na =>
                  rw [hTerm] at hStep
                  dsimp only at hStep
                  cases hOps : stepMlKemOpsFE symMap allocaMap blk.ops (D768ChunkEnv.ofArgs sargs) sbufs with
                  | none => rw [hOps] at hStep; cases hStep
                  | some p =>
                      rcases p with ⟨fe', sb'⟩; rw [hOps] at hStep
                      dsimp only at hStep
                      rw [strictD768SymValList_eq, d768StrictSymBufs_eq] at hStep
                      cases hStep
                      obtain ⟨hFast, hGet⟩ := stepMlKemOpsFE_ofArgs_elim hOps
                      dsimp only [runBrChain, MlKemV5BufSim.stepBlockBrFast]
                      rw [hBlk]; dsimp only; rw [hTerm]; dsimp only; rw [hFast]
                      dsimp only [Option.map, Option.bind]
                      rw [show na.map (symEnvGet fe'.toList) = na.map (d768EnvGetFE fe') from
                        List.map_congr_left fun v _ => hGet v]
                      exact runBrChainFE_sound h
              | _ => rw [hTerm] at hStep; cases hStep

private theorem d768EnvGet_toList (fe : D768ChunkEnv SymVal) :
    symEnvGet fe.toList = d768EnvGetFE fe :=
  funext fun v => (d768EnvGetFE_eq rfl v).symm

private theorem stepMlKemOpsFast_ofArgs_of_FE
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {sargs : List SymVal} {sbufs sbufs' : List SymBuf} {fe' : D768ChunkEnv SymVal}
    (h : stepMlKemOpsFE symMap allocaMap ops (D768ChunkEnv.ofArgs sargs) sbufs = some (fe', sbufs')) :
    stepMlKemOpsFast symMap allocaMap ops sargs.reverse sbufs = some (fe'.toList, sbufs') :=
  (stepMlKemOpsFE_ofArgs_elim h).1

private theorem stepMlKemOpFE_map_toList
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (op : Op) (fe : D768ChunkEnv SymVal) (sbufs : List SymBuf) :
    stepMlKemOp symMap allocaMap op fe.toList sbufs =
      (stepMlKemOpFE symMap allocaMap op fe sbufs).map fun p => (p.1.toList, p.2) := by
  have hGet : ∀ v, symEnvGet fe.toList v = d768EnvGetFE fe v := fun v => (d768EnvGetFE_eq rfl v).symm
  have hMap : ∀ vs : List VarId, vs.map (symEnvGet fe.toList) = vs.map (d768EnvGetFE fe) := fun vs =>
    List.map_congr_left fun v _ => hGet v
  cases op with
  | pure p argVars =>
      simp only [stepMlKemOp, stepMlKemOpFE, hMap]
      cases stepMlKemPure symMap allocaMap p (argVars.map (d768EnvGetFE fe)) with
      | none => rfl
      | some sv => simp only [Option.map_some, D768ChunkEnv.toList_push]
  | assert condVar =>
      simp only [stepMlKemOp, stepMlKemOpFE, hGet]
      cases d768EnvGetFE fe condVar with
      | val v => cases v with
        | bool b => cases b <;> rfl
        | _ => rfl
      | _ => rfl
  | isaRaw id argVars =>
      simp only [stepMlKemOp, stepMlKemOpFE, hMap]
      cases MlKemV5BufSim.extractVals (argVars.map (d768EnvGetFE fe)) with
      | none => rfl
      | some vals =>
          dsimp only [Option.bind]
          cases MlKemV5BufSim.evalMlKemRaw id vals with
          | none => rfl
          | some outs => simp only [Option.map_some, D768ChunkEnv.toList_pushList, List.map_reverse]
  | load w addrVar =>
      simp only [stepMlKemOp, stepMlKemOpFE, hGet]
      cases d768EnvGetFE fe addrVar with
      | ptr i off =>
          dsimp only
          cases sbufs[i]? with
          | none => rfl
          | some sb =>
              dsimp only [Option.bind, Option.map]
              cases MlKemV5BufSim.symBufLoad sb w off with
              | none => rfl
              | some v => simp only [D768ChunkEnv.toList_push]
      | _ => rfl
  | store w addrVar valVar =>
      simp only [stepMlKemOp, stepMlKemOpFE, hGet]
      cases d768EnvGetFE fe addrVar with
      | ptr i off =>
          dsimp only
          cases sbufs[i]? with
          | none => rfl
          | some sb =>
              dsimp only [Option.bind, Option.map]
              cases MlKemV5BufSim.symBufStore sb w off (d768EnvGetFE fe valVar) with
              | none => rfl
              | some sb' => rfl
      | _ => rfl
  | _ => rfl

private theorem stepMlKemOpsFast_eq_FE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    ∀ (ops : List Op) (fe : D768ChunkEnv SymVal) (sbufs : List SymBuf),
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
              dsimp only; rw [d768StrictSymBufs_eq]
              exact stepMlKemOpsFast_eq_FE symMap allocaMap rest fe1 sb1
          | _ =>
              dsimp only; rw [strictD768FE_eq]
              exact stepMlKemOpsFast_eq_FE symMap allocaMap rest fe1 sb1

private theorem stepMlKemOpsFast_ofArgs_eq_FE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal)
    (ops : List Op) (sargs : List SymVal) (sbufs : List SymBuf) :
    stepMlKemOpsFast symMap allocaMap ops sargs.reverse sbufs =
      (stepMlKemOpsFE symMap allocaMap ops (D768ChunkEnv.ofArgs sargs) sbufs).map fun p => (p.1.toList, p.2) := by
  rw [← D768ChunkEnv.toList_ofArgs sargs]
  exact stepMlKemOpsFast_eq_FE symMap allocaMap ops (D768ChunkEnv.ofArgs sargs) sbufs

private theorem runBrChain_eq_FE
    (symMap : SymId → Option SymVal) (allocaMap : AllocaId → Option SymVal) :
    ∀ (n : Nat) (b : BlockId) (sargs : List SymVal) (sbufs : List SymBuf),
      runBrChain mlkemV5Decaps768_l1 symMap allocaMap n b sargs sbufs =
        runBrChainFE symMap allocaMap n b sargs sbufs
  | 0, _, _, _ => rfl
  | n + 1, b, sargs, sbufs => by
      dsimp only [runBrChain, runBrChainFE, MlKemV5BufSim.stepBlockBrFast, stepBlockBrFE]
      rw [d768Blk_eq_tree]
      cases d768BlkTree.get? b with
      | none => rfl
      | some blk =>
          dsimp only
          cases blk.term with
          | br nb na =>
              dsimp only
              rw [stepMlKemOpsFast_ofArgs_eq_FE]
              cases stepMlKemOpsFE symMap allocaMap blk.ops (D768ChunkEnv.ofArgs sargs) sbufs with
              | none => dsimp only [Option.map, Option.bind]
              | some p =>
                  rcases p with ⟨fe', sb'⟩
                  dsimp only [Option.map, Option.bind]
                  rw [strictD768SymValList_eq, d768StrictSymBufs_eq, d768EnvGet_toList]
                  exact runBrChain_eq_FE symMap allocaMap n nb (na.map (d768EnvGetFE fe')) sb'
          | _ => dsimp only [Option.map, Option.bind]

private theorem exists_senv_of_fe {P : List SymVal → Prop}
    (h : ∃ fe : D768ChunkEnv SymVal, P fe.toList) : ∃ senv : List SymVal, P senv :=
  let ⟨fe, h⟩ := h; ⟨fe.toList, h⟩

private theorem exists_ab_senv_of_fe {α β : Type} {P : α → β → List SymVal → Prop}
    (h : ∃ (a : α) (b : β) (fe : D768ChunkEnv SymVal), P a b fe.toList) :
    ∃ (a : α) (b : β) (senv : List SymVal), P a b senv :=
  let ⟨a, b, fe, h⟩ := h; ⟨a, b, fe.toList, h⟩

private theorem exists_senv2_of_fe {P : List SymVal → SymBuf → List SymVal → SymBuf → Prop}
    (h : ∃ (fe1 : D768ChunkEnv SymVal) (sb1 : SymBuf) (fe2 : D768ChunkEnv SymVal) (sb2 : SymBuf),
      P fe1.toList sb1 fe2.toList sb2) :
    ∃ senv1 sb1 senv2 sb2, P senv1 sb1 senv2 sb2 :=
  let ⟨fe1, sb1, fe2, sb2, h⟩ := h; ⟨fe1.toList, sb1, fe2.toList, sb2, h⟩

private theorem exists_senv3_of_fe {P : List SymVal → SymBuf → List SymVal → SymBuf → List SymVal → SymBuf → Prop}
    (h : ∃ (fe1 : D768ChunkEnv SymVal) (sb1 : SymBuf) (fe2 : D768ChunkEnv SymVal) (sb2 : SymBuf)
      (fe3 : D768ChunkEnv SymVal) (sb3 : SymBuf), P fe1.toList sb1 fe2.toList sb2 fe3.toList sb3) :
    ∃ senv1 sb1 senv2 sb2 senv3 sb3, P senv1 sb1 senv2 sb2 senv3 sb3 :=
  let ⟨fe1, sb1, fe2, sb2, fe3, sb3, h⟩ := h; ⟨fe1.toList, sb1, fe2.toList, sb2, fe3.toList, sb3, h⟩

private theorem stepMlKemOpsFast_ofList_of_FE
    {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {ops : List Op} {senv : List SymVal} {sbufs sbufs' : List SymBuf} {fe' : D768ChunkEnv SymVal}
    (h : stepMlKemOpsFE symMap allocaMap ops (D768ChunkEnv.ofList senv) sbufs = some (fe', sbufs')) :
    stepMlKemOpsFast symMap allocaMap ops senv sbufs = some (fe'.toList, sbufs') :=
  (stepMlKemOpsFE_ofList_elim h).1

private def listAllRec {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && listAllRec p xs

private theorem listAllRec_eq_all {α : Type} (p : α → Bool) (xs : List α) :
    listAllRec p xs = xs.all p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [listAllRec, List.all_cons, ih]

private theorem exists_chain_sb2_of_proj
    {sm : SymId → Option SymVal} {am : AllocaId → Option SymVal}
    {n : Nat} {bStart bEnd : BlockId} {sargs0 argsEnd : List SymVal} {sbufs0 : List SymBuf}
    {sb0 : SymBuf} {base2 : BitVec 64} {len2 : Nat} {dq2 : Dfrac}
    {α : Type} {proj : SymBuf → α} {projOut : α}
    (h : (runBrChainFE sm am n bStart sargs0 sbufs0).bind (fun (b1, a1, bs1) =>
      match bs1 with
      | [sb0', sb2'] => some (b1, a1, sb0', sb2'.base, sb2'.len, sb2'.dq, proj sb2')
      | _ => none) = some (bEnd, argsEnd, sb0, base2, len2, dq2, projOut)) :
    ∃ sb2',
      runBrChain mlkemV5Decaps768_l1 sm am n bStart sargs0 sbufs0 = some (bEnd, argsEnd, [sb0, sb2']) ∧
      sb2'.base = base2 ∧ sb2'.len = len2 ∧ sb2'.dq = dq2 ∧ proj sb2' = projOut := by
  cases hCh : runBrChainFE sm am n bStart sargs0 sbufs0 with
  | none => rw [hCh] at h; cases h
  | some t =>
    rcases t with ⟨b1, a1, bs1⟩; rw [hCh, Option.bind_some] at h; dsimp only at h
    rcases bs1 with _ | ⟨sb0', _ | ⟨sb2', _ | _⟩⟩
    · cases h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, hProj⟩
      exact ⟨sb2', runBrChainFE_sound hCh, rfl, rfl, rfl, hProj⟩
    · cases h

private theorem exists_chain_fe_sb2_of_proj
    {sm : SymId → Option SymVal} {am : AllocaId → Option SymVal}
    {n : Nat} {bStart bMid : BlockId} {sargs0 : List SymVal} {sbufs0 : List SymBuf}
    {sb0 sb1 : SymBuf} {ops : List Op} {vars1 vars2 : List VarId}
    {condVal : SymVal} {args1 args2 : List SymVal}
    {base2 : BitVec 64} {len2 : Nat} {dq2 : Dfrac}
    {α : Type} {proj : SymBuf → α} {projOut : α}
    (h : (runBrChainFE sm am n bStart sargs0 sbufs0).bind (fun (b1, a1, bs1) =>
      if b1 == bMid then
        (stepMlKemOpsFE sm am ops (D768ChunkEnv.ofArgs a1) bs1).bind fun (fe', bs') =>
          match bs' with
          | [sb0', sb1', sb2'] =>
              some (sb0', sb1', d768EnvGetFE fe' 0, vars1.map (d768EnvGetFE fe'), vars2.map (d768EnvGetFE fe'),
                sb2'.base, sb2'.len, sb2'.dq, proj sb2')
          | _ => none
      else none) = some (sb0, sb1, condVal, args1, args2, base2, len2, dq2, projOut)) :
    ∃ a1 bs1 senv' sb2',
      runBrChain mlkemV5Decaps768_l1 sm am n bStart sargs0 sbufs0 = some (bMid, a1, bs1) ∧
      stepMlKemOpsFast sm am ops a1.reverse bs1 = some (senv', [sb0, sb1, sb2']) ∧
      symEnvGet senv' 0 = condVal ∧
      vars1.map (symEnvGet senv') = args1 ∧
      vars2.map (symEnvGet senv') = args2 ∧
      sb2'.base = base2 ∧ sb2'.len = len2 ∧ sb2'.dq = dq2 ∧ proj sb2' = projOut := by
  cases hCh : runBrChainFE sm am n bStart sargs0 sbufs0 with
  | none => rw [hCh] at h; cases h
  | some t =>
    rcases t with ⟨b1, a1, bs1⟩; rw [hCh, Option.bind_some] at h; dsimp only at h
    split at h
    · rename_i hB
      have hBeq : b1 = bMid := by simpa using hB
      subst hBeq
      cases hSt : stepMlKemOpsFE sm am ops (D768ChunkEnv.ofArgs a1) bs1 with
      | none => rw [hSt] at h; cases h
      | some p =>
        rcases p with ⟨fe', bs'⟩; rw [hSt, Option.bind_some] at h; dsimp only at h
        rcases bs' with _ | ⟨sb0', _ | ⟨sb1', _ | ⟨sb2', _ | _⟩⟩⟩
        · cases h
        · cases h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hProj⟩
          obtain ⟨hFast, hGet⟩ := stepMlKemOpsFE_ofArgs_elim hSt
          exact ⟨a1, bs1, fe'.toList, sb2', runBrChainFE_sound hCh, hFast,
            hGet 0, List.map_congr_left fun v _ => hGet v, List.map_congr_left fun v _ => hGet v,
            rfl, rfl, rfl, hProj⟩
        · cases h
    · cases h

private theorem exists_fe_sb2_of_proj2
    {sm : SymId → Option SymVal} {am : AllocaId → Option SymVal}
    {ops : List Op} {sargs : List SymVal} {sbufs : List SymBuf} {sb0 sb1 : SymBuf}
    {vars1 vars2 : List VarId} {condVal : SymVal} {args1 args2 : List SymVal}
    {base2 : BitVec 64} {len2 : Nat} {dq2 : Dfrac} {ch2 : Option (Nat → BitVec 128)}
    {pred : Nat → Bool} {α β : Type} {p1 : SymBuf → α} {p2 : SymBuf → β} {o1 : α} {o2 : β}
    (h : (stepMlKemOpsFE sm am ops (D768ChunkEnv.ofArgs sargs) sbufs).bind (fun (fe', bs') =>
      match bs' with
      | [sb0', sb1', sb2'] =>
          some (sb0', sb1', d768EnvGetFE fe' 0, vars1.map (d768EnvGetFE fe'), vars2.map (d768EnvGetFE fe'),
            sb2'.base, sb2'.len, sb2'.dq, sb2'.chunk16,
            listAllRec (fun p => pred p.1) sb2'.cache16, p1 sb2', p2 sb2')
      | _ => none) = some (sb0, sb1, condVal, args1, args2, base2, len2, dq2, ch2, true, o1, o2)) :
    ∃ senv' sb2',
      stepMlKemOpsFast sm am ops sargs.reverse sbufs = some (senv', [sb0, sb1, sb2']) ∧
      symEnvGet senv' 0 = condVal ∧
      vars1.map (symEnvGet senv') = args1 ∧
      vars2.map (symEnvGet senv') = args2 ∧
      sb2'.base = base2 ∧ sb2'.len = len2 ∧ sb2'.dq = dq2 ∧ sb2'.chunk16 = ch2 ∧
      (sb2'.cache16.all fun p => pred p.1) = true ∧ p1 sb2' = o1 ∧ p2 sb2' = o2 := by
  cases hSt : stepMlKemOpsFE sm am ops (D768ChunkEnv.ofArgs sargs) sbufs with
  | none => rw [hSt] at h; cases h
  | some p =>
    rcases p with ⟨fe', bs'⟩; rw [hSt, Option.bind_some] at h; dsimp only at h
    rcases bs' with _ | ⟨sb0', _ | ⟨sb1', _ | ⟨sb2', _ | _⟩⟩⟩
    · cases h
    · cases h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hAll, h1, h2⟩
      obtain ⟨hFast, hGet⟩ := stepMlKemOpsFE_ofArgs_elim hSt
      exact ⟨fe'.toList, sb2', hFast, hGet 0,
        List.map_congr_left fun v _ => hGet v, List.map_congr_left fun v _ => hGet v,
        rfl, rfl, rfl, rfl, by rw [← listAllRec_eq_all]; exact hAll, h1, h2⟩
    · cases h

private def b272Ops : List Op := (d768Blk 272).ops

private def hwCbd2RowDup (lo hi ah : BitVec 128) : Fin 8 → BitVec 128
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

private theorem hwCbd2RowDup_eq (lo hi ah : BitVec 128) (c : Fin 8) :
    hwCbd2RowDup lo hi ah c =
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwCbd2Row lo hi ah c := by
  have h1 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xff03#16 =
      0xff03ff03ff03ff03ff03ff03ff03ff03#128 := by decide +kernel
  have h2 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xffc3#16 =
      0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 := by decide +kernel
  have h3 : LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xfff3#16 =
      0xfff3fff3fff3fff3fff3fff3fff3fff3#128 := by decide +kernel
  fin_cases c <;> simp only [hwCbd2RowDup,
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwCbd2Row, h1, h2, h3]

private def hwCbd2TrVars
    (k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
     k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 : BitVec 128)
    (r0 r1 r2 r3 r4 r5 r6 r7 : BitVec 128) : Fin 8 → BitVec 128
  | ⟨0, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h r0 r1) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r2 r3 k4a0) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r4 r5 k4c0) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r6 r7 k4b0) 3)) 1)
  | ⟨1, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h r0 r1) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h r2 r3) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r4 r5 k4e0) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r6 r7 k4d0) 3)) 1)
  | ⟨2, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r0 r1 k4f0) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h r2 r3) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h r4 r5) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r6 r7 k500) 3)) 1)
  | ⟨3, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r0 r1 k510) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h r2 r3) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r4 r5 k520) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip1_8h r6 r7) 3)) 1)
  | ⟨4, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h r0 r1) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r2 r3 k530) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h r4 r5) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r6 r7 k540) 3)) 1)
  | ⟨5, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r0 r1 k550) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h r2 r3) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn2_8h r4 r5) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r6 r7 k560) 3)) 1)
  | ⟨6, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r0 r1 k580) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r2 r3 k570) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h r4 r5) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTrn1_8h r6 r7) 3)) 1)
  | ⟨_ + 7, _⟩ => LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r0 r1 k5a0) 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r2 r3 k590) 1)) 1
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns32
          (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdTbl2_16b r4 r5 k5b0) 3
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdZip2_8h r6 r7) 3)) 1)

private def hwCbd2PartBVars (e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3 : BitVec 128)
    (k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
     k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 : BitVec 128)
    (m : Fin 16) : BitVec 128 :=
  let s0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e0 o0
  let lo0 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp1_8h s0 s1
  let hi0 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp2_8h s0 s1
  let ah0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn2_8h
    (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e0 o0) e1 o1
  let lo1 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp1_8h s2 s3
  let hi1 := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp2_8h s2 s3
  let ah1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn2_8h
    (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e2 o2) e3 o3
  let row := hwCbd2RowDup
  let tr := hwCbd2TrVars k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
    k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0
  if h : m.val < 8 then
    tr (row lo0 hi0 ah0 0) (row lo0 hi0 ah0 1) (row lo0 hi0 ah0 2) (row lo0 hi0 ah0 3)
       (row lo0 hi0 ah0 4) (row lo0 hi0 ah0 5) (row lo0 hi0 ah0 6) (row lo0 hi0 ah0 7) ⟨m.val, h⟩
  else
    tr (row lo1 hi1 ah1 0) (row lo1 hi1 ah1 1) (row lo1 hi1 ah1 2) (row lo1 hi1 ah1 3)
       (row lo1 hi1 ah1 4) (row lo1 hi1 ah1 5) (row lo1 hi1 ah1 6) (row lo1 hi1 ah1 7) ⟨m.val - 8, by omega⟩

private theorem checkMem2Reg_decaps768_local :
    checkMem2Reg mlkemV5Decaps768_l1 (keptAllocaPlan 25792) = true := by
  have hAllocas : mlkemV5Decaps768_l1.allocas = [{ size := 25792, align := 16 }] := rfl
  simp only [checkMem2Reg, checkPlanValid, checkPlanLayout, checkEntryAbs, keptAllocaPlan,
    hAllocas, List.isEmpty_nil, ↓reduceIte, Bool.and_true, List.all_nil, List.zipIdx_nil]
  decide

private theorem leBytes128_eq_encodeLE (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = leBytes128 v := rfl

private theorem leBytes128_length (x : BitVec 128) : (leBytes128 x).length = 16 := rfl

private theorem extract8_of_extract64 (x : BitVec 128) (a b : Nat) (hb : b + 8 ≤ 64) :
    (x.extractLsb' a 64).extractLsb' b 8 = x.extractLsb' (a + b) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, show b + i < 64 by omega, decide_true, Bool.true_and, Nat.add_assoc]

private theorem leBytes128_getElem_eq_lane8 (x : BitVec 128) (k : Fin 16) :
    (leBytes128 x)[k.val]'(by rw [leBytes128_length]; exact k.isLt) =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane8 x k := by
  match k with
  | ⟨0, _⟩ => exact extract8_of_extract64 x 0 0 (by decide)
  | ⟨1, _⟩ => exact extract8_of_extract64 x 0 8 (by decide)
  | ⟨2, _⟩ => exact extract8_of_extract64 x 0 16 (by decide)
  | ⟨3, _⟩ => exact extract8_of_extract64 x 0 24 (by decide)
  | ⟨4, _⟩ => exact extract8_of_extract64 x 0 32 (by decide)
  | ⟨5, _⟩ => exact extract8_of_extract64 x 0 40 (by decide)
  | ⟨6, _⟩ => exact extract8_of_extract64 x 0 48 (by decide)
  | ⟨7, _⟩ => exact extract8_of_extract64 x 0 56 (by decide)
  | ⟨8, _⟩ => exact extract8_of_extract64 x 64 0 (by decide)
  | ⟨9, _⟩ => exact extract8_of_extract64 x 64 8 (by decide)
  | ⟨10, _⟩ => exact extract8_of_extract64 x 64 16 (by decide)
  | ⟨11, _⟩ => exact extract8_of_extract64 x 64 24 (by decide)
  | ⟨12, _⟩ => exact extract8_of_extract64 x 64 32 (by decide)
  | ⟨13, _⟩ => exact extract8_of_extract64 x 64 40 (by decide)
  | ⟨14, _⟩ => exact extract8_of_extract64 x 64 48 (by decide)
  | ⟨15, _⟩ => exact extract8_of_extract64 x 64 56 (by decide)
  | ⟨_ + 16, h⟩ => exact absurd h (by omega)

private theorem bv64_add_off_le {b : BitVec 64} {off len : Nat}
    (hAb : b.toNat + 25792 ≤ 2 ^ 64) (hBnd : off + len ≤ 25792) (hOff : off < 25792) :
    (b + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem slice_length_eq {s : List (BitVec 8)} {off len : Nat}
    (h : off + len ≤ s.length) : ((s.drop off).take len).length = len := by
  rw [List.length_take_of_le (by rw [List.length_drop]; omega)]

private theorem leBytes128_word128OfBytesLE {bs : List (BitVec 8)} {off : Nat}
    (h : off + 16 ≤ bs.length) :
    leBytes128 (AsmCore.word128OfBytesLE bs off) = (bs.drop off).take 16 := by
  apply List.ext_getElem
  · rw [leBytes128_length]; simp; omega
  · intro i hi1 hi2
    have hi : i < 16 := by rw [leBytes128_length] at hi1; exact hi1
    rw [leBytes128_getElem_eq_lane8 _ ⟨i, hi⟩,
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase.lane8_word128OfBytesLE]
    simp [List.getD, show off + i < bs.length by omega]

private def isReencNoiseWritten16 (off : Nat) : Bool :=
  Nat.beq (off % 16) 0 &&
  ((Nat.ble 1616 off && Nat.blt off 2384) ||
   (Nat.ble 5808 off && Nat.blt off 12496) ||
   (Nat.ble 18160 off && Nat.blt off 19280) ||
   (Nat.ble 19296 off && Nat.blt off 22496) ||
   (Nat.ble 22528 off && Nat.blt off 22912) ||
   (Nat.ble 24576 off && Nat.blt off 24704) ||
   (Nat.ble 25104 off && Nat.blt off 25232) ||
   (Nat.ble 25424 off && Nat.blt off 25552))

private theorem isReencNoiseWritten16_sound {off : Nat} (h : isReencNoiseWritten16 off = true) :
    off % 16 = 0 ∧ ∀ j < 16, reencNoiseWritten (off + j) := by
  simp only [isReencNoiseWritten16, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Nat.ble_eq, Nat.blt_eq] at h
  refine ⟨h.1, fun j hj => ?_⟩
  have h16 := h.1
  unfold reencNoiseWritten
  rcases h.2 with (((((((h0 | h1) | h2) | h3) | h4) | h5) | h6) | h7)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))

private theorem lookupNat_mem {α : Type} :
    ∀ {l : List (Nat × α)} {k : Nat} {v : α}, lookupNat l k = some v → (k, v) ∈ l
  | [], _, _, h => by simp [lookupNat] at h
  | (k0, v0) :: rest, k, v, h => by
      dsimp only [lookupNat] at h
      by_cases hk : Nat.beq k0 k = true
      · rw [hk] at h; cases h
        have : k0 = k := Nat.eq_of_beq_eq_true hk
        subst this; exact List.mem_cons_self
      · simp only [hk] at h
        exact List.mem_cons_of_mem _ (lookupNat_mem h)

private theorem symBuf_preserves_outside_pred {L : Nat} (hL16 : L % 16 = 0)
    {P : Nat → Prop} {isW16 : Nat → Bool}
    (hSound : ∀ {off}, isW16 off = true → off % 16 = 0 ∧ ∀ j < 16, P (off + j))
    {base : BitVec 64} {s0 s1 : List (BitVec 8)} {sb : SymBuf}
    (hLen0 : s0.length = L)
    (hSbLen : sb.len = L)
    (hChunk : sb.chunk16 = some (fun k => AsmCore.word128OfBytesLE s0 (16 * k)))
    (hM : sb.Matches (.init base .full s1))
    (hCacheW : (sb.cache16.all fun p => isW16 p.1) = true) :
    s1.length = L ∧
    (∀ idx < L, ¬ P idx → s1[idx]? = s0[idx]?) := by
  rcases hM with ⟨bs, hEq, hLen, _, _, _, _, hCh⟩
  injection hEq with _ _ hBsEq
  subst hBsEq
  rw [hSbLen] at hLen
  refine ⟨hLen, fun idx hIdx hNotW => ?_⟩
  let k := idx / 16
  let r := idx % 16
  have hr : r < 16 := Nat.mod_lt _ (by omega)
  have h16k : 16 * k + 16 ≤ L := by omega
  have hMiss : lookupNat sb.cache16 (16 * k) = none := by
    cases hLk : lookupNat sb.cache16 (16 * k) with
    | none => rfl
    | some v =>
      have hMem := lookupNat_mem hLk
      have hW := hSound (List.all_eq_true.mp hCacheW _ hMem)
      have hBad := hW.2 r hr
      have hEqIdx : 16 * k + r = idx := by omega
      rw [hEqIdx] at hBad
      exact absurd hBad hNotW
  have hSlice := hCh _ k hChunk hMiss (by rw [hSbLen]; exact h16k)
  rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)] at hSlice
  have hGet := congrArg (fun l : List (BitVec 8) => l[r]?) hSlice
  simp only [List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop] at hGet
  have hEqIdx : 16 * k + r = idx := by omega
  simpa [hEqIdx] using hGet

private theorem symBuf_preserves_outside {L : Nat} (hL16 : L % 16 = 0)
    {base : BitVec 64} {s0 s1 : List (BitVec 8)} {sb : SymBuf}
    (hLen0 : s0.length = L)
    (hSbLen : sb.len = L)
    (hChunk : sb.chunk16 = some (fun k => AsmCore.word128OfBytesLE s0 (16 * k)))
    (hM : sb.Matches (.init base .full s1))
    (hCacheW : (sb.cache16.all fun p => isReencNoiseWritten16 p.1) = true) :
    s1.length = L ∧
    (∀ idx < L, ¬ reencNoiseWritten idx → s1[idx]? = s0[idx]?) :=
  symBuf_preserves_outside_pred hL16 isReencNoiseWritten16_sound hLen0 hSbLen hChunk hM hCacheW

private theorem slice16_eq_of_slices {L off : Nat} {s : List (BitVec 8)} {vecs : Fin 32 → BitVec 128}
    (hLen : s.length = L) (hOff : off + 512 ≤ L)
    (hSlices : ∀ k : Fin 32, (s.drop (off + 16 * k.val)).take 16 = leBytes128 (vecs k)) :
    (s.drop off).take 512 = vec32ToBytes vecs := by
  apply List.ext_getElem
  · simp [vec32ToBytes_length]; omega
  · intro i hi1 hi2
    have hi : i < 512 := by simpa [vec32ToBytes_length] using hi2
    let k : Fin 32 := ⟨i / 16, by omega⟩
    let r := i % 16
    have hr : r < 16 := Nat.mod_lt _ (by omega)
    have hL := congrArg (fun l : List (BitVec 8) => l[r]?) (hSlices k)
    have hR := congrArg (fun l : List (BitVec 8) => l[r]?) (vec32ToBytes_slice16 vecs k)
    have hEq := hL.trans hR.symm
    simp only [List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop] at hEq
    have hIdx : 16 * k.val + r = i := by simp [k, r]; omega
    have hIdx2 : off + 16 * k.val + r = off + i := by omega
    rw [hIdx, hIdx2] at hEq
    simp only [List.getElem?_eq_getElem (show off + i < s.length by omega),
      List.getElem?_eq_getElem (show i < (vec32ToBytes vecs).length by rw [vec32ToBytes_length]; exact hi),
      Option.some.injEq] at hEq
    simpa [List.getElem_take, List.getElem_drop] using hEq

private theorem poly16ToBytes_of_slices16 {L off : Nat} {s : List (BitVec 8)} {p : Poly16}
    (hLen : s.length = L) (hOff : off + 512 ≤ L) (hp : p.size = 256)
    (hSlices : ∀ k : Fin 32,
      (s.drop (off + 16 * k.val)).take 16 =
        leBytes128 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p k)) :
    (s.drop off).take 512 = poly16ToBytes p := by
  rw [slice16_eq_of_slices hLen hOff hSlices]
  have h1 := poly16ToBytes_bytesToPoly16
    (vec32ToBytes_length (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p))
  rw [bytesToPoly16_vec32ToBytes,
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.vec128ToPoly16_polyVec128 hp] at h1
  exact h1.symm

private def cbd2CstInStack (s : List (BitVec 8)) : Prop :=
  ∀ p ∈ cbd2SpillCache, (s.drop p.1).take 16 = leBytes128 p.2

private theorem symBuf_matches_chunk16 {L : Nat} (hBnd : L ≤ 2 ^ 64)
    {base : BitVec 64} {s : List (BitVec 8)} (hLen : s.length = L) :
    ({ base := base, len := L, dq := .full,
       chunk16 := some (fun k => AsmCore.word128OfBytesLE s (16 * k)) } : SymBuf).Matches
      (.init base .full s) := by
  refine ⟨s, rfl, hLen, by omega, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro f k hf _ hk
    cases hf
    dsimp only at hk
    rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)]

private theorem symBuf_matches_const {L : Nat} (hBnd : L ≤ 2 ^ 64)
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (hLen : bs.length = L) :
    ({ base := base, len := L, dq := dq, constBytes := some bs } : SymBuf).Matches
      (.init base dq bs) := by
  refine ⟨bs, rfl, hLen, by omega, ?_, ?_, ?_, ?_⟩
  · intro cb h; cases h; rfl
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h

private theorem symBuf_matches_chunk16_cbd2 {L : Nat} (hL16 : L % 16 = 0) (hL2384 : 2384 ≤ L)
    (hLBnd : L ≤ 2 ^ 64) {base : BitVec 64} {s : List (BitVec 8)}
    (hLen : s.length = L) (hCst : cbd2CstInStack s) :
    SymBuf.Matches
      { base := base, len := L, dq := .full,
        chunk16 := some (fun k => AsmCore.word128OfBytesLE s (16 * k)),
        cache16 := cbd2SpillCache }
      (.init base .full s) := by
  refine ⟨s, rfl, hLen, hLBnd, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro off v hLk
    have hMem := lookupNat_mem hLk
    have hSl := hCst (off, v) hMem
    have hAlign : off % 16 = 0 ∧ off + 16 ≤ 2384 := by
      simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
        ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    exact ⟨hAlign.1, by dsimp only; omega, hSl⟩
  · intro _ _ h; cases h
  · intro f k hCh _ hLt
    dsimp only at hCh hLt
    injection hCh with hf; subst hf
    rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)]

private theorem symBuf_matches_bytes128 {base : BitVec 64} {bs : List (BitVec 8)}
    (hLen : bs.length = 128) :
    SymBuf.Matches
      { base := base, len := 128, dq := .full,
        constBytes := some bs,
        cache16 := [(0, AsmCore.word128OfBytesLE bs 0), (16, AsmCore.word128OfBytesLE bs 16),
                    (32, AsmCore.word128OfBytesLE bs 32), (48, AsmCore.word128OfBytesLE bs 48),
                    (64, AsmCore.word128OfBytesLE bs 64), (80, AsmCore.word128OfBytesLE bs 80),
                    (96, AsmCore.word128OfBytesLE bs 96), (112, AsmCore.word128OfBytesLE bs 112)] }
      (.init base .full bs) := by
  refine ⟨bs, rfl, hLen, show 128 ≤ 2 ^ 64 by decide, ?_, ?_, ?_, ?_⟩
  · intro cb hCb; cases hCb; rfl
  · intro off v hLk
    dsimp only at hLk ⊢
    have hMem := lookupNat_mem hLk
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hMem
    rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by decide, by decide, (leBytes128_word128OfBytesLE (by omega)).symm⟩
  · intro _ _ h; cases h
  · intro _ _ h _ _; cases h

private theorem runBrChain_preserves_bases {fn : V4Fn} {symMap : SymId → Option SymVal}
    {allocaMap : AllocaId → Option SymVal} {bases : Nat → BitVec 64} :
    ∀ (n : Nat) {b bEnd : BlockId} {sargs sargsEnd : List SymVal} {sbufs sbufsEnd : List SymBuf},
      runBrChain fn symMap allocaMap n b sargs sbufs = some (bEnd, sargsEnd, sbufsEnd) →
      (∀ i sb, sbufs[i]? = some sb → sb.base = bases i) →
      ∀ i sb, sbufsEnd[i]? = some sb → sb.base = bases i
  | 0, _, _, _, _, _, _, hRun, hB => by cases hRun; exact hB
  | n + 1, b, _, sargs, _, sbufs, _, hRun, hB => by
      simp only [runBrChain, Option.bind_eq_some_iff] at hRun
      rcases hRun with ⟨⟨b1, a1, s1⟩, hStep, hRest⟩
      dsimp only [MlKemV5BufSim.stepBlockBrFast] at hStep
      cases hBlk : fn.blocks[b]? with
      | none => rw [hBlk] at hStep; cases hStep
      | some blk =>
        rw [hBlk] at hStep; dsimp only at hStep
        cases hTerm : blk.term <;> rw [hTerm] at hStep <;> try cases hStep
        simp only [Option.map_eq_some_iff] at hStep
        rcases hStep with ⟨⟨e', s'⟩, hOps, hEq⟩
        cases hEq
        exact runBrChain_preserves_bases n hRest (stepMlKemOpsFast_preserves_bases hOps hB)

private theorem word128OfBytesLE_take64 {bs : List (BitVec 8)} (hLen : bs.length = 128)
    {off : Nat} (hOff : off + 16 ≤ 64) :
    AsmCore.word128OfBytesLE (bs.take 64) off = AsmCore.word128OfBytesLE bs off := by
  apply bv128_eq_of_lane8; intro e
  rw [LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase.lane8_word128OfBytesLE,
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase.lane8_word128OfBytesLE]
  simp [List.getD, show off + e.val < 64 by omega, show off + e.val < bs.length by omega]

private theorem word128OfBytesLE_drop64 {bs : List (BitVec 8)} (hLen : bs.length = 128)
    {off : Nat} (hOff : off + 16 ≤ 64) :
    AsmCore.word128OfBytesLE (bs.drop 64) off = AsmCore.word128OfBytesLE bs (64 + off) := by
  apply bv128_eq_of_lane8; intro e
  rw [LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase.lane8_word128OfBytesLE,
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase.lane8_word128OfBytesLE]
  simp only [List.getD, List.getElem?_drop]
  have h1 : 64 + (off + e.val) = 64 + off + e.val := by omega
  rw [h1]

private theorem hwCbd2RowDup_fun_eq :
    hwCbd2RowDup = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwCbd2Row := by
  funext a b c d; exact hwCbd2RowDup_eq a b c d

private theorem hwCbd2TrVars_fun_eq :
    hwCbd2TrVars
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0) =
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwTranspose8x8 := by
  funext r0 r1 r2 r3 r4 r5 r6 r7 k
  match k with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

private theorem hwCbd2PartBVars_eq_hwCbd2PartB (e0 o0 e1 o1 e2 o2 e3 o3 : BitVec 128) (m : Fin 16) :
    let s0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e0 o0
    let s1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e1 o1
    let s2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e2 o2
    let s3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e3 o3
    hwCbd2PartBVars e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0) m =
    hwCbd2PartB
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp1_8h s0 s1)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp2_8h s0 s1)
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn2_8h
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e0 o0) e1 o1)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp1_8h s2 s3)
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdUzp2_8h s2 s3)
      (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn2_8h
        (LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e2 o2) e3 o3) m := by
  intro s0 s1 s2 s3
  dsimp only [hwCbd2PartBVars, hwCbd2PartB]
  rw [hwCbd2RowDup_fun_eq, hwCbd2TrVars_fun_eq]

private theorem hwCbd2PartBVars_eq_hwCbd2OutVec (bs64 : List (BitVec 8)) (m : Fin 16) :
    let c0 := AsmCore.word128OfBytesLE bs64 0
    let c1 := AsmCore.word128OfBytesLE bs64 16
    let c2 := AsmCore.word128OfBytesLE bs64 32
    let c3 := AsmCore.word128OfBytesLE bs64 48
    let t1 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c0 c1 c2 c3
    let t2 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c0 c1 c2 c3
    let t3 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c0 c1 c2 c3
    let t4 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c0 c1 c2 c3
    let w4_7 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)
    let w0_3 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)
    let w12_15 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)
    let w8_11 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)
    let m55 := 0x55555555555555555555555555555555#128
    let e0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w0_3 1 &&& m55
    let o0 := w0_3 &&& m55
    let e1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w4_7 1 &&& m55
    let o1 := w4_7 &&& m55
    let e2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w8_11 1 &&& m55
    let o2 := w8_11 &&& m55
    let e3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w12_15 1 &&& m55
    let o3 := w12_15 &&& m55
    let s1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e1 o1
    let s2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e2 o2
    let s3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e3 o3
    hwCbd2PartBVars e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0) m =
    hwCbd2OutVec bs64 m := by
  intro c0 c1 c2 c3 t1 t2 t3 t4 w4_7 w0_3 w12_15 w8_11 m55 e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
  refine (hwCbd2PartBVars_eq_hwCbd2PartB e0 o0 e1 o1 e2 o2 e3 o3 m).trans ?_
  dsimp only [hwCbd2OutVec, hwCbd2PartA, e0, o0, e1, o1, e2, o2, e3, o3, w0_3, w4_7, w8_11, w12_15, m55,
    t1, t2, t3, t4, c0, c1, c2, c3]
  rw [simdDeinterleave4_16b_eq_ld4 bs64 0, simdDeinterleave4_16b_eq_ld4 bs64 1,
      simdDeinterleave4_16b_eq_ld4 bs64 2, simdDeinterleave4_16b_eq_ld4 bs64 3]
  rfl

private theorem ptsTo_split_slice {base : BitVec 64} {s : List (BitVec 8)} {off len : Nat}
    (hBound : off + len ≤ s.length) (hBnd64 : s.length ≤ 2 ^ 64) :
    ptsTo base .full s =
      (ptsTo base .full (s.take off) ∗
       ptsTo (base + BitVec.ofNat 64 off) .full ((s.drop off).take len) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) .full (s.drop (off + len))) := by
  rw [AtomSep.ptsTo_split_prefix (n := off) (by omega) hBnd64]
  have h1 := AtomSep.ptsTo_split_prefix (addr := base + BitVec.ofNat 64 off) (dq := .full)
    (bs := s.drop off) (n := len) (by simp; omega) (by simp; omega)
  rw [h1, List.drop_drop]
  have hAddr : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
    bv_omega
  rw [hAddr]

private def sliceReplace (s u : List (BitVec 8)) (off : Nat) : List (BitVec 8) :=
  s.take off ++ u ++ s.drop (off + u.length)

private theorem sliceReplace_length {s u : List (BitVec 8)} {off : Nat}
    (hBound : off + u.length ≤ s.length) :
    (sliceReplace s u off).length = s.length := by
  simp [sliceReplace]; omega

private theorem sliceReplace_self {s u : List (BitVec 8)} {off : Nat}
    (hBound : off + u.length ≤ s.length) :
    ((sliceReplace s u off).drop off).take u.length = u := by
  simp [sliceReplace, Nat.min_eq_left (by omega : off ≤ s.length)]

private theorem sliceReplace_getElem?_outside {s u : List (BitVec 8)} {off idx : Nat}
    (hBound : off + u.length ≤ s.length)
    (hOut : idx < off ∨ off + u.length ≤ idx) :
    (sliceReplace s u off)[idx]? = s[idx]? := by
  unfold sliceReplace
  rcases hOut with hLt | hGe
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt hLt]
  · rw [List.getElem?_append_right (by simp; omega)]
    have h1 : idx - (List.take off s ++ u).length = idx - (off + u.length) := by simp; omega
    rw [h1, List.getElem?_drop]
    congr 1; omega

private theorem ptsTo_append_eq {base : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hLen : (a ++ b).length ≤ 2 ^ 64) :
    ptsTo base dq (a ++ b) = (ptsTo base dq a ∗ ptsTo (base + BitVec.ofNat 64 a.length) dq b) := by
  simpa [List.take_left, List.drop_left] using
    AtomSep.ptsTo_split_prefix (addr := base) (dq := dq) (bs := a ++ b) (n := a.length) (by simp) hLen

private theorem elim_pure_1 {F A R : SepProp} {φ : Prop}
    (h : φ → (F ∗ A) ⊢ R) : (F ∗ (A ∗ ⌜φ⌝)) ⊢ R :=
  AtomSep.Entails.trans (by sep_perm : (F ∗ (A ∗ ⌜φ⌝)) ⊢ (⌜φ⌝ ∗ (F ∗ A)))
    (AtomSep.pure_sepConj_elim_left h)

private theorem elim_pure_4 {F A B C D R : SepProp} {φ : Prop}
    (h : φ → (F ∗ A ∗ B ∗ C ∗ D) ⊢ R) : (F ∗ (A ∗ B ∗ C ∗ D ∗ ⌜φ⌝)) ⊢ R :=
  AtomSep.Entails.trans (by sep_perm : (F ∗ (A ∗ B ∗ C ∗ D ∗ ⌜φ⌝)) ⊢ (⌜φ⌝ ∗ (F ∗ A ∗ B ∗ C ∗ D)))
    (AtomSep.pure_sepConj_elim_left h)

private theorem elim_pure_5 {F A B C D E R : SepProp} {φ : Prop}
    (h : φ → (F ∗ A ∗ B ∗ C ∗ D ∗ E) ⊢ R) : (F ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜φ⌝)) ⊢ R :=
  AtomSep.Entails.trans (by sep_perm : (F ∗ (A ∗ B ∗ C ∗ D ∗ E ∗ ⌜φ⌝)) ⊢ (⌜φ⌝ ∗ (F ∗ A ∗ B ∗ C ∗ D ∗ E)))
    (AtomSep.pure_sepConj_elim_left h)

private theorem ptsTo_rejoin_slice {base : BitVec 64} {s u : List (BitVec 8)} {off len : Nat}
    (hBound : off + len ≤ s.length) (hBnd64 : s.length ≤ 2 ^ 64) (hU : u.length = len) :
    (ptsTo base .full (s.take off) ∗
     ptsTo (base + BitVec.ofNat 64 off) .full u ∗
     ptsTo (base + BitVec.ofNat 64 (off + len)) .full (s.drop (off + len))) =
    ptsTo base .full (sliceReplace s u off) := by
  have hLen : (sliceReplace s u off).length = s.length := sliceReplace_length (by omega)
  have hSp := ptsTo_split_slice (base := base) (s := sliceReplace s u off) (off := off) (len := len)
    (by omega) (by omega)
  rw [hSp]
  have h1 : (sliceReplace s u off).take off = s.take off := by
    simp [sliceReplace, Nat.min_eq_left (by omega : off ≤ s.length)]
  have h2 : ((sliceReplace s u off).drop off).take len = u := by
    simpa [hU] using sliceReplace_self (s := s) (u := u) (off := off) (by omega)
  have h3 : (sliceReplace s u off).drop (off + len) = s.drop (off + len) := by
    rw [sliceReplace, List.drop_append,
        List.drop_eq_nil_of_le (by simp [hU, Nat.min_eq_left (by omega : off ≤ s.length)])]
    simp only [List.nil_append, List.length_append, List.length_take, hU,
      Nat.min_eq_left (by omega : off ≤ s.length), Nat.sub_self, List.drop_zero]
  rw [h1, h2, h3]

private theorem sliceReplace_eq_self {s : List (BitVec 8)} {off len : Nat}
    (hBound : off + len ≤ s.length) :
    sliceReplace s ((s.drop off).take len) off = s := by
  have hLen : ((s.drop off).take len).length = len := by simp; omega
  apply List.ext_getElem
  · rw [sliceReplace_length (by omega)]
  · intro i hi1 hi2
    have hGet : (sliceReplace s ((s.drop off).take len) off)[i]? = s[i]? := by
      by_cases hIn : off ≤ i ∧ i < off + len
      · have hSelf := sliceReplace_self (s := s) (u := (s.drop off).take len) (off := off) (by omega)
        have hSub := congrArg (fun l : List (BitVec 8) => l[i - off]?) hSelf
        simp only [List.getElem?_take, List.getElem?_drop, hLen,
          show i - off < len by omega, ↓reduceIte] at hSub
        have hEq : off + (i - off) = i := by omega
        simpa [hEq] using hSub
      · exact sliceReplace_getElem?_outside (by omega) (by rw [hLen]; omega)
    rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hGet
    exact Option.some.inj hGet

private theorem sliceReplace_drop_take_disjoint {s u : List (BitVec 8)} {off1 off2 len2 : Nat}
    (hB1 : off1 + u.length ≤ s.length)
    (hDisj : off2 + len2 ≤ off1 ∨ off1 + u.length ≤ off2) :
    ((sliceReplace s u off1).drop off2).take len2 = (s.drop off2).take len2 := by
  have hL : (sliceReplace s u off1).length = s.length := sliceReplace_length hB1
  apply List.ext_getElem
  · simp [hL]
  · intro i hi1 hi2
    have hi : i < len2 := by simp at hi2; exact hi2.1
    have hLtS : off2 + i < s.length := by simp at hi2; omega
    have hOut : off2 + i < off1 ∨ off1 + u.length ≤ off2 + i := by omega
    have hOpt := sliceReplace_getElem?_outside (s := s) (u := u) (off := off1) (idx := off2 + i) hB1 hOut
    rw [List.getElem?_eq_getElem (by rw [hL]; exact hLtS), List.getElem?_eq_getElem hLtS] at hOpt
    simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hOpt

private theorem slice_append_eq {s : List (BitVec 8)} {off a b : Nat} :
    (s.drop off).take (a + b) = (s.drop off).take a ++ (s.drop (off + a)).take b := by
  rw [List.take_add, List.drop_drop, Nat.add_comm]

private theorem disjointRange_iff {a la b lb : Nat} :
    disjointRange a la b lb = true ↔ (a + la ≤ b ∨ b + lb ≤ a) := by
  simp only [disjointRange, Bool.or_eq_true, Nat.ble_eq]

private def isReencNoiseWrittenRange (off len : Nat) : Bool :=
  (Nat.ble 1616 off && Nat.ble (off + len) 2384) ||
  (Nat.ble 5808 off && Nat.ble (off + len) 12496) ||
  (Nat.ble 18160 off && Nat.ble (off + len) 19281) ||
  (Nat.ble 19296 off && Nat.ble (off + len) 22496) ||
  (Nat.ble 22528 off && Nat.ble (off + len) 22912) ||
  (Nat.ble 24576 off && Nat.ble (off + len) 24704) ||
  (Nat.ble 25104 off && Nat.ble (off + len) 25232) ||
  (Nat.ble 25424 off && Nat.ble (off + len) 25552) ||
  (Nat.ble 25784 off && Nat.ble (off + len) 25792)

private theorem isReencNoiseWrittenRange_sound {off len : Nat}
    (h : isReencNoiseWrittenRange off len = true) :
    ∀ idx, off ≤ idx → idx < off + len → reencNoiseWritten idx := by
  simp only [isReencNoiseWrittenRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  intro idx h1 h2
  unfold reencNoiseWritten
  rcases h with ((((((((h0 | h1') | h2') | h3) | h4) | h5) | h6) | h7) | h8)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))

private theorem promoteBlock_keptAllocaPlan_ops (sz : Nat) (bid : BlockId) (blk : V4Block) :
    (promoteBlock (keptAllocaPlan sz) bid blk).ops = blk.ops.map .orig := by
  simp only [promoteBlock, keptAllocaPlan, promoteOps_empty]

/-- Byte-exact symbolic stepper for straight-line pre/inter-call stack ops (`.pure`, `.load`, `.store`
    at arbitrary widths `.w8`/`.w64`/`.w128`, including unaligned `.w128` stores). -/
private def stepStackOps (len : Nat) (loads : List (Nat × MemW × Val)) :
    List Op → List SymVal → List (Nat × Nat) →
    Option (List SymVal × List (Nat × MemW × SymVal))
  | [], senv, _ => some (senv, [])
  | op :: rest, senv, written =>
      match op with
      | .pure p argVars =>
          (stepMlKemPure emptySymMap allocaMap0 p (argVars.map (symEnvGet senv))).bind fun sv =>
            stepStackOps len loads rest (sv :: senv) written
      | .load w addrVar =>
          match symEnvGet senv addrVar with
          | .ptr 0 off =>
              if Nat.ble (off + w.bytes) len &&
                 written.all (fun r => disjointRange r.1 r.2 off w.bytes) then
                match lookupNat loads off with
                | some (w', v) =>
                    if w == w' then
                      stepStackOps len loads rest (.val v :: senv) written
                    else none
                | none => none
              else none
          | _ => none
      | .store w addrVar valVar =>
          match symEnvGet senv addrVar with
          | .ptr 0 off =>
              if Nat.ble (off + w.bytes) len then
                let sval := symEnvGet senv valVar
                (stepStackOps len loads rest senv ((off, w.bytes) :: written)).map fun p =>
                  (p.1, (off, w, sval) :: p.2)
              else none
          | _ => none
      | _ => none

private def applyStackWrites (bases : Nat → BitVec 64) :
    List (Nat × MemW × SymVal) → List (BitVec 8) → List (BitVec 8)
  | [], s => s
  | (off, w, sval) :: rest, s =>
      applyStackWrites bases rest (sliceReplace s (Val.encodeLE w (sval.eval bases)) off)

private theorem applyStackWrites_length (bases : Nat → BitVec 64)
    {writes : List (Nat × MemW × SymVal)} {s : List (BitVec 8)}
    (hBnd : ∀ wr ∈ writes, wr.1 + wr.2.1.bytes ≤ s.length) :
    (applyStackWrites bases writes s).length = s.length := by
  induction writes generalizing s with
  | nil => rfl
  | cons wr rest ih =>
      rcases wr with ⟨off, w, sv⟩
      have h0 : off + (Val.encodeLE w (sv.eval bases)).length ≤ s.length := by
        rw [Val.encodeLE_length]; exact hBnd _ List.mem_cons_self
      have hL1 : (sliceReplace s (Val.encodeLE w (sv.eval bases)) off).length = s.length :=
        sliceReplace_length h0
      rw [applyStackWrites, ih (fun x hx => by rw [hL1]; exact hBnd x (List.mem_cons_of_mem _ hx)), hL1]

private theorem applyStackWrites_preserves_outside (bases : Nat → BitVec 64)
    {writes : List (Nat × MemW × SymVal)} {s : List (BitVec 8)}
    (hBnd : ∀ wr ∈ writes, wr.1 + wr.2.1.bytes ≤ s.length)
    (hWr : ∀ wr ∈ writes, isReencNoiseWrittenRange wr.1 wr.2.1.bytes = true) :
    (applyStackWrites bases writes s).length = s.length ∧
    ∀ idx < s.length, ¬ reencNoiseWritten idx → (applyStackWrites bases writes s)[idx]? = s[idx]? := by
  induction writes generalizing s with
  | nil => exact ⟨rfl, fun _ _ _ => rfl⟩
  | cons wr rest ih =>
      rcases wr with ⟨off, w, sv⟩
      have h0 : off + (Val.encodeLE w (sv.eval bases)).length ≤ s.length := by
        rw [Val.encodeLE_length]; exact hBnd _ List.mem_cons_self
      have hL1 : (sliceReplace s (Val.encodeLE w (sv.eval bases)) off).length = s.length :=
        sliceReplace_length h0
      have hRest := ih (s := sliceReplace s (Val.encodeLE w (sv.eval bases)) off)
        (fun x hx => by rw [hL1]; exact hBnd x (List.mem_cons_of_mem _ hx))
        (fun x hx => hWr x (List.mem_cons_of_mem _ hx))
      refine ⟨hRest.1.trans hL1, fun idx hIdx hNW => ?_⟩
      rw [applyStackWrites, hRest.2 idx (by omega) hNW]
      have hW0 := isReencNoiseWrittenRange_sound (hWr _ List.mem_cons_self)
      have hOut : idx < off ∨ off + (Val.encodeLE w (sv.eval bases)).length ≤ idx := by
        rw [Val.encodeLE_length]
        by_contra hIn; push Not at hIn
        exact hNW (hW0 idx hIn.1 hIn.2)
      exact sliceReplace_getElem?_outside h0 hOut

private theorem applyStackWrites_disjoint (bases : Nat → BitVec 64)
    {writes : List (Nat × MemW × SymVal)} {s : List (BitVec 8)} {off len : Nat}
    (hBnd : ∀ wr ∈ writes, wr.1 + wr.2.1.bytes ≤ s.length)
    (hDisj : ∀ wr ∈ writes, disjointRange wr.1 wr.2.1.bytes off len = true) :
    ((applyStackWrites bases writes s).drop off).take len = (s.drop off).take len := by
  induction writes generalizing s with
  | nil => rfl
  | cons wr rest ih =>
      rcases wr with ⟨off0, w0, sv0⟩
      have h0 : off0 + (Val.encodeLE w0 (sv0.eval bases)).length ≤ s.length := by
        rw [Val.encodeLE_length]; exact hBnd _ List.mem_cons_self
      have hL1 : (sliceReplace s (Val.encodeLE w0 (sv0.eval bases)) off0).length = s.length :=
        sliceReplace_length h0
      rw [applyStackWrites, ih (fun x hx => by rw [hL1]; exact hBnd x (List.mem_cons_of_mem _ hx))
          (fun x hx => hDisj x (List.mem_cons_of_mem _ hx))]
      have hD := disjointRange_iff.mp (hDisj _ List.mem_cons_self)
      refine sliceReplace_drop_take_disjoint h0 ?_
      rw [Val.encodeLE_length]; rcases hD with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2

private def lookupLastWrite : List (Nat × MemW × SymVal) → Nat → MemW → Option SymVal
  | [], _, _ => none
  | (off0, w0, sv0) :: rest, off, w =>
      match lookupLastWrite rest off w with
      | some sv => some sv
      | none =>
          if Nat.beq off0 off && (w0 == w) &&
             rest.all (fun wr => disjointRange wr.1 wr.2.1.bytes off w.bytes) then
            some sv0
          else none

private theorem applyStackWrites_lookupLastWrite (bases : Nat → BitVec 64)
    {writes : List (Nat × MemW × SymVal)} {s : List (BitVec 8)}
    {off : Nat} {w : MemW} {sv : SymVal}
    (hBnd : ∀ wr ∈ writes, wr.1 + wr.2.1.bytes ≤ s.length)
    (hLk : lookupLastWrite writes off w = some sv) :
    ((applyStackWrites bases writes s).drop off).take w.bytes = Val.encodeLE w (sv.eval bases) := by
  induction writes generalizing s with
  | nil => cases hLk
  | cons wr rest ih =>
      rcases wr with ⟨off0, w0, sv0⟩
      have h0 : off0 + (Val.encodeLE w0 (sv0.eval bases)).length ≤ s.length := by
        rw [Val.encodeLE_length]; exact hBnd _ List.mem_cons_self
      have hL1 : (sliceReplace s (Val.encodeLE w0 (sv0.eval bases)) off0).length = s.length :=
        sliceReplace_length h0
      dsimp only [lookupLastWrite] at hLk
      cases hR : lookupLastWrite rest off w with
      | some sv' =>
          rw [hR] at hLk; injection hLk with hEq; subst hEq
          exact ih (fun x hx => by rw [hL1]; exact hBnd x (List.mem_cons_of_mem _ hx)) hR
      | none =>
          rw [hR] at hLk
          by_cases hCond : (Nat.beq off0 off && (w0 == w) &&
              rest.all (fun wr => disjointRange wr.1 wr.2.1.bytes off w.bytes)) = true
          · rw [ite_eq_left hCond] at hLk
            injection hLk with hEq; subst hEq
            simp only [Bool.and_eq_true, Nat.beq_eq] at hCond
            rcases hCond with ⟨⟨rfl, hWeq⟩, hDisj⟩
            have hW : w0 = w := eq_of_beq hWeq
            subst hW
            rw [applyStackWrites, applyStackWrites_disjoint bases
              (fun x hx => by rw [hL1]; exact hBnd x (List.mem_cons_of_mem _ hx))
              (fun x hx => List.all_eq_true.mp hDisj x hx)]
            simpa [Val.encodeLE_length] using
              sliceReplace_self (s := s) (u := Val.encodeLE w0 (sv0.eval bases)) (off := off0) h0
          · rw [ite_eq_right hCond] at hLk; cases hLk

private theorem stepStackOps_writes_bound {len : Nat} {loads : List (Nat × MemW × Val)}
    {ops : List Op} {senv senv' : List SymVal} {written : List (Nat × Nat)}
    {writes : List (Nat × MemW × SymVal)}
    (hStep : stepStackOps len loads ops senv written = some (senv', writes)) :
    ∀ wr ∈ writes, wr.1 + wr.2.1.bytes ≤ len := by
  induction ops generalizing senv senv' written writes with
  | nil => cases hStep; intro _ h; cases h
  | cons op rest ih =>
      cases op with
      | pure p argVars =>
          dsimp only [stepStackOps] at hStep
          rw [Option.bind_eq_some_iff] at hStep
          rcases hStep with ⟨sv, _, hRest⟩
          exact ih hRest
      | load w addrVar =>
          dsimp only [stepStackOps] at hStep
          split at hStep
          · split at hStep
            · split at hStep
              · split at hStep
                · exact ih hStep
                · cases hStep
              · cases hStep
            · cases hStep
          · cases hStep
      | store w addrVar valVar =>
          dsimp only [stepStackOps] at hStep
          split at hStep
          · rename_i off _
            split at hStep
            · rename_i hBle
              rw [Option.map_eq_some_iff] at hStep
              rcases hStep with ⟨⟨senv1, ws1⟩, hRest, hEq⟩
              injection hEq with _ hWs; subst hWs
              intro wr hMem
              rcases List.mem_cons.mp hMem with rfl | hTail
              · exact Nat.ble_eq.mp hBle
              · exact ih hRest wr hTail
            · cases hStep
          · cases hStep
      | _ => cases hStep

private theorem arm64WpFuncM_of_stepStackOps {α : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {bases : Nat → BitVec 64} {base0 : BitVec 64} {len : Nat}
    {loads : List (Nat × MemW × Val)} {ops : List Op} {rest : List PromotedOp}
    {senv senv' : List SymVal} {written : List (Nat × Nat)}
    {writes : List (Nat × MemW × SymVal)} {s : List (BitVec 8)}
    {regs : RegEnv} {F : SepProp} {k : List Val → RegEnv → FuncM α}
    (hBase0 : bases 0 = base0)
    (hAb0 : ab 0 = base0)
    (hLen : s.length = len)
    (hBnd64 : len ≤ 2 ^ 64)
    (hLoads : ∀ off w v, lookupNat loads off = some (w, v) →
      written.all (fun r => disjointRange r.1 r.2 off w.bytes) = true →
      off + w.bytes ≤ len → Val.decodeLE w ((s.drop off).take w.bytes) = v)
    (hStep : stepStackOps len loads ops senv written = some (senv', writes))
    (hCont : (ptsTo base0 .full (applyStackWrites bases writes s) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval bases)) regs k)) :
    (ptsTo base0 .full s ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
          (senv.map (SymVal.eval bases)) regs k) := by
  induction ops generalizing senv written writes s with
  | nil =>
      cases hStep
      simpa [applyStackWrites] using hCont
  | cons op restOps ih =>
      simp only [List.map_cons, List.cons_append]
      cases op with
      | pure p argVars =>
          dsimp only [stepStackOps] at hStep
          rw [Option.bind_eq_some_iff] at hStep
          rcases hStep with ⟨sv, hP, hRest⟩
          have hAlloca : ∀ slot sv0, allocaMap0 slot = some sv0 → sv0.eval bases = .int .w64 (ab slot) := by
            intro slot sv0 h; cases slot with
            | zero => cases h; simp [SymVal.eval, hBase0, hAb0]
            | succ _ => cases h
          have hSym : ∀ sym sv0, emptySymMap sym = some sv0 → sv0.eval bases = .int .w64 (envCtx.symAddr sym) :=
            fun _ _ h => nomatch h
          have hStep1 : stepMlKemOpsFast emptySymMap allocaMap0 [.pure p argVars] senv [] = some (sv :: senv, []) := by
            rw [stepMlKemOpsFast_eq]
            simp only [stepMlKemOps, stepMlKemOp, hP, Option.map_some, Option.bind_some]
          have hBridge := arm64WpFuncM_of_stepMlKemOpsFast (envCtx := envCtx) (cfg := cfg) (ab := ab)
            (onExit := onExit) (Q := Q) (Qtail := Qtail)
            (ops := [.pure p argVars]) (rest := restOps.map .orig ++ rest)
            (senv := senv) (senv' := sv :: senv) (sbufs := []) (sbufs' := []) (m := [])
            (F := ptsTo base0 .full s ∗ F) (regs := regs) (k := k)
            (fun _ _ h => by cases h) hSym hAlloca hStep1 symBufsMatch_nil
            (fun m' hM' => by
              cases symBufsMatch_nil_elim hM'
              simpa [interpBufMem, AtomSep.emp_sepConj] using ih hLen hLoads hRest hCont)
          simpa [interpBufMem, AtomSep.emp_sepConj] using hBridge
      | load w addrVar =>
          dsimp only [stepStackOps] at hStep
          cases hA : symEnvGet senv addrVar with
          | ptr idx off =>
              cases idx with
              | zero =>
                  rw [hA] at hStep
                  by_cases hCond : (Nat.ble (off + w.bytes) len &&
                      written.all (fun r => disjointRange r.1 r.2 off w.bytes)) = true
                  · simp only [hCond, ↓reduceIte] at hStep
                    simp only [Bool.and_eq_true, Nat.ble_eq] at hCond
                    cases hLk : lookupNat loads off with
                    | none => rw [hLk] at hStep; cases hStep
                    | some wv =>
                        rcases wv with ⟨w', v⟩
                        rw [hLk] at hStep
                        by_cases hWeq : (w == w') = true
                        · simp only [hWeq, ↓reduceIte] at hStep
                          have hW : w = w' := eq_of_beq hWeq
                          subst hW
                          have hAddrEval : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
                              base0 + BitVec.ofNat 64 off := by
                            have hG : envGet (senv.map (SymVal.eval bases)) addrVar =
                                (symEnvGet senv addrVar).eval bases := by
                              simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
                              cases senv[addrVar]? <;> rfl
                            rw [hG, hA]
                            cases off with
                            | zero => simp [SymVal.eval, hBase0, Val.as64]
                            | succ n => simp [SymVal.eval, hBase0, Val.as64]
                          have hValEq := hLoads off w v hLk hCond.2 hCond.1
                          dsimp only [evalPromotedOps]
                          rw [hAddrEval]
                          have hSp := ptsTo_split_slice (base := base0) (s := s) (off := off) (len := w.bytes)
                            (by omega) (by omega)
                          have h1 : (ptsTo base0 .full s ∗ F) ⊢
                              (ptsTo (base0 + BitVec.ofNat 64 off) .full ((s.drop off).take w.bytes) ∗
                               (ptsTo base0 .full (s.take off) ∗
                                ptsTo (base0 + BitVec.ofNat 64 (off + w.bytes)) .full (s.drop (off + w.bytes)) ∗ F)) := by
                            rw [hSp]; sep_perm
                          refine AtomSep.Entails.trans h1 ?_
                          have hSliceLen : ((s.drop off).take w.bytes).length = w.bytes := by
                            simp only [List.length_take, List.length_drop, hLen]; omega
                          dsimp only [arm64WpFuncM]
                          refine wpFuncM_load_ptsTo arm64V4Arch envCtx cfg (fun o _ => onExit o)
                            (bs := (s.drop off).take w.bytes) hSliceLen ?_
                          have h2 : ((ptsTo base0 .full (s.take off) ∗
                              ptsTo (base0 + BitVec.ofNat 64 (off + w.bytes)) .full (s.drop (off + w.bytes)) ∗ F) ∗
                              ptsTo (base0 + BitVec.ofNat 64 off) .full ((s.drop off).take w.bytes)) ⊢
                              (ptsTo base0 .full s ∗ F) := by
                            rw [hSp]; sep_perm
                          refine AtomSep.Entails.trans h2 ?_
                          rw [hValEq]
                          exact ih hLen hLoads hStep hCont
                        · simp only [hWeq, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
                  · simp only [hCond, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
              | succ _ => rw [hA] at hStep; cases hStep
          | _ => rw [hA] at hStep; cases hStep
      | store w addrVar valVar =>
          dsimp only [stepStackOps] at hStep
          cases hA : symEnvGet senv addrVar with
          | ptr idx off =>
              cases idx with
              | zero =>
                  rw [hA] at hStep
                  by_cases hBle : Nat.ble (off + w.bytes) len = true
                  · simp only [hBle, ↓reduceIte] at hStep
                    have hOffBnd : off + w.bytes ≤ len := Nat.ble_eq.mp hBle
                    rw [Option.map_eq_some_iff] at hStep
                    rcases hStep with ⟨⟨senv1, ws1⟩, hRest, hEq⟩
                    injection hEq with hSenv1 hWs; subst hSenv1; subst hWs
                    have hAddrEval : (envGet (senv.map (SymVal.eval bases)) addrVar).as64 =
                        base0 + BitVec.ofNat 64 off := by
                      have hG : envGet (senv.map (SymVal.eval bases)) addrVar =
                          (symEnvGet senv addrVar).eval bases := by
                        simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
                        cases senv[addrVar]? <;> rfl
                      rw [hG, hA]
                      cases off with
                      | zero => simp [SymVal.eval, hBase0, Val.as64]
                      | succ n => simp [SymVal.eval, hBase0, Val.as64]
                    have hValEval : envGet (senv.map (SymVal.eval bases)) valVar =
                        (symEnvGet senv valVar).eval bases := by
                      simp only [envGet, symEnvGet, List.getD_eq_getElem?_getD, List.getElem?_map]
                      cases senv[valVar]? <;> rfl
                    dsimp only [evalPromotedOps]
                    rw [hAddrEval, hValEval]
                    let v := (symEnvGet senv valVar).eval bases
                    let s1 := sliceReplace s (Val.encodeLE w v) off
                    have hSp := ptsTo_split_slice (base := base0) (s := s) (off := off) (len := w.bytes)
                      (by omega) (by omega)
                    have h1 : (ptsTo base0 .full s ∗ F) ⊢
                        (ptsTo (base0 + BitVec.ofNat 64 off) .full ((s.drop off).take w.bytes) ∗
                         (ptsTo base0 .full (s.take off) ∗
                          ptsTo (base0 + BitVec.ofNat 64 (off + w.bytes)) .full (s.drop (off + w.bytes)) ∗ F)) := by
                      rw [hSp]; sep_perm
                    refine AtomSep.Entails.trans h1 ?_
                    have hSliceLen : ((s.drop off).take w.bytes).length = w.bytes := by
                      simp only [List.length_take, List.length_drop, hLen]; omega
                    dsimp only [arm64WpFuncM]
                    refine wpFuncM_store_full arm64V4Arch envCtx cfg (fun o _ => onExit o)
                      (oldBs := (s.drop off).take w.bytes) hSliceLen ?_
                    have hRej := ptsTo_rejoin_slice (base := base0) (s := s) (u := Val.encodeLE w v)
                      (off := off) (len := w.bytes) (by omega) (by omega) (Val.encodeLE_length w v)
                    have h2 : ((ptsTo base0 .full (s.take off) ∗
                        ptsTo (base0 + BitVec.ofNat 64 (off + w.bytes)) .full (s.drop (off + w.bytes)) ∗ F) ∗
                        ptsTo (base0 + BitVec.ofNat 64 off) .full (Val.encodeLE w v)) ⊢
                        (ptsTo base0 .full s1 ∗ F) := by
                      rw [← hRej]; sep_perm
                    refine AtomSep.Entails.trans h2 ?_
                    have hLen1 : s1.length = len := by
                      rw [sliceReplace_length (by rw [Val.encodeLE_length]; omega), hLen]
                    have hLoads1 : ∀ o2 w2 v2, lookupNat loads o2 = some (w2, v2) →
                        ((off, w.bytes) :: written).all (fun r => disjointRange r.1 r.2 o2 w2.bytes) = true →
                        o2 + w2.bytes ≤ len → Val.decodeLE w2 ((s1.drop o2).take w2.bytes) = v2 := by
                      intro o2 w2 v2 hLk2 hAll2 hB2
                      simp only [List.all_cons, Bool.and_eq_true] at hAll2
                      have hD := disjointRange_iff.mp hAll2.1
                      rw [sliceReplace_drop_take_disjoint (by rw [Val.encodeLE_length]; omega)
                            (by rw [Val.encodeLE_length]; omega)]
                      exact hLoads o2 w2 v2 hLk2 hAll2.2 hB2
                    exact ih hLen1 hLoads1 hRest hCont
                  · simp only [hBle, Bool.false_eq_true, ↓reduceIte] at hStep; cases hStep
              | succ _ => rw [hA] at hStep; cases hStep
          | _ => rw [hA] at hStep; cases hStep
      | _ => cases hStep

/-! ### Multi-slice split/rejoin and call-on-stack helpers -/

private theorem envGetList_map_symVal (bases : Nat → BitVec 64) (senv : List SymVal) (vars : List VarId) :
    envGetList (senv.map (SymVal.eval bases)) vars =
      (vars.map (symEnvGet senv)).map (SymVal.eval bases) := by
  induction vars with
  | nil => rfl
  | cons v rest ih =>
      simp only [envGetList, List.map_cons, envGet, symEnvGet, List.getD_eq_getElem?_getD,
        List.getElem?_map, ih]
      congr 1
      cases senv[v]? <;> rfl

private theorem bv64_add_ofNat_eq (base : BitVec 64) {a b c : Nat} (h : a + b = c) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

private theorem ptsTo_split_2 {base : BitVec 64} {s : List (BitVec 8)}
    {o1 l1 o2 l2 : Nat}
    (h12 : o1 + l1 ≤ o2) (h2 : o2 + l2 ≤ s.length) (hBnd64 : s.length ≤ 2 ^ 64) :
    ptsTo base .full s =
      (ptsTo (base + BitVec.ofNat 64 o1) .full ((s.drop o1).take l1) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full ((s.drop o2).take l2) ∗
       ptsTo base .full (s.take o1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((s.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full (s.drop (o2 + l2))) := by
  have hA := ptsTo_split_slice (base := base) (s := s) (off := o1) (len := l1) (by omega) hBnd64
  have hB := ptsTo_split_slice (base := base + BitVec.ofNat 64 (o1 + l1))
    (s := s.drop (o1 + l1)) (off := o2 - (o1 + l1)) (len := l2)
    (by simp; omega) (by simp; omega)
  have hAdd1 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1)) =
      base + BitVec.ofNat 64 o2 := bv64_add_ofNat_eq base (by omega)
  have hAdd2 : base + BitVec.ofNat 64 (o1 + l1) + BitVec.ofNat 64 (o2 - (o1 + l1) + l2) =
      base + BitVec.ofNat 64 (o2 + l2) := bv64_add_ofNat_eq base (by omega)
  have hDrop1 : (s.drop (o1 + l1)).drop (o2 - (o1 + l1)) = s.drop o2 := by
    rw [List.drop_drop]; congr 1; omega
  have hDrop2 : (s.drop (o1 + l1)).drop (o2 - (o1 + l1) + l2) = s.drop (o2 + l2) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hAdd1, hAdd2, hDrop1, hDrop2] at hB
  rw [hA, hB]; sep_perm

private theorem ptsTo_split_4 {base : BitVec 64} {s : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 : Nat}
    (h12 : o1 + l1 ≤ o2) (h23 : o2 + l2 ≤ o3) (h34 : o3 + l3 ≤ o4)
    (h4 : o4 + l4 ≤ s.length) (hBnd64 : s.length ≤ 2 ^ 64) :
    ptsTo base .full s =
      (ptsTo (base + BitVec.ofNat 64 o1) .full ((s.drop o1).take l1) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full ((s.drop o2).take l2) ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full ((s.drop o3).take l3) ∗
       ptsTo (base + BitVec.ofNat 64 o4) .full ((s.drop o4).take l4) ∗
       ptsTo base .full (s.take o1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((s.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((s.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
       ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((s.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
       ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full (s.drop (o4 + l4))) := by
  have h1 := ptsTo_split_2 (base := base) (s := s) (o1 := o1) (l1 := l1) (o2 := o2) (l2 := l2)
    h12 (by omega) hBnd64
  have h2 := ptsTo_split_2 (base := base + BitVec.ofNat 64 (o2 + l2))
    (s := s.drop (o2 + l2)) (o1 := o3 - (o2 + l2)) (l1 := l3) (o2 := o4 - (o2 + l2)) (l2 := l4)
    (by omega) (by simp; omega) (by simp; omega)
  have hAdd3 : base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o3 - (o2 + l2)) =
      base + BitVec.ofNat 64 o3 := bv64_add_ofNat_eq base (by omega)
  have hAdd4 : base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o4 - (o2 + l2)) =
      base + BitVec.ofNat 64 o4 := bv64_add_ofNat_eq base (by omega)
  have hAdd3e : base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o3 - (o2 + l2) + l3) =
      base + BitVec.ofNat 64 (o3 + l3) := bv64_add_ofNat_eq base (by omega)
  have hAdd4e : base + BitVec.ofNat 64 (o2 + l2) + BitVec.ofNat 64 (o4 - (o2 + l2) + l4) =
      base + BitVec.ofNat 64 (o4 + l4) := bv64_add_ofNat_eq base (by omega)
  have hD3 : (s.drop (o2 + l2)).drop (o3 - (o2 + l2)) = s.drop o3 := by
    rw [List.drop_drop]; congr 1; omega
  have hD4 : (s.drop (o2 + l2)).drop (o4 - (o2 + l2)) = s.drop o4 := by
    rw [List.drop_drop]; congr 1; omega
  have hD3e : (s.drop (o2 + l2)).drop (o3 - (o2 + l2) + l3) = s.drop (o3 + l3) := by
    rw [List.drop_drop]; congr 1; omega
  have hD4e : (s.drop (o2 + l2)).drop (o4 - (o2 + l2) + l4) = s.drop (o4 + l4) := by
    rw [List.drop_drop]; congr 1; omega
  have hSub : o4 - (o2 + l2) - (o3 - (o2 + l2) + l3) = o4 - (o3 + l3) := by omega
  rw [hAdd3, hAdd4, hAdd3e, hAdd4e, hD3, hD4, hD3e, hD4e, hSub] at h2
  rw [h1, h2]; sep_perm

private theorem sliceReplace_drop_ge {s u : List (BitVec 8)} {off k : Nat}
    (hB : off + u.length ≤ s.length) (hk : off + u.length ≤ k) :
    (sliceReplace s u off).drop k = s.drop k := by
  have hL : (s.take off ++ u).length = off + u.length := by
    rw [List.length_append, List.length_take_of_le (by omega)]
  rw [sliceReplace, List.drop_append, hL, List.drop_eq_nil_of_le (by omega),
      List.nil_append, List.drop_drop]
  congr 1; omega

private theorem ptsTo_take_sliceReplace {base : BitVec 64} {s' u : List (BitVec 8)} {o l k : Nat}
    (hBound : o + l ≤ k) (hk : k ≤ s'.length) (hBnd64 : s'.length ≤ 2 ^ 64) (hU : u.length = l) :
    ptsTo base .full ((sliceReplace s' u o).take k) =
      (ptsTo base .full (s'.take o) ∗
       ptsTo (base + BitVec.ofNat 64 o) .full u ∗
       ptsTo (base + BitVec.ofNat 64 (o + l)) .full ((s'.drop (o + l)).take (k - (o + l)))) := by
  have h1 : (s'.take o).length = o := List.length_take_of_le (by omega)
  have h2 : (s'.take o ++ u).length = o + l := by rw [List.length_append, h1, hU]
  have hTake : (sliceReplace s' u o).take k =
      (s'.take o ++ u) ++ (s'.drop (o + l)).take (k - (o + l)) := by
    rw [sliceReplace, hU, List.take_append, h2, List.take_of_length_le (by rw [h2]; omega)]
  have hLenTot : ((s'.take o ++ u) ++ (s'.drop (o + l)).take (k - (o + l))).length ≤ 2 ^ 64 := by
    simp only [List.length_append, h2, List.length_take, List.length_drop]; omega
  rw [hTake, ptsTo_append_eq hLenTot, h2, ptsTo_append_eq (by rw [h2]; omega), h1,
      AtomSep.sepConj_assoc]

private theorem ptsTo_rejoin_4 {base : BitVec 64} {s u1 u2 u3 u4 : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 : Nat}
    (h12 : o1 + l1 ≤ o2) (h23 : o2 + l2 ≤ o3) (h34 : o3 + l3 ≤ o4)
    (h4 : o4 + l4 ≤ s.length) (hBnd64 : s.length ≤ 2 ^ 64)
    (hu1 : u1.length = l1) (hu2 : u2.length = l2) (hu3 : u3.length = l3) (hu4 : u4.length = l4) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full u1 ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full u2 ∗
     ptsTo (base + BitVec.ofNat 64 o3) .full u3 ∗
     ptsTo (base + BitVec.ofNat 64 o4) .full u4 ∗
     ptsTo base .full (s.take o1) ∗
     ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((s.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
     ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((s.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
     ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((s.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
     ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full (s.drop (o4 + l4))) =
    ptsTo base .full
      (sliceReplace (sliceReplace (sliceReplace (sliceReplace s u1 o1) u2 o2) u3 o3) u4 o4) := by
  let s1 := sliceReplace s u1 o1
  let s2 := sliceReplace s1 u2 o2
  let s3 := sliceReplace s2 u3 o3
  have hL1 : s1.length = s.length := sliceReplace_length (by omega)
  have hL2 : s2.length = s.length := (sliceReplace_length (by omega)).trans hL1
  have hL3 : s3.length = s.length := (sliceReplace_length (by omega)).trans hL2
  have hR4 := ptsTo_rejoin_slice (base := base) (s := s3) (u := u4) (off := o4) (len := l4)
    (by omega) (by omega) hu4
  have hT3 := ptsTo_take_sliceReplace (base := base) (s' := s2) (u := u3) (o := o3) (l := l3) (k := o4)
    h34 (by omega) (by omega) hu3
  have hT2 := ptsTo_take_sliceReplace (base := base) (s' := s1) (u := u2) (o := o2) (l := l2) (k := o3)
    h23 (by omega) (by omega) hu2
  have hT1 := ptsTo_take_sliceReplace (base := base) (s' := s) (u := u1) (o := o1) (l := l1) (k := o2)
    h12 (by omega) hBnd64 hu1
  have hD1 : s1.drop (o2 + l2) = s.drop (o2 + l2) := sliceReplace_drop_ge (by omega) (by omega)
  have hD2 : s2.drop (o3 + l3) = s.drop (o3 + l3) :=
    (sliceReplace_drop_ge (by omega) (by omega)).trans (sliceReplace_drop_ge (by omega) (by omega))
  have hD3 : s3.drop (o4 + l4) = s.drop (o4 + l4) :=
    (sliceReplace_drop_ge (by omega) (by omega)).trans
      ((sliceReplace_drop_ge (by omega) (by omega)).trans (sliceReplace_drop_ge (by omega) (by omega)))
  rw [← hR4, hT3, hT2, hT1, hD1, hD2, hD3]; sep_perm

private theorem ptsTo_split_5 {base : BitVec 64} {s : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 o5 l5 : Nat}
    (h12 : o1 + l1 ≤ o2) (h23 : o2 + l2 ≤ o3) (h34 : o3 + l3 ≤ o4) (h45 : o4 + l4 ≤ o5)
    (h5 : o5 + l5 ≤ s.length) (hBnd64 : s.length ≤ 2 ^ 64) :
    ptsTo base .full s =
      (ptsTo (base + BitVec.ofNat 64 o1) .full ((s.drop o1).take l1) ∗
       ptsTo (base + BitVec.ofNat 64 o2) .full ((s.drop o2).take l2) ∗
       ptsTo (base + BitVec.ofNat 64 o3) .full ((s.drop o3).take l3) ∗
       ptsTo (base + BitVec.ofNat 64 o4) .full ((s.drop o4).take l4) ∗
       ptsTo (base + BitVec.ofNat 64 o5) .full ((s.drop o5).take l5) ∗
       ptsTo base .full (s.take o1) ∗
       ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((s.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
       ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((s.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
       ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((s.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
       ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full ((s.drop (o4 + l4)).take (o5 - (o4 + l4))) ∗
       ptsTo (base + BitVec.ofNat 64 (o5 + l5)) .full (s.drop (o5 + l5))) := by
  have h1 := ptsTo_split_4 (base := base) (s := s) (l4 := l4) h12 h23 h34 (by omega) hBnd64
  have h2 := ptsTo_split_slice (base := base + BitVec.ofNat 64 (o4 + l4))
    (s := s.drop (o4 + l4)) (off := o5 - (o4 + l4)) (len := l5) (by simp; omega) (by simp; omega)
  have hAdd5 : base + BitVec.ofNat 64 (o4 + l4) + BitVec.ofNat 64 (o5 - (o4 + l4)) =
      base + BitVec.ofNat 64 o5 := bv64_add_ofNat_eq base (by omega)
  have hAdd5e : base + BitVec.ofNat 64 (o4 + l4) + BitVec.ofNat 64 (o5 - (o4 + l4) + l5) =
      base + BitVec.ofNat 64 (o5 + l5) := bv64_add_ofNat_eq base (by omega)
  have hD5 : (s.drop (o4 + l4)).drop (o5 - (o4 + l4)) = s.drop o5 := by
    rw [List.drop_drop]; congr 1; omega
  have hD5e : (s.drop (o4 + l4)).drop (o5 - (o4 + l4) + l5) = s.drop (o5 + l5) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hAdd5, hAdd5e, hD5, hD5e] at h2
  rw [h1, h2]; sep_perm

private theorem ptsTo_rejoin_5 {base : BitVec 64} {s u1 u2 u3 u4 u5 : List (BitVec 8)}
    {o1 l1 o2 l2 o3 l3 o4 l4 o5 l5 : Nat}
    (h12 : o1 + l1 ≤ o2) (h23 : o2 + l2 ≤ o3) (h34 : o3 + l3 ≤ o4) (h45 : o4 + l4 ≤ o5)
    (h5 : o5 + l5 ≤ s.length) (hBnd64 : s.length ≤ 2 ^ 64)
    (hu1 : u1.length = l1) (hu2 : u2.length = l2) (hu3 : u3.length = l3)
    (hu4 : u4.length = l4) (hu5 : u5.length = l5) :
    (ptsTo (base + BitVec.ofNat 64 o1) .full u1 ∗
     ptsTo (base + BitVec.ofNat 64 o2) .full u2 ∗
     ptsTo (base + BitVec.ofNat 64 o3) .full u3 ∗
     ptsTo (base + BitVec.ofNat 64 o4) .full u4 ∗
     ptsTo (base + BitVec.ofNat 64 o5) .full u5 ∗
     ptsTo base .full (s.take o1) ∗
     ptsTo (base + BitVec.ofNat 64 (o1 + l1)) .full ((s.drop (o1 + l1)).take (o2 - (o1 + l1))) ∗
     ptsTo (base + BitVec.ofNat 64 (o2 + l2)) .full ((s.drop (o2 + l2)).take (o3 - (o2 + l2))) ∗
     ptsTo (base + BitVec.ofNat 64 (o3 + l3)) .full ((s.drop (o3 + l3)).take (o4 - (o3 + l3))) ∗
     ptsTo (base + BitVec.ofNat 64 (o4 + l4)) .full ((s.drop (o4 + l4)).take (o5 - (o4 + l4))) ∗
     ptsTo (base + BitVec.ofNat 64 (o5 + l5)) .full (s.drop (o5 + l5))) =
    ptsTo base .full
      (sliceReplace (sliceReplace (sliceReplace (sliceReplace (sliceReplace s u1 o1) u2 o2) u3 o3) u4 o4) u5 o5) := by
  let s1 := sliceReplace s u1 o1
  let s2 := sliceReplace s1 u2 o2
  let s3 := sliceReplace s2 u3 o3
  let s4 := sliceReplace s3 u4 o4
  have hL1 : s1.length = s.length := sliceReplace_length (by omega)
  have hL2 : s2.length = s.length := (sliceReplace_length (by omega)).trans hL1
  have hL3 : s3.length = s.length := (sliceReplace_length (by omega)).trans hL2
  have hL4 : s4.length = s.length := (sliceReplace_length (by omega)).trans hL3
  have hR5 := ptsTo_rejoin_slice (base := base) (s := s4) (u := u5) (off := o5) (len := l5)
    (by omega) (by omega) hu5
  have hT4 := ptsTo_take_sliceReplace (base := base) (s' := s3) (u := u4) (o := o4) (l := l4) (k := o5)
    h45 (by omega) (by omega) hu4
  have hT3 := ptsTo_take_sliceReplace (base := base) (s' := s2) (u := u3) (o := o3) (l := l3) (k := o4)
    h34 (by omega) (by omega) hu3
  have hT2 := ptsTo_take_sliceReplace (base := base) (s' := s1) (u := u2) (o := o2) (l := l2) (k := o3)
    h23 (by omega) (by omega) hu2
  have hT1 := ptsTo_take_sliceReplace (base := base) (s' := s) (u := u1) (o := o1) (l := l1) (k := o2)
    h12 (by omega) hBnd64 hu1
  have hD1 : s1.drop (o2 + l2) = s.drop (o2 + l2) := sliceReplace_drop_ge (by omega) (by omega)
  have hD2 : s2.drop (o3 + l3) = s.drop (o3 + l3) :=
    (sliceReplace_drop_ge (by omega) (by omega)).trans (sliceReplace_drop_ge (by omega) (by omega))
  have hD3 : s3.drop (o4 + l4) = s.drop (o4 + l4) :=
    (sliceReplace_drop_ge (by omega) (by omega)).trans
      ((sliceReplace_drop_ge (by omega) (by omega)).trans (sliceReplace_drop_ge (by omega) (by omega)))
  have hD4 : s4.drop (o5 + l5) = s.drop (o5 + l5) :=
    (sliceReplace_drop_ge (by omega) (by omega)).trans
      ((sliceReplace_drop_ge (by omega) (by omega)).trans
        ((sliceReplace_drop_ge (by omega) (by omega)).trans (sliceReplace_drop_ge (by omega) (by omega))))
  rw [← hR5, hT4, hT3, hT2, hT1, hD1, hD2, hD3, hD4]; sep_perm

/-! ## 3. Part B (`b254..b272 -> b273`): `e1[0..2]` and `e2` CBD2 -/

private def cbd2LocalWritten (idx : Nat) : Prop :=
  (1616 ≤ idx ∧ idx < 2384) ∨ (11984 ≤ idx ∧ idx < 12496)

private def isCbd2LocalWritten16 (off : Nat) : Bool :=
  Nat.beq (off % 16) 0 &&
  ((Nat.ble 1616 off && Nat.blt off 2384) ||
   (Nat.ble 11984 off && Nat.blt off 12496))

private theorem isCbd2LocalWritten16_sound {off : Nat} (h : isCbd2LocalWritten16 off = true) :
    off % 16 = 0 ∧ ∀ j < 16, cbd2LocalWritten (off + j) := by
  simp only [isCbd2LocalWritten16, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Nat.ble_eq, Nat.blt_eq] at h
  refine ⟨h.1, fun j hj => ?_⟩
  unfold cbd2LocalWritten; omega

private def b265Written (idx : Nat) : Prop :=
  (1616 ≤ idx ∧ idx < 2384) ∨
  (11984 ≤ idx ∧ idx < 12496) ∨
  idx = 19280 ∨
  (22368 ≤ idx ∧ idx < 22496) ∨
  (22528 ≤ idx ∧ idx < 22656) ∨
  (24576 ≤ idx ∧ idx < 24608)

private def isB265PostWritten16 (off : Nat) : Bool :=
  Nat.beq (off % 16) 0 &&
  ((Nat.ble 11984 off && Nat.blt off 12496) ||
   (Nat.ble 22368 off && Nat.blt off 22496))

private theorem isB265PostWritten16_sound {off : Nat} (h : isB265PostWritten16 off = true) :
    off % 16 = 0 ∧ ∀ j < 16, b265Written (off + j) := by
  simp only [isB265PostWritten16, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
    Nat.ble_eq, Nat.blt_eq] at h
  refine ⟨h.1, fun j hj => ?_⟩
  unfold b265Written; omega

private theorem b265Written_sub_reenc {idx : Nat} (h : b265Written idx) : reencNoiseWritten idx := by
  unfold b265Written at h; unfold reencNoiseWritten; omega

private def hwCbd2PartAVars (c0 c1 c2 c3 k460 k470 k480 k490 : BitVec 128) :
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 ×
    BitVec 128 × BitVec 128 × BitVec 128 × BitVec 128 ×
    BitVec 128 × BitVec 128 × BitVec 128 :=
  let t1 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c0 c1 c2 c3
  let t2 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c0 c1 c2 c3
  let t3 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c0 c1 c2 c3
  let t4 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c0 c1 c2 c3
  let w4_7 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k480
  let w0_3 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k490
  let w12_15 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k460
  let w8_11 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k470
  let m55 := 0x55555555555555555555555555555555#128
  let e0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w0_3 1 &&& m55
  let o0 := w0_3 &&& m55
  let e1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w4_7 1 &&& m55
  let o1 := w4_7 &&& m55
  let e2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w8_11 1 &&& m55
  let o2 := w8_11 &&& m55
  let e3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdUshr4s w12_15 1 &&& m55
  let o3 := w12_15 &&& m55
  let s1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e1 o1
  let s2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e2 o2
  let s3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e3 o3
  (e0, o0, e1, o1, e2, o2, e3, o3, s1, s2, s3)

private theorem e2_partA_step_0 (base0 base1 zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7
     k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
     k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 : BitVec 128) :
    let sb0 : SymBuf :=
      { base := base0, len := 22368, dq := .full, chunk16 := some f0,
        cache16 := cbd2SpillCacheVars k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
          k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 }
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    let sargs : List SymVal :=
      [.val (.int .w64 0#64), .ptr 1 0, .ptr 0 11984,
       .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64))]
    let (e0, o0, e1, o1, e2, o2, e3, o3, s1, s2, s3) := hwCbd2PartAVars c0 c1 c2 c3 k460 k470 k480 k490
    runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 1 267 sargs [sb0, sb1] =
      some (268,
        [.val (.int .w64 0#64), .ptr 1 64, .ptr 0 11984,
         .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
         .val (.v128 s3), .val (.v128 s1), .ptr 0 1920,
         .val (.v128 o2), .val (.v128 e1), .ptr 0 1888,
         .val (.v128 s2), .val (.v128 o3), .val (.v128 e3),
         .val (.v128 o0), .val (.v128 e0), .val (.v128 o1), .val (.v128 e2),
         .val (.v128 0x00030003000300030003000300030003#128)],
        [sb0, sb1]) :=
  runBrChainFE_sound rfl

private theorem e2_partA_step_256 (base0 base1 zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7
     k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
     k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 : BitVec 128) :
    let sb0 : SymBuf :=
      { base := base0, len := 22368, dq := .full, chunk16 := some f0,
        cache16 := cbd2SpillCacheVars k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
          k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 }
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    let sargs : List SymVal :=
      [.val (.int .w64 256#64), .ptr 1 64, .ptr 0 11984,
       .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64))]
    let (e0, o0, e1, o1, e2, o2, e3, o3, s1, s2, s3) := hwCbd2PartAVars c4 c5 c6 c7 k460 k470 k480 k490
    runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 1 267 sargs [sb0, sb1] =
      some (268,
        [.val (.int .w64 256#64), .ptr 1 128, .ptr 0 11984,
         .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
         .val (.v128 s3), .val (.v128 s1), .ptr 0 1920,
         .val (.v128 o2), .val (.v128 e1), .ptr 0 1888,
         .val (.v128 s2), .val (.v128 o3), .val (.v128 e3),
         .val (.v128 o0), .val (.v128 e0), .val (.v128 o1), .val (.v128 e2),
         .val (.v128 0x00030003000300030003000300030003#128)],
        [sb0, sb1]) :=
  runBrChainFE_sound rfl

private def e2PartBRun (outOff inNext : Nat) (base0 base1 zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7
     e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
     k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
     k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 : BitVec 128) :=
  let sb0 : SymBuf :=
    { base := base0, len := 22368, dq := .full, chunk16 := some f0,
      cache16 := cbd2SpillCacheVars k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
        k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 }
  let sb1 : SymBuf :=
    { base := base1, len := 128, dq := .full, constBytes := bsOpt,
      cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
  let sargs : List SymVal :=
    [.val (.int .w64 (BitVec.ofNat 64 outOff)), .ptr 1 inNext, .ptr 0 11984,
     .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
     .val (.v128 s3), .val (.v128 s1), .ptr 0 1920,
     .val (.v128 o2), .val (.v128 e1), .ptr 0 1888,
     .val (.v128 s2), .val (.v128 o3), .val (.v128 e3),
     .val (.v128 o0), .val (.v128 e0), .val (.v128 o1), .val (.v128 e2),
     .val (.v128 0x00030003000300030003000300030003#128)]
  runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 4 268 sargs [sb0, sb1]

private theorem e2_partB_step_0 (base0 base1 zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7
     e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
     k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
     k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 : BitVec 128) :
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    ∃ a272 b272 senv' sb0',
      e2PartBRun 0 64 base0 base1 zetasPtr f0 bsOpt c0 c1 c2 c3 c4 c5 c6 c7 e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
        k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
        k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 = some (272, a272, b272) ∧
      stepMlKemOpsFast emptySymMap allocaMap0 b272Ops a272.reverse b272 = some (senv', [sb0', sb1]) ∧
      symEnvGet senv' 0 = .val (.bool true) ∧
      [51, 50, 49, 48, 47].map (symEnvGet senv') =
        [.val (.int .w64 256#64), .ptr 1 64, .ptr 0 11984,
         .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64))] ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isCbd2LocalWritten16 p.1) = true ∧
      ((cbd2SpillCacheVars k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
          k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0).map fun p => lookupNat sb0'.cache16 p.1) =
        ((cbd2SpillCacheVars k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
          k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0).map fun p => some p.2) ∧
      ((List.range 16).map fun m => lookupNat sb0'.cache16 (11984 + 16 * m)) =
        ((List.finRange 16).map fun m => some (hwCbd2PartBVars e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
          k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500 k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 m)) := by
  intro sb1
  dsimp only [e2PartBRun]
  rw [runBrChain_eq_FE]
  apply exists_ab_senv_of_fe
  simp only [d768EnvGet_toList]
  refine ⟨_, _, _, _, rfl, stepMlKemOpsFast_ofArgs_of_FE rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem e2_partB_step_256 (base0 base1 zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7
     e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
     k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
     k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 : BitVec 128) :
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    ∃ a272 b272 senv' sb0',
      e2PartBRun 256 128 base0 base1 zetasPtr f0 bsOpt c0 c1 c2 c3 c4 c5 c6 c7 e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
        k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
        k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 = some (272, a272, b272) ∧
      stepMlKemOpsFast emptySymMap allocaMap0 b272Ops a272.reverse b272 = some (senv', [sb0', sb1]) ∧
      symEnvGet senv' 0 = .val (.bool false) ∧
      [48, 47].map (symEnvGet senv') =
        [.val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64))] ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isCbd2LocalWritten16 p.1) = true ∧
      ((cbd2SpillCacheVars k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
          k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0).map fun p => lookupNat sb0'.cache16 p.1) =
        ((cbd2SpillCacheVars k460 k470 k480 k490 k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500
          k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0).map fun p => some p.2) ∧
      ((List.range 16).map fun m => lookupNat sb0'.cache16 (11984 + 16 * m)) =
        List.replicate 16 none ∧
      ((List.range 16).map fun m => lookupNat sb0'.cache16 (12240 + 16 * m)) =
        ((List.finRange 16).map fun m => some (hwCbd2PartBVars e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
          k4a0 k4b0 k4c0 k4d0 k4e0 k4f0 k500 k510 k520 k530 k540 k550 k560 k570 k580 k590 k5a0 k5b0 m)) := by
  intro sb1
  dsimp only [e2PartBRun]
  rw [runBrChain_eq_FE]
  apply exists_ab_senv_of_fe
  simp only [d768EnvGet_toList]
  refine ⟨_, _, _, _, rfl, stepMlKemOpsFast_ofArgs_of_FE rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

/-- Complete `b267..b272 -> b273` (`e2` CBD2 loop, 2 halves) in `BufReaches`. -/
private theorem e2_cbd2_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base0 base1 zetasPtr : BitVec 64} {s0 bs : List (BitVec 8)}
    (hAb0 : ab 0 = base0)
    (hLen0 : s0.length = 22368)
    (hBsLen : bs.length = 128)
    (hCst0 : cbd2CstInStack s0)
    (hCont : ∀ s2 : List (BitVec 8),
      s2.length = 22368 →
      cbd2CstInStack s2 →
      (∀ idx < 22368, ¬ cbd2LocalWritten idx → s2[idx]? = s0[idx]?) →
      (s2.drop 11984).take 512 = poly16ToBytes (neonCbd2Poly16 bs) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 273
        [.int .w64 zetasPtr, .int .w64 (base0 + 25856#64)] rs
        [.init base0 .full s2, .init base1 .full bs] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 267
      [.int .w64 0#64, .int .w64 base1, .int .w64 (base0 + 11984#64),
       .int .w64 zetasPtr, .int .w64 (base0 + 25856#64)] rs
      [.init base0 .full s0, .init base1 .full bs] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => base0 | 1 => base1 | _ => 0#64
  have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  let sb1 : SymBuf :=
    { base := base1, len := 128, dq := .full, constBytes := some bs,
      cache16 := [(0, AsmCore.word128OfBytesLE bs 0), (16, AsmCore.word128OfBytesLE bs 16),
                  (32, AsmCore.word128OfBytesLE bs 32), (48, AsmCore.word128OfBytesLE bs 48),
                  (64, AsmCore.word128OfBytesLE bs 64), (80, AsmCore.word128OfBytesLE bs 80),
                  (96, AsmCore.word128OfBytesLE bs 96), (112, AsmCore.word128OfBytesLE bs 112)] }
  have hBlk272 : mlkemV5Decaps768_l1.blocks[272]? = some (d768Blk 272) := d768Blk_lookup (by decide)
  -- Half 0: b267 -> b268 -> b272 -> b267 (256, base1+64)
  let sb0_0 : SymBuf :=
    { base := base0, len := 22368, dq := .full,
      chunk16 := some (fun k => AsmCore.word128OfBytesLE s0 (16 * k)),
      cache16 := cbd2SpillCache }
  have hM0 : SymBufsMatch [sb0_0, sb1] [.init base0 .full s0, .init base1 .full bs] :=
    symBufsMatch_cons (symBuf_matches_chunk16_cbd2 (by decide) (by decide) (by decide) hLen0 hCst0)
      (symBufsMatch_cons (symBuf_matches_bytes128 hBsLen) symBufsMatch_nil)
  have hB0 : ∀ i sb, ([sb0_0, sb1] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb h
    rcases i with _ | _ | i
    · cases h; rfl
    · cases h; rfl
    · cases h
  refine bufReaches_runBrChain 1 hB0 hSym hAlloca
    (e2_partA_step_0 base0 base1 zetasPtr (fun k => AsmCore.word128OfBytesLE s0 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0))
    hM0 fun m268_0 hM268_0 => ?_
  rcases e2_partB_step_0 base0 base1 zetasPtr (fun k => AsmCore.word128OfBytesLE s0 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112)
      _ _ _ _ _ _ _ _ _ _ _
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0) with
    ⟨a272_0, b272_0, senv0', sb0_0', hCh0, hSt0, hCond0, hArgs0, hBase0', hLen0', hDq0', hChunk0', hW0', hCst0', hOut0'⟩
  refine bufReaches_runBrChain 4 hB0 hSym hAlloca hCh0 hM268_0 fun m272_0 hM272_0 => ?_
  have hB272_0 := runBrChain_preserves_bases 4 hCh0 hB0
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk272 rfl hB272_0 hSym hAlloca hSt0
    (by rw [hCond0]; rfl) hM272_0 fun m1 hM1 => ?_
  simp only [ite_true, hArgs0, List.map_cons, List.map_nil, SymVal.eval, bases]
  rcases symBufsMatch_cons_elim hM1 with ⟨c0_1, mR1, rfl, hMc0_1, hMR1⟩
  rcases symBufsMatch_cons_elim hMR1 with ⟨c1_1, mN1, rfl, hMc1_1, hMN1⟩
  cases symBufsMatch_nil_elim hMN1
  rcases hMc0_1 with ⟨s1, rfl, hS1Len, hS1Bnd, hS1Const, hS1C16, hS1C8, hS1Ch⟩
  have hS1M : sb0_0'.Matches (.init base0 .full s1) := by
    rw [← hBase0', ← hDq0']; exact ⟨s1, rfl, hS1Len, hS1Bnd, hS1Const, hS1C16, hS1C8, hS1Ch⟩
  rw [hBase0', hDq0']
  rcases hMc1_1 with ⟨bs1, rfl, _, _, hBs1Const, _, _, _⟩
  have hBs1Eq : bs1 = bs := hBs1Const bs rfl
  subst bs1
  have hPres1 := symBuf_preserves_outside_pred (by decide) isCbd2LocalWritten16_sound hLen0 hLen0' hChunk0' hS1M hW0'
  have hCst1 : cbd2CstInStack s1 := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨idx, hlt, rfl⟩
    change ((cbd2SpillCache.map fun p => lookupNat sb0_0'.cache16 p.1) =
            (cbd2SpillCache.map fun p => some p.2)) at hCst0'
    have hGet := congrArg (fun l => l[idx]?) hCst0'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hGet
    exact (hS1M.get_cache16 hGet).2.2
  have hOutLo : ∀ m : Fin 16, (s1.drop (11984 + 16 * m.val)).take 16 = leBytes128 (hwCbd2OutVec (bs.take 64) m) := by
    intro m
    have hGet := congrArg (fun l => l[m.val]?) hOut0'
    simp only [List.getElem?_map, List.getElem?_range m.isLt,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact m.isLt), List.getElem_finRange,
      Fin.cast_mk, Option.map_some, Option.some.injEq] at hGet
    have hSl := (hS1M.get_cache16 hGet).2.2
    rw [leBytes128_eq_encodeLE] at hSl
    rw [hSl]
    have hEq := hwCbd2PartBVars_eq_hwCbd2OutVec (bs.take 64) m
    rw [word128OfBytesLE_take64 hBsLen (off := 0) (by decide),
        word128OfBytesLE_take64 hBsLen (off := 16) (by decide),
        word128OfBytesLE_take64 hBsLen (off := 32) (by decide),
        word128OfBytesLE_take64 hBsLen (off := 48) (by decide)] at hEq
    exact congrArg leBytes128 hEq
  -- Half 1: b267 (256, base1+64) -> b268 -> b272 -> b273
  let sb0_1 : SymBuf :=
    { base := base0, len := 22368, dq := .full,
      chunk16 := some (fun k => AsmCore.word128OfBytesLE s1 (16 * k)),
      cache16 := cbd2SpillCache }
  have hM1' : SymBufsMatch [sb0_1, sb1] [.init base0 .full s1, .init base1 .full bs] :=
    symBufsMatch_cons (symBuf_matches_chunk16_cbd2 (by decide) (by decide) (by decide) hPres1.1 hCst1)
      (symBufsMatch_cons (symBuf_matches_bytes128 hBsLen) symBufsMatch_nil)
  have hB1 : ∀ i sb, ([sb0_1, sb1] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb h
    rcases i with _ | _ | i
    · cases h; rfl
    · cases h; rfl
    · cases h
  refine bufReaches_runBrChain 1 hB1 hSym hAlloca
    (e2_partA_step_256 base0 base1 zetasPtr (fun k => AsmCore.word128OfBytesLE s1 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0))
    hM1' fun m268_1 hM268_1 => ?_
  rcases e2_partB_step_256 base0 base1 zetasPtr (fun k => AsmCore.word128OfBytesLE s1 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112)
      _ _ _ _ _ _ _ _ _ _ _
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0) with
    ⟨a272_1, b272_1, senv1', sb0_1', hCh1, hSt1, hCond1, hArgs1, hBase1', hLen1', hDq1', hChunk1', hW1', hCst1', hLoNone, hOut1'⟩
  refine bufReaches_runBrChain 4 hB1 hSym hAlloca hCh1 hM268_1 fun m272_1 hM272_1 => ?_
  have hB272_1 := runBrChain_preserves_bases 4 hCh1 hB1
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk272 rfl hB272_1 hSym hAlloca hSt1
    (by rw [hCond1]; rfl) hM272_1 fun m2 hM2 => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, hArgs1, List.map_cons, List.map_nil, SymVal.eval, bases]
  rcases symBufsMatch_cons_elim hM2 with ⟨c0_2, mR2, rfl, hMc0_2, hMR2⟩
  rcases symBufsMatch_cons_elim hMR2 with ⟨c1_2, mN2, rfl, hMc1_2, hMN2⟩
  cases symBufsMatch_nil_elim hMN2
  rcases hMc0_2 with ⟨s2, rfl, hS2Len, hS2Bnd, hS2Const, hS2C16, hS2C8, hS2Ch⟩
  have hS2M : sb0_1'.Matches (.init base0 .full s2) := by
    rw [← hBase1', ← hDq1']; exact ⟨s2, rfl, hS2Len, hS2Bnd, hS2Const, hS2C16, hS2C8, hS2Ch⟩
  rw [hBase1', hDq1']
  rcases hMc1_2 with ⟨bs2, rfl, _, _, hBs2Const, _, _, _⟩
  have hBs2Eq : bs2 = bs := hBs2Const bs rfl
  subst bs2
  have hPres2 := symBuf_preserves_outside_pred (by decide) isCbd2LocalWritten16_sound hPres1.1 hLen1' hChunk1' hS2M hW1'
  have hCst2 : cbd2CstInStack s2 := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨idx, hlt, rfl⟩
    change ((cbd2SpillCache.map fun p => lookupNat sb0_1'.cache16 p.1) =
            (cbd2SpillCache.map fun p => some p.2)) at hCst1'
    have hGet := congrArg (fun l => l[idx]?) hCst1'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hGet
    exact (hS2M.get_cache16 hGet).2.2
  have hPoly : (s2.drop 11984).take 512 = poly16ToBytes (neonCbd2Poly16 bs) := by
    have hSz : (neonCbd2Poly16 bs).size = 256 := (neonCbd2Poly16_spec hBsLen).1.1
    apply poly16ToBytes_of_slices16 hPres2.1 (by omega) hSz
    intro k
    rw [← hwCbd2Full_eq_polyVec128 bs k]
    by_cases hk : k.val < 16
    · rw [dite_eq_left hk]
      have hMiss := congrArg (fun l => l[k.val]?) hLoNone
      simp only [List.getElem?_map, List.getElem?_range hk, List.getElem?_replicate, hk, ↓reduceIte,
        Option.map_some, Option.some.injEq] at hMiss
      have hK16 : 16 * (749 + k.val) = 11984 + 16 * k.val := by omega
      have hCh := hS2M.get_chunk16 hChunk1' (by rw [hK16]; exact hMiss) (by rw [hLen1']; omega)
      rw [hK16, leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)] at hCh
      exact hCh.trans (hOutLo ⟨k.val, hk⟩)
    · rw [dite_eq_right hk]
      let m : Fin 16 := ⟨k.val - 16, by omega⟩
      have hGet := congrArg (fun l => l[m.val]?) hOut1'
      simp only [List.getElem?_map, List.getElem?_range m.isLt,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact m.isLt), List.getElem_finRange,
        Fin.cast_mk, Option.map_some, Option.some.injEq] at hGet
      have hSl := (hS2M.get_cache16 hGet).2.2
      have hOffEq : 11984 + 16 * k.val = 12240 + 16 * m.val := by simp [m]; omega
      rw [hOffEq, hSl, leBytes128_eq_encodeLE]
      have hEq := hwCbd2PartBVars_eq_hwCbd2OutVec (bs.drop 64) m
      rw [word128OfBytesLE_drop64 hBsLen (off := 0) (by decide),
          word128OfBytesLE_drop64 hBsLen (off := 16) (by decide),
          word128OfBytesLE_drop64 hBsLen (off := 32) (by decide),
          word128OfBytesLE_drop64 hBsLen (off := 48) (by decide)] at hEq
      exact congrArg leBytes128 hEq
  exact hCont s2 hPres2.1 hCst2 (fun idx hIdx hNW => (hPres2.2 idx hIdx hNW).trans (hPres1.2 idx hIdx hNW)) hPoly

private def b265OpsPre : List Op := (d768Blk 265).ops.take 53

private def b265OpsPost : List Op := (d768Blk 265).ops.drop 54

private def b266Ops : List Op := (d768Blk 266).ops

private theorem b265_ops_split :
    (d768Blk 265).ops =
      b265OpsPre ++ [Op.call 19 3 [23, 21, 17, 19, 15]] ++ b265OpsPost := rfl

private theorem b265_pre_step (zetasPtr x29Val : BitVec 64) :
    ∃ senvPre writesPre,
      stepStackOps 25792 [] b265OpsPre
        [.val (.int .w64 x29Val), .val (.int .w64 zetasPtr)] [] = some (senvPre, writesPre) ∧
      [23, 21, 17, 19, 15].map (symEnvGet senvPre) =
        [.ptr 0 24576, .ptr 0 22528, .val (.int .w64 128#64), .ptr 0 11984, .val (.int .w64 128#64)] ∧
      (writesPre.all fun wr =>
        Nat.ble (wr.1 + wr.2.1.bytes) 25792 &&
        ((Nat.beq wr.1 19280 && Nat.beq wr.2.1.bytes 1) ||
         (Nat.ble 22528 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 22656) ||
         (Nat.ble 24576 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 24608))) = true ∧
      (writesPre.all fun wr => disjointRange wr.1 wr.2.1.bytes 19248 32) = true ∧
      lookupLastWrite writesPre 19280 .w8 = some (.val (.int .w8 6#8)) ∧
      lookupLastWrite writesPre 24576 .w64 = some (.ptr 0 19248) ∧
      lookupLastWrite writesPre 24584 .w64 = some (.val (.int .w64 33#64)) ∧
      lookupLastWrite writesPre 24592 .w64 = some (.ptr 0 19248) ∧
      lookupLastWrite writesPre 24600 .w64 = some (.val (.int .w64 33#64)) := by
  refine ⟨_, _, rfl, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl
  · simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem b265_post_and_b266_step (base0 zetasPtr x29Val : BitVec 64)
    (retVal : Val) (f2 : Nat → BitVec 128)
    {senvPre : List SymVal} {writesPre : List (Nat × MemW × SymVal)}
    (hPre : stepStackOps 25792 [] b265OpsPre
      [.val (.int .w64 x29Val), .val (.int .w64 zetasPtr)] [] = some (senvPre, writesPre)) :
    let sb0 : SymBuf := { base := base0, len := 25792, dq := .full, chunk16 := some f2 }
    ∃ senv265 sb0_265 senv266 sb0_266,
      stepMlKemOpsFast emptySymMap allocaMap0 b265OpsPost (.val retVal :: senvPre) [sb0] =
        some (senv265, [sb0_265]) ∧
      stepMlKemOpsFast emptySymMap allocaMap0 b266Ops
        ([35, 33, 56, 87, 86, 15].map (symEnvGet senv265)).reverse [sb0_265] =
        some (senv266, [sb0_266]) ∧
      [23, 22, 21, 20, 19].map (symEnvGet senv266) =
        [.val (.int .w64 0#64), .ptr 0 22368, .ptr 0 11984,
         .val (.int .w64 zetasPtr), .val (.int .w64 x29Val)] ∧
      sb0_266.base = base0 ∧ sb0_266.len = 25792 ∧ sb0_266.dq = .full ∧ sb0_266.chunk16 = some f2 ∧
      (sb0_266.cache16.all fun p => isB265PostWritten16 p.1) = true ∧
      ((List.range 8).map fun m => lookupNat sb0_266.cache16 (22368 + 16 * m)) =
        ((List.range 8).map fun m => some (f2 (1408 + m))) := by
  injection hPre with hPair
  injection hPair with hSenv _
  subst hSenv
  intro sb0
  apply exists_senv2_of_fe
  simp only [d768EnvGet_toList]
  refine ⟨_, _, _, _, stepMlKemOpsFast_ofList_of_FE rfl, stepMlKemOpsFast_ofArgs_of_FE rfl,
    rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

/-- **Part B2 (`b265..b272 -> b273`)**: SHAKE-256(`coins‖6`) + `e2` CBD2.
    Preserves all bytes outside `b265Written` (including `t_hat`, `A^T`, `18160..19248`,
    `rHat[0..2]`, `e1[0..2]`, and all untouched Phase 7/8 stack slices). -/
private theorem decaps768V5_b265_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (post tailPost : List Val → SepProp)
    (stack coins : List (BitVec 8)) (zetasPtr x29Val : BitVec 64)
    (regs : RegEnv) (F : SepProp)
    (hCalls : Decaps768ReencNoiseCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hX29 : x29Val = ab 0 + 25856#64)
    (hStackLen : stack.length = 25792)
    (hCoinsLen : coins.length = 32)
    (hCoins19248 : (stack.drop 19248).take 32 = coins)
    (hCst : cbd2CstInStack stack)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25792 →
      (stack'.drop 11984).take 512 = poly16ToBytes (reencNoiseE2 coins) →
      (∀ idx < 25792, ¬ b265Written idx → stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 273 [.int .w64 zetasPtr, .int .w64 x29Val] regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 265 [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  let base0 := ab 0
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => base0 | _ => 0#64
  have hBlk265 : mlkemV5Decaps768_l1.blocks[265]? = some (d768Blk 265) := d768Blk_lookup (by decide)
  have hBlk266 : mlkemV5Decaps768_l1.blocks[266]? = some (d768Blk 266) := d768Blk_lookup (by decide)
  have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; rfl | succ _ => cases h
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  -- Step 1: Enter b265 and run b265OpsPre via stepStackOps
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768_local)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 265 hBlk265, promoteBlock_keptAllocaPlan_ops,
      b265_ops_split, List.map_append, List.map_append, List.map_singleton, List.append_assoc]
  rcases b265_pre_step zetasPtr x29Val with
    ⟨senvPre, writesPre, hPre, hCallArgs, hPreWr, hDisj19248, h19280, hD0, hD1, hD2, hD3⟩
  have hBndPre : ∀ wr ∈ writesPre, wr.1 + wr.2.1.bytes ≤ stack.length := by
    intro wr hMem
    have h := List.all_eq_true.mp hPreWr wr hMem
    simp only [Bool.and_eq_true, Nat.ble_eq] at h
    omega
  have hStartEnv : ([Val.int .w64 zetasPtr, Val.int .w64 x29Val]).reverse =
      ([SymVal.val (.int .w64 x29Val), SymVal.val (.int .w64 zetasPtr)]).map (SymVal.eval bases) := rfl
  rw [hStartEnv]
  refine arm64WpFuncM_of_stepStackOps (bases := bases) (base0 := base0) (len := 25792)
    rfl rfl hStackLen (by decide) (fun _ _ _ h => by cases h) hPre ?_
  let s1 := applyStackWrites bases writesPre stack
  have hS1Len : s1.length = 25792 := (applyStackWrites_length bases hBndPre).trans hStackLen
  have hS1Pres : ∀ idx < 25792, ¬ b265Written idx → s1[idx]? = stack[idx]? := by
    intro idx hIdx hNW
    have hDisjIdx : ∀ wr ∈ writesPre, disjointRange wr.1 wr.2.1.bytes idx 1 = true := by
      intro wr hMem
      have h := List.all_eq_true.mp hPreWr wr hMem
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
      rw [disjointRange_iff]
      unfold b265Written at hNW
      omega
    have hSlice := applyStackWrites_disjoint bases hBndPre hDisjIdx
    have hG := congrArg (fun l : List (BitVec 8) => l[0]?) hSlice
    simp only [List.getElem?_take, show 0 < 1 by omega, ↓reduceIte, List.getElem?_drop, Nat.add_zero] at hG
    exact hG
  -- Wait: extract msg = coins ++ [6#8] and desc at 24576
  have hS1Msg32 : (s1.drop 19248).take 32 = coins := by
    rw [applyStackWrites_disjoint bases hBndPre (fun wr hm => List.all_eq_true.mp hDisj19248 wr hm), hCoins19248]
  have hS1Byte6 : (s1.drop 19280).take 1 = [6#8] := by
    exact (applyStackWrites_lookupLastWrite bases hBndPre h19280)
  have hS1Msg : (s1.drop 19248).take 33 = coins ++ [6#8] := by
    have hSp := slice_append_eq (s := s1) (off := 19248) (a := 32) (b := 1)
    rw [hSp, hS1Msg32, hS1Byte6]
  have hS1Desc : (s1.drop 24576).take 32 =
      keccakSlicePairBytes (base0 + 19248#64) 33 (base0 + 19248#64) 33 := by
    have hW0 : (s1.drop 24576).take 8 = AsmCore.leBytes64 (base0 + 19248#64) := by
      simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBndPre hD0
    have hW1 : (s1.drop 24584).take 8 = AsmCore.leBytes64 33#64 := by
      simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBndPre hD1
    have hW2 : (s1.drop 24592).take 8 = AsmCore.leBytes64 (base0 + 19248#64) := by
      simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBndPre hD2
    have hW3 : (s1.drop 24600).take 8 = AsmCore.leBytes64 33#64 := by
      simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBndPre hD3
    have hSp1 := slice_append_eq (s := s1) (off := 24576) (a := 8) (b := 24)
    have hSp2 := slice_append_eq (s := s1) (off := 24584) (a := 8) (b := 16)
    have hSp3 := slice_append_eq (s := s1) (off := 24592) (a := 8) (b := 8)
    rw [hSp1, hSp2, hSp3, hW0, hW1, hW2, hW3]
    rfl
  -- Step 2: Call 19 3 (keccak2_136_1fSingle on coins ++ [6#8] -> 22528 and 11984)
  dsimp only [List.singleton_append, evalPromotedOps]
  have hArgsEval : envGetList (senvPre.map (SymVal.eval bases)) [23, 21, 17, 19, 15] =
      [.int .w64 (base0 + 24576#64), .int .w64 (base0 + 22528#64), .int .w64 128#64,
       .int .w64 (base0 + 11984#64), .int .w64 128#64] := by
    rw [envGetList_map_symVal, hCallArgs]; rfl
  rw [hArgsEval]
  let msg6 := coins ++ [6#8]
  have hMsg6Len : msg6.length = 33 := by simp [msg6, hCoinsLen]
  let sha6 := shake256List 128 msg6
  have hSha6Len : sha6.length = 128 := shake256List_length 128 msg6
  have hSp4 := ptsTo_split_4 (base := base0) (s := s1)
    (o1 := 11984) (l1 := 128) (o2 := 19248) (l2 := 33) (o3 := 22528) (l3 := 128) (o4 := 24576) (l4 := 32)
    (by decide) (by decide) (by decide) (by omega) (by omega)
  let spec := reencNoiseKeccak136_1fSingleFullV4Spec 3 128 .full .full (base0 + 19248#64)
    msg6 ((s1.drop 22528).take 128) ((s1.drop 11984).take 128)
  refine arm64WpFuncM_call spec (hCalls.keccak1fSingle_ok 128 (base0 + 19248#64) msg6 _ _)
    (F := ptsTo base0 .full (s1.take 11984) ∗
          ptsTo (base0 + 12112#64) .full ((s1.drop 12112).take 7136) ∗
          ptsTo (base0 + 19281#64) .full ((s1.drop 19281).take 3247) ∗
          ptsTo (base0 + 22656#64) .full ((s1.drop 22656).take 1920) ∗
          ptsTo (base0 + 24608#64) .full (s1.drop 24608) ∗ F) ?_ ?_
  · rw [hSp4, hS1Msg, hS1Desc]
    simp only [spec, reencNoiseKeccak136_1fSingleFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine AtomSep.Entails.trans ?_
      (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)))
    · rw [hMsg6Len]; sep_perm
    · refine ⟨Or.inr trivial, trivial, trivial, by omega,
        bv64_add_off_le hAb (by omega) (by decide),
        slice_length_eq (by omega), slice_length_eq (by omega)⟩
  · intro rets
    simp only [spec, reencNoiseKeccak136_1fSingleFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine elim_pure_4 fun hRetLen => ?_
    rcases List.length_eq_one_iff.mp hRetLen with ⟨retVal, rfl⟩
    let s2 := sliceReplace (sliceReplace s1 sha6 11984) sha6 22528
    have hRej4 := ptsTo_rejoin_4 (base := base0) (s := s1)
      (u1 := sha6) (u2 := msg6) (u3 := sha6)
      (u4 := keccakSlicePairBytes (base0 + 19248#64) msg6.length (base0 + 19248#64) msg6.length)
      (o1 := 11984) (l1 := 128) (o2 := 19248) (l2 := 33) (o3 := 22528) (l3 := 128) (o4 := 24576) (l4 := 32)
      (by decide) (by decide) (by decide) (by omega) (by omega)
      hSha6Len hMsg6Len hSha6Len (by simp)
    have hS2Eq :
        sliceReplace (sliceReplace (sliceReplace (sliceReplace s1 sha6 11984) msg6 19248) sha6 22528)
          (keccakSlicePairBytes (base0 + 19248#64) msg6.length (base0 + 19248#64) msg6.length) 24576 = s2 := by
      have h1 : (sliceReplace s1 sha6 11984).length = 25792 := by
        rw [sliceReplace_length (by omega), hS1Len]
      have h2 : sliceReplace (sliceReplace s1 sha6 11984) msg6 19248 = sliceReplace s1 sha6 11984 := by
        have hSame : ((sliceReplace s1 sha6 11984).drop 19248).take 33 = msg6 := by
          rw [sliceReplace_drop_take_disjoint (by omega) (by omega), hS1Msg]
        rw [← hSame]; exact sliceReplace_eq_self (by omega)
      rw [h2]
      have h3 : (sliceReplace (sliceReplace s1 sha6 11984) sha6 22528).length = 25792 := by
        rw [sliceReplace_length (by omega), h1]
      have hSame4 : ((sliceReplace (sliceReplace s1 sha6 11984) sha6 22528).drop 24576).take 32 =
          keccakSlicePairBytes (base0 + 19248#64) msg6.length (base0 + 19248#64) msg6.length := by
        rw [sliceReplace_drop_take_disjoint (by omega) (by omega),
            sliceReplace_drop_take_disjoint (by omega) (by omega), hMsg6Len, hS1Desc]
      rw [← hSame4]; exact sliceReplace_eq_self (by omega)
    rw [hS2Eq] at hRej4
    have hS2Len : s2.length = 25792 := by
      have h1 : (sliceReplace s1 sha6 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
      rw [sliceReplace_length (by omega), h1]
    have hS2Sha : (s2.drop 22528).take 128 = sha6 := by
      have h1 : (sliceReplace s1 sha6 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
      simpa [s2, hSha6Len] using sliceReplace_self (s := sliceReplace s1 sha6 11984) (u := sha6) (off := 22528) (by omega)
    have hS2Pres : ∀ idx < 25792, ¬ b265Written idx → s2[idx]? = stack[idx]? := by
      intro idx hIdx hNW
      have h1Len : (sliceReplace s1 sha6 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
      have hOut2 : idx < 22528 ∨ 22528 + sha6.length ≤ idx := by unfold b265Written at hNW; omega
      have hOut1 : idx < 11984 ∨ 11984 + sha6.length ≤ idx := by unfold b265Written at hNW; omega
      rw [sliceReplace_getElem?_outside (by omega) hOut2, sliceReplace_getElem?_outside (by omega) hOut1]
      exact hS1Pres idx hIdx hNW
    -- Step 3: Post-call b265OpsPost + b266 via stepMlKemOpsFast
    rcases b265_post_and_b266_step base0 zetasPtr x29Val retVal (fun k => AsmCore.word128OfBytesLE s2 (16 * k)) hPre with
      ⟨senv265, sb0_265, senv266, sb0_266, hPost265, hStep266, hArgs267, hBase66, hLen66, hDq66, hCh66, hW66, hCopy66⟩
    let sb0_init : SymBuf :=
      { base := base0, len := 25792, dq := .full,
        chunk16 := some (fun k => AsmCore.word128OfBytesLE s2 (16 * k)) }
    have hM2 : SymBufsMatch [sb0_init] [.init base0 .full s2] :=
      symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hS2Len) symBufsMatch_nil
    have hB2 : ∀ i sb, ([sb0_init] : List SymBuf)[i]? = some sb → sb.base = bases i := by
      intro i sb h; rcases i with _ | i
      · cases h; rfl
      · simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h
    refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init base0 .full s2] ∗ F)
      (by dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; rw [← hRej4]; sep_perm) ?_
    have hAppNil : b265OpsPost.map PromotedOp.orig = b265OpsPost.map PromotedOp.orig ++ [] := by simp
    have hRetCons : [retVal].reverse ++ senvPre.map (SymVal.eval bases) =
        (.val retVal :: senvPre).map (SymVal.eval bases) := rfl
    rw [hAppNil, hRetCons]
    refine arm64WpFuncM_of_stepMlKemOpsFast hB2 hSym hAlloca hPost265 hM2 fun m265 hM265 => ?_
    dsimp only [evalPromotedOps, evalPromotedTerm]
    have hTerm265 : (d768Blk 265).term =
        Term.br 266 [35, 33, 56, 87, 86, 15] := rfl
    rw [hTerm265]
    dsimp only [evalPromotedTerm]
    rw [arm64WpFuncM_ret]
    refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768_local)
    rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 266 hBlk266, promoteBlock_keptAllocaPlan_ops]
    have hB265 : ∀ i sb, ([sb0_265] : List SymBuf)[i]? = some sb → sb.base = bases i :=
      stepMlKemOpsFast_preserves_bases hPost265 hB2
    have hArgs266Eq : (envGetList (senv265.map (SymVal.eval bases)) [35, 33, 56, 87, 86, 15]).reverse =
        (([35, 33, 56, 87, 86, 15].map (symEnvGet senv265)).reverse).map (SymVal.eval bases) := by
      rw [envGetList_map_symVal, List.map_reverse]
    have hAppNil2 : (d768Blk 266).ops.map PromotedOp.orig = b266Ops.map PromotedOp.orig ++ [] := by
      rw [List.append_nil]; rfl
    rw [hAppNil2, hArgs266Eq]
    refine arm64WpFuncM_of_stepMlKemOpsFast hB265 hSym hAlloca hStep266 hM265 fun m266 hM266 => ?_
    dsimp only [evalPromotedOps]
    have hTerm266 : (d768Blk 266).term =
        Term.br 267 [23, 22, 21, 20, 19] := rfl
    rw [hTerm266]
    dsimp only [evalPromotedTerm]
    rw [arm64WpFuncM_ret]
    have hArgs267Eq : envGetList (senv266.map (SymVal.eval bases)) [23, 22, 21, 20, 19] =
        [.int .w64 0#64, .int .w64 (base0 + 22368#64), .int .w64 (base0 + 11984#64),
         .int .w64 zetasPtr, .int .w64 (base0 + 25856#64)] := by
      rw [envGetList_map_symVal, hArgs267, hX29]; rfl
    rw [hArgs267Eq]
    rcases symBufsMatch_cons_elim hM266 with ⟨c0_3, mN3, rfl, hMc0_3, hMN3⟩
    cases symBufsMatch_nil_elim hMN3
    rcases hMc0_3 with ⟨s3, rfl, hS3Len, hS3Bnd, hS3Const, hS3C16, hS3C8, hS3Ch⟩
    have hS3M : sb0_266.Matches (.init base0 .full s3) := by
      rw [← hBase66, ← hDq66]; exact ⟨s3, rfl, hS3Len, hS3Bnd, hS3Const, hS3C16, hS3C8, hS3Ch⟩
    have hPres3 := symBuf_preserves_outside_pred (by decide) isB265PostWritten16_sound hS2Len hLen66 hCh66 hS3M hW66
    have hS3Pres : ∀ idx < 25792, ¬ b265Written idx → s3[idx]? = stack[idx]? :=
      fun idx hIdx hNW => (hPres3.2 idx hIdx hNW).trans (hS2Pres idx hIdx hNW)
    have hS3Sha : (s3.drop 22368).take 128 = sha6 := by
      apply List.ext_getElem
      · simp [hPres3.1, hSha6Len]
      · intro i hi1 hi2
        have hi : i < 128 := by rw [hSha6Len] at hi2; exact hi2
        let m := i / 16
        let r := i % 16
        have hm : m < 8 := by omega
        have hr : r < 16 := Nat.mod_lt _ (by omega)
        have hGet := congrArg (fun l => l[m]?) hCopy66
        simp only [List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.some.injEq] at hGet
        have hSl := (hS3M.get_cache16 hGet).2.2
        rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)] at hSl
        have h16m : 16 * (1408 + m) = 22528 + 16 * m := by omega
        rw [h16m] at hSl
        have hEq := congrArg (fun l : List (BitVec 8) => l[r]?) hSl
        simp only [List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop] at hEq
        have hIdx1 : 22368 + 16 * m + r = 22368 + i := by omega
        have hIdx2 : 22528 + 16 * m + r = 22528 + i := by omega
        rw [hIdx1, hIdx2] at hEq
        have hShaGet := congrArg (fun l : List (BitVec 8) => l[i]?) hS2Sha
        simp only [List.getElem?_take, hi, ↓reduceIte, List.getElem?_drop] at hShaGet
        have hFin := hEq.trans hShaGet
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi2] at hFin
        simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hFin
    have hS3Cst : cbd2CstInStack (s3.take 22368) := by
      intro p hp
      have hRange : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
        simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hOrig := hCst p hp
      have hSame : ((s3.take 22368).drop p.1).take 16 = (stack.drop p.1).take 16 := by
        apply List.ext_getElem
        · simp [hPres3.1, hStackLen]; omega
        · intro j hj1 hj2
          have hj : j < 16 := by simp at hj2; exact hj2.1
          -- p.1 + j ∈ [2032..2384): untouched by writesPre, keccak, and b265Post!
          have hDisjPre : ∀ wr ∈ writesPre, disjointRange wr.1 wr.2.1.bytes (p.1 + j) 1 = true := by
            intro wr hMem
            have h := List.all_eq_true.mp hPreWr wr hMem
            simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at h
            rw [disjointRange_iff]; omega
          have hS1j : s1[p.1 + j]? = stack[p.1 + j]? := by
            have hSl := applyStackWrites_disjoint bases hBndPre hDisjPre
            have hG := congrArg (fun l : List (BitVec 8) => l[0]?) hSl
            simpa using hG
          have hS2j : s2[p.1 + j]? = s1[p.1 + j]? := by
            have h1Len : (sliceReplace s1 sha6 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
            rw [sliceReplace_getElem?_outside (by omega) (by omega), sliceReplace_getElem?_outside (by omega) (by omega)]
          have hS3j : s3[p.1 + j]? = s2[p.1 + j]? := by
            have hNotPost : ∀ wr ∈ sb0_266.cache16, ¬ (wr.1 = 16 * ((p.1 + j) / 16)) := by
              intro wr hMem
              have hW := List.all_eq_true.mp hW66 wr hMem
              simp only [isB265PostWritten16, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq,
                Nat.ble_eq, Nat.blt_eq] at hW
              omega
            have hMiss : lookupNat sb0_266.cache16 (16 * ((p.1 + j) / 16)) = none := by
              cases hLk : lookupNat sb0_266.cache16 (16 * ((p.1 + j) / 16)) with
              | none => rfl
              | some v => exact absurd rfl (hNotPost _ (lookupNat_mem hLk))
            have hCh := hS3M.get_chunk16 hCh66 hMiss (by rw [hLen66]; omega)
            rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)] at hCh
            have hG := congrArg (fun l : List (BitVec 8) => l[(p.1 + j) % 16]?) hCh
            have hMod : (p.1 + j) % 16 < 16 := Nat.mod_lt _ (by omega)
            simp only [List.getElem?_take, hMod, ↓reduceIte, List.getElem?_drop] at hG
            have hDiv : 16 * ((p.1 + j) / 16) + (p.1 + j) % 16 = p.1 + j := by omega
            simpa [hDiv] using hG
          have hTot := hS3j.trans (hS2j.trans hS1j)
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hTot
          simp only [List.getElem_take, List.getElem_drop]
          exact Option.some.inj hTot
      rw [hSame, hOrig]
    -- Step 4: Split s3 into [0..22368), [22368..22496), [22496..25792) and run e2_cbd2_bufReaches!
    have hSp3 := ptsTo_split_slice (base := base0) (s := s3) (off := 22368) (len := 128)
      (by omega) (by omega)
    let Stop : StepOutcome → BufMem → Prop := fun out m' =>
      ∃ s4lo : List (BitVec 8),
        out = .jump 273 [.int .w64 zetasPtr, .int .w64 (base0 + 25856#64)] regs ∧
        m' = [.init base0 .full s4lo, .init (base0 + 22368#64) .full sha6] ∧
        s4lo.length = 22368 ∧
        (∀ idx < 22368, ¬ cbd2LocalWritten idx → s4lo[idx]? = (s3.take 22368)[idx]?) ∧
        (s4lo.drop 11984).take 512 = poly16ToBytes (neonCbd2Poly16 sha6)
    have hSplit3 : (interpBufMem arm64V4Arch.logic [.init sb0_266.base sb0_266.dq s3] ∗ F) ⊢
        (interpBufMem arm64V4Arch.logic [.init base0 .full (s3.take 22368), .init (base0 + 22368#64) .full sha6] ∗
         (ptsTo (base0 + 22496#64) .full (s3.drop 22496) ∗ F)) := by
      dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
      rw [hBase66, hDq66, hSp3, hS3Sha]
      sep_perm
    refine AtomSep.Entails.trans hSplit3 ?_
    refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768_local
      (bufReaches_keptAllocaPlan (sz := 25792) (e2_cbd2_bufReaches (Stop := Stop) rfl
        (by simp [hPres3.1]) hSha6Len hS3Cst fun s4lo hL4 _ hP4 hPoly4 =>
          BufReaches.done _ _ _ _ (by exact ⟨s4lo, rfl, rfl, hL4, hP4, hPoly4⟩)))
      ?_ (fun _ _ _ hS => by rcases hS with ⟨_, hEq, _⟩; cases hEq)
    intro nb nvs nrs m' hStop
    rcases hStop with ⟨s4lo, hOut, rfl, hL4, hP4, hPoly4⟩
    injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
    let s4 := s4lo ++ sha6 ++ s3.drop 22496
    have hS4Len : s4.length = 25792 := by simp [s4, hL4, hSha6Len, hPres3.1]
    have hRej3 : (interpBufMem arm64V4Arch.logic [.init base0 .full s4lo, .init (base0 + 22368#64) .full sha6] ∗
        (ptsTo (base0 + 22496#64) .full (s3.drop 22496) ∗ F)) ⊢ (ptsTo base0 .full s4 ∗ F) := by
      dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
      have hJ1 : ptsTo base0 .full (s4lo ++ sha6) =
          (ptsTo base0 .full s4lo ∗ ptsTo (base0 + 22368#64) .full sha6) := by
        simpa [hL4] using ptsTo_append_eq (base := base0) (dq := .full) (a := s4lo) (b := sha6) (by simp [hL4, hSha6Len])
      have hJ2 : ptsTo base0 .full s4 =
          (ptsTo base0 .full (s4lo ++ sha6) ∗ ptsTo (base0 + 22496#64) .full (s3.drop 22496)) := by
        simpa [s4, hL4, hSha6Len] using ptsTo_append_eq (base := base0) (dq := .full) (a := s4lo ++ sha6) (b := s3.drop 22496)
          (by simp [hL4, hSha6Len, hPres3.1])
      rw [hJ2, hJ1]; sep_perm
    refine AtomSep.Entails.trans hRej3 ?_
    rw [← hX29]
    refine hCont s4 hS4Len ?_ ?_
    · have hE2 : (s4.drop 11984).take 512 = (s4lo.drop 11984).take 512 := by
        dsimp only [s4]
        rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hL4])]
      rw [hE2, hPoly4]; rfl
    · intro idx hIdx hNW
      by_cases hLt : idx < 22368
      · have hNotCbd : ¬ cbd2LocalWritten idx := by
          unfold cbd2LocalWritten; unfold b265Written at hNW; omega
        have h4lo : s4[idx]? = s4lo[idx]? := by
          dsimp only [s4]
          rw [List.append_assoc, List.getElem?_append_left (by omega)]
        rw [h4lo, hP4 idx hLt hNotCbd, List.getElem?_take_of_lt hLt]
        exact hS3Pres idx hIdx hNW
      · have hGe : 22496 ≤ idx := by unfold b265Written at hNW; omega
        have h4hi : s4[idx]? = s3[idx]? := by
          dsimp only [s4]
          rw [List.getElem?_append_right (by simp [hL4, hSha6Len]; omega), List.getElem?_drop]
          congr 1; simp [hL4, hSha6Len]; omega
        rw [h4hi]
        exact hS3Pres idx hIdx hNW

/-! ### Part B1 (`b254..b264 -> b265`): SHAKE-256(`coins‖3,4,5`) + `e1[0..2]` CBD2 -/

private structure Cbd2K where
  k460 : BitVec 128
  k470 : BitVec 128
  k480 : BitVec 128
  k490 : BitVec 128
  k4a0 : BitVec 128
  k4b0 : BitVec 128
  k4c0 : BitVec 128
  k4d0 : BitVec 128
  k4e0 : BitVec 128
  k4f0 : BitVec 128
  k500 : BitVec 128
  k510 : BitVec 128
  k520 : BitVec 128
  k530 : BitVec 128
  k540 : BitVec 128
  k550 : BitVec 128
  k560 : BitVec 128
  k570 : BitVec 128
  k580 : BitVec 128
  k590 : BitVec 128
  k5a0 : BitVec 128
  k5b0 : BitVec 128

private def cbd2KActual : Cbd2K where
  k460 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0
  k470 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0
  k480 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0
  k490 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0
  k4a0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0
  k4b0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0
  k4c0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0
  k4d0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0
  k4e0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0
  k4f0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0
  k500 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0
  k510 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0
  k520 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0
  k530 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0
  k540 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0
  k550 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0
  k560 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0
  k570 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0
  k580 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0
  k590 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0
  k5a0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0
  k5b0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0

private def cbd2SpillCacheK (k : Cbd2K) : List (Nat × BitVec 128) :=
  cbd2SpillCacheVars k.k460 k.k470 k.k480 k.k490 k.k4a0 k.k4b0 k.k4c0 k.k4d0 k.k4e0 k.k4f0 k.k500
    k.k510 k.k520 k.k530 k.k540 k.k550 k.k560 k.k570 k.k580 k.k590 k.k5a0 k.k5b0

private def b263Ops : List Op := (d768Blk 263).ops
private def b264Ops : List Op := (d768Blk 264).ops

private theorem e1_partA_step_0 (base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 128) (k : Cbd2K) :
    let sb0 : SymBuf :=
      { base := base0, len := 22368, dq := .full, chunk16 := some f0, cache16 := cbd2SpillCacheK k }
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    let sargs : List SymVal :=
      [.val (.int .w64 iVal), .val (.int .w64 inBaseVal), .val (.int .w64 dstPtrVal),
       .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
       .val (.int .w64 iNextVal), .ptr 0 11984, .val (.int .w64 0#64), .ptr 1 0]
    let (e0, o0, e1, o1, e2, o2, e3, o3, s1, s2, s3) := hwCbd2PartAVars c0 c1 c2 c3 k.k460 k.k470 k.k480 k.k490
    runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 1 258 sargs [sb0, sb1] =
      some (259,
        [.val (.int .w64 iVal), .val (.int .w64 inBaseVal), .val (.int .w64 dstPtrVal),
         .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
         .val (.v128 s3), .val (.v128 s1), .val (.int .w64 iNextVal), .ptr 0 11984,
         .val (.v128 o2), .val (.v128 e1), .val (.int .w64 0#64),
         .val (.v128 s2), .val (.v128 o3), .val (.v128 e3),
         .val (.v128 o0), .val (.v128 e0), .val (.v128 o1), .val (.v128 e2),
         .val (.v128 0x00030003000300030003000300030003#128),
         .ptr 1 64, .ptr 0 1920, .ptr 0 1888],
        [sb0, sb1]) :=
  runBrChainFE_sound rfl

private theorem e1_partA_step_256 (base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 128) (k : Cbd2K) :
    let sb0 : SymBuf :=
      { base := base0, len := 22368, dq := .full, chunk16 := some f0, cache16 := cbd2SpillCacheK k }
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    let sargs : List SymVal :=
      [.val (.int .w64 iVal), .val (.int .w64 inBaseVal), .val (.int .w64 dstPtrVal),
       .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
       .val (.int .w64 iNextVal), .ptr 0 11984, .val (.int .w64 256#64), .ptr 1 64]
    let (e0, o0, e1, o1, e2, o2, e3, o3, s1, s2, s3) := hwCbd2PartAVars c4 c5 c6 c7 k.k460 k.k470 k.k480 k.k490
    runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 1 258 sargs [sb0, sb1] =
      some (259,
        [.val (.int .w64 iVal), .val (.int .w64 inBaseVal), .val (.int .w64 dstPtrVal),
         .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
         .val (.v128 s3), .val (.v128 s1), .val (.int .w64 iNextVal), .ptr 0 11984,
         .val (.v128 o2), .val (.v128 e1), .val (.int .w64 256#64),
         .val (.v128 s2), .val (.v128 o3), .val (.v128 e3),
         .val (.v128 o0), .val (.v128 e0), .val (.v128 o1), .val (.v128 e2),
         .val (.v128 0x00030003000300030003000300030003#128),
         .ptr 1 128, .ptr 0 1920, .ptr 0 1888],
        [sb0, sb1]) :=
  runBrChainFE_sound rfl

private def e1PartBRun (outOff inNext : Nat)
    (base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7 e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3 : BitVec 128) (k : Cbd2K) :=
  let sb0 : SymBuf :=
    { base := base0, len := 22368, dq := .full, chunk16 := some f0, cache16 := cbd2SpillCacheK k }
  let sb1 : SymBuf :=
    { base := base1, len := 128, dq := .full, constBytes := bsOpt,
      cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
  let sargs : List SymVal :=
    [.val (.int .w64 iVal), .val (.int .w64 inBaseVal), .val (.int .w64 dstPtrVal),
     .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
     .val (.v128 s3), .val (.v128 s1), .val (.int .w64 iNextVal), .ptr 0 11984,
     .val (.v128 o2), .val (.v128 e1), .val (.int .w64 (BitVec.ofNat 64 outOff)),
     .val (.v128 s2), .val (.v128 o3), .val (.v128 e3),
     .val (.v128 o0), .val (.v128 e0), .val (.v128 o1), .val (.v128 e2),
     .val (.v128 0x00030003000300030003000300030003#128),
     .ptr 1 inNext, .ptr 0 1920, .ptr 0 1888]
  runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 4 259 sargs [sb0, sb1]

private theorem e1_partB_step_0 (base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7 e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3 : BitVec 128) (k : Cbd2K) :
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    ∃ a263 b263 senv' sb0',
      e1PartBRun 0 64 base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr f0 bsOpt
        c0 c1 c2 c3 c4 c5 c6 c7 e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3 k = some (263, a263, b263) ∧
      stepMlKemOpsFast emptySymMap allocaMap0 b263Ops a263.reverse b263 = some (senv', [sb0', sb1]) ∧
      symEnvGet senv' 0 = .val (.bool true) ∧
      [55, 54, 53, 52, 51, 47, 46, 43, 30].map (symEnvGet senv') =
        [.val (.int .w64 iVal), .val (.int .w64 inBaseVal), .val (.int .w64 dstPtrVal),
         .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
         .val (.int .w64 iNextVal), .ptr 0 11984, .val (.int .w64 256#64), .ptr 1 64] ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isCbd2LocalWritten16 p.1) = true ∧
      ((cbd2SpillCacheK k).map fun p => lookupNat sb0'.cache16 p.1) =
        ((cbd2SpillCacheK k).map fun p => some p.2) ∧
      ((List.range 16).map fun m => lookupNat sb0'.cache16 (11984 + 16 * m)) =
        ((List.finRange 16).map fun m => some (hwCbd2PartBVars e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
          k.k4a0 k.k4b0 k.k4c0 k.k4d0 k.k4e0 k.k4f0 k.k500 k.k510 k.k520 k.k530 k.k540 k.k550
          k.k560 k.k570 k.k580 k.k590 k.k5a0 k.k5b0 m)) := by
  intro sb1
  dsimp only [e1PartBRun]
  rw [runBrChain_eq_FE]
  apply exists_ab_senv_of_fe
  simp only [d768EnvGet_toList]
  refine ⟨_, _, _, _, rfl, stepMlKemOpsFast_ofArgs_of_FE rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem e1_partB_step_256 (base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7 e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3 : BitVec 128) (k : Cbd2K) :
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    ∃ a263 b263 senv' sb0',
      e1PartBRun 256 128 base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr f0 bsOpt
        c0 c1 c2 c3 c4 c5 c6 c7 e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3 k = some (263, a263, b263) ∧
      stepMlKemOpsFast emptySymMap allocaMap0 b263Ops a263.reverse b263 = some (senv', [sb0', sb1]) ∧
      symEnvGet senv' 0 = .val (.bool false) ∧
      [55, 54, 53, 52, 51, 47, 46].map (symEnvGet senv') =
        [.val (.int .w64 iVal), .val (.int .w64 inBaseVal), .val (.int .w64 dstPtrVal),
         .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
         .val (.int .w64 iNextVal), .ptr 0 11984] ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isCbd2LocalWritten16 p.1) = true ∧
      ((cbd2SpillCacheK k).map fun p => lookupNat sb0'.cache16 p.1) =
        ((cbd2SpillCacheK k).map fun p => some p.2) ∧
      ((List.range 16).map fun m => lookupNat sb0'.cache16 (11984 + 16 * m)) =
        List.replicate 16 none ∧
      ((List.range 16).map fun m => lookupNat sb0'.cache16 (12240 + 16 * m)) =
        ((List.finRange 16).map fun m => some (hwCbd2PartBVars e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
          k.k4a0 k.k4b0 k.k4c0 k.k4d0 k.k4e0 k.k4f0 k.k500 k.k510 k.k520 k.k530 k.k540 k.k550
          k.k560 k.k570 k.k580 k.k590 k.k5a0 k.k5b0 m)) := by
  intro sb1
  dsimp only [e1PartBRun]
  rw [runBrChain_eq_FE]
  apply exists_ab_senv_of_fe
  simp only [d768EnvGet_toList]
  refine ⟨_, _, _, _, rfl, stepMlKemOpsFast_ofArgs_of_FE rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem e1_cbd2_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr : BitVec 64} {s0 bs : List (BitVec 8)}
    (hAb0 : ab 0 = base0) (hLen0 : s0.length = 22368) (hBsLen : bs.length = 128)
    (hCst0 : cbd2CstInStack s0)
    (hCont : ∀ s2 : List (BitVec 8),
      s2.length = 22368 → cbd2CstInStack s2 →
      (∀ idx < 22368, ¬ cbd2LocalWritten idx → s2[idx]? = s0[idx]?) →
      (s2.drop 11984).take 512 = poly16ToBytes (neonCbd2Poly16 bs) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 264
        [.int .w64 iVal, .int .w64 inBaseVal, .int .w64 dstPtrVal,
         .int .w64 zetasPtr, .int .w64 (base0 + 25856#64),
         .int .w64 iNextVal, .int .w64 (base0 + 11984#64)] rs
        [.init base0 .full s2, .init base1 .full bs] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 258
      [.int .w64 iVal, .int .w64 inBaseVal, .int .w64 dstPtrVal,
       .int .w64 zetasPtr, .int .w64 (base0 + 25856#64),
       .int .w64 iNextVal, .int .w64 (base0 + 11984#64), .int .w64 0#64, .int .w64 base1] rs
      [.init base0 .full s0, .init base1 .full bs] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => base0 | 1 => base1 | _ => 0#64
  have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  let sb1 : SymBuf :=
    { base := base1, len := 128, dq := .full, constBytes := some bs,
      cache16 := [(0, AsmCore.word128OfBytesLE bs 0), (16, AsmCore.word128OfBytesLE bs 16),
                  (32, AsmCore.word128OfBytesLE bs 32), (48, AsmCore.word128OfBytesLE bs 48),
                  (64, AsmCore.word128OfBytesLE bs 64), (80, AsmCore.word128OfBytesLE bs 80),
                  (96, AsmCore.word128OfBytesLE bs 96), (112, AsmCore.word128OfBytesLE bs 112)] }
  have hBlk263 : mlkemV5Decaps768_l1.blocks[263]? = some (d768Blk 263) := d768Blk_lookup (by decide)
  let sb0_0 : SymBuf :=
    { base := base0, len := 22368, dq := .full,
      chunk16 := some (fun k => AsmCore.word128OfBytesLE s0 (16 * k)),
      cache16 := cbd2SpillCache }
  have hM0 : SymBufsMatch [sb0_0, sb1] [.init base0 .full s0, .init base1 .full bs] :=
    symBufsMatch_cons (symBuf_matches_chunk16_cbd2 (by decide) (by decide) (by decide) hLen0 hCst0)
      (symBufsMatch_cons (symBuf_matches_bytes128 hBsLen) symBufsMatch_nil)
  have hB0 : ∀ i sb, ([sb0_0, sb1] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb h
    rcases i with _ | _ | i
    · cases h; rfl
    · cases h; rfl
    · cases h
  refine bufReaches_runBrChain 1 hB0 hSym hAlloca
    (e1_partA_step_0 base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr
      (fun k => AsmCore.word128OfBytesLE s0 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112) cbd2KActual)
    hM0 fun m259_0 hM259_0 => ?_
  rcases e1_partB_step_0 base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr
      (fun k => AsmCore.word128OfBytesLE s0 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112)
      _ _ _ _ _ _ _ _ _ _ _ cbd2KActual with
    ⟨a263_0, b263_0, senv0', sb0_0', hCh0, hSt0, hCond0, hArgs0, hBase0', hLen0', hDq0', hChunk0', hW0', hCst0', hOut0'⟩
  refine bufReaches_runBrChain 4 hB0 hSym hAlloca hCh0 hM259_0 fun m263_0 hM263_0 => ?_
  have hB263_0 := runBrChain_preserves_bases 4 hCh0 hB0
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk263 rfl hB263_0 hSym hAlloca hSt0
    (by rw [hCond0]; rfl) hM263_0 fun m1 hM1 => ?_
  simp only [ite_true, hArgs0, List.map_cons, List.map_nil, SymVal.eval, bases]
  rcases symBufsMatch_cons_elim hM1 with ⟨c0_1, mR1, rfl, hMc0_1, hMR1⟩
  rcases symBufsMatch_cons_elim hMR1 with ⟨c1_1, mN1, rfl, hMc1_1, hMN1⟩
  cases symBufsMatch_nil_elim hMN1
  rcases hMc0_1 with ⟨s1, rfl, hS1Len, hS1Bnd, hS1Const, hS1C16, hS1C8, hS1Ch⟩
  have hS1M : sb0_0'.Matches (.init base0 .full s1) := by
    rw [← hBase0', ← hDq0']; exact ⟨s1, rfl, hS1Len, hS1Bnd, hS1Const, hS1C16, hS1C8, hS1Ch⟩
  rw [hBase0', hDq0']
  rcases hMc1_1 with ⟨bs1, rfl, _, _, hBs1Const, _, _, _⟩
  have hBs1Eq : bs1 = bs := hBs1Const bs rfl
  subst bs1
  have hPres1 := symBuf_preserves_outside_pred (by decide) isCbd2LocalWritten16_sound hLen0 hLen0' hChunk0' hS1M hW0'
  have hCst1 : cbd2CstInStack s1 := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨idx, hlt, rfl⟩
    change ((cbd2SpillCache.map fun p => lookupNat sb0_0'.cache16 p.1) =
            (cbd2SpillCache.map fun p => some p.2)) at hCst0'
    have hGet := congrArg (fun l => l[idx]?) hCst0'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hGet
    exact (hS1M.get_cache16 hGet).2.2
  have hOutLo : ∀ m : Fin 16, (s1.drop (11984 + 16 * m.val)).take 16 = leBytes128 (hwCbd2OutVec (bs.take 64) m) := by
    intro m
    have hGet := congrArg (fun l => l[m.val]?) hOut0'
    simp only [List.getElem?_map, List.getElem?_range m.isLt,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact m.isLt), List.getElem_finRange,
      Fin.cast_mk, Option.map_some, Option.some.injEq] at hGet
    have hSl := (hS1M.get_cache16 hGet).2.2
    rw [leBytes128_eq_encodeLE] at hSl
    rw [hSl]
    have hEq := hwCbd2PartBVars_eq_hwCbd2OutVec (bs.take 64) m
    rw [word128OfBytesLE_take64 hBsLen (off := 0) (by decide),
        word128OfBytesLE_take64 hBsLen (off := 16) (by decide),
        word128OfBytesLE_take64 hBsLen (off := 32) (by decide),
        word128OfBytesLE_take64 hBsLen (off := 48) (by decide)] at hEq
    exact congrArg leBytes128 hEq
  let sb0_1 : SymBuf :=
    { base := base0, len := 22368, dq := .full,
      chunk16 := some (fun k => AsmCore.word128OfBytesLE s1 (16 * k)),
      cache16 := cbd2SpillCache }
  have hM1' : SymBufsMatch [sb0_1, sb1] [.init base0 .full s1, .init base1 .full bs] :=
    symBufsMatch_cons (symBuf_matches_chunk16_cbd2 (by decide) (by decide) (by decide) hPres1.1 hCst1)
      (symBufsMatch_cons (symBuf_matches_bytes128 hBsLen) symBufsMatch_nil)
  have hB1 : ∀ i sb, ([sb0_1, sb1] : List SymBuf)[i]? = some sb → sb.base = bases i := by
    intro i sb h
    rcases i with _ | _ | i
    · cases h; rfl
    · cases h; rfl
    · cases h
  refine bufReaches_runBrChain 1 hB1 hSym hAlloca
    (e1_partA_step_256 base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr
      (fun k => AsmCore.word128OfBytesLE s1 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112) cbd2KActual)
    hM1' fun m259_1 hM259_1 => ?_
  rcases e1_partB_step_256 base0 base1 iVal iNextVal inBaseVal dstPtrVal zetasPtr
      (fun k => AsmCore.word128OfBytesLE s1 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112)
      _ _ _ _ _ _ _ _ _ _ _ cbd2KActual with
    ⟨a263_1, b263_1, senv1', sb0_1', hCh1, hSt1, hCond1, hArgs1, hBase1', hLen1', hDq1', hChunk1', hW1', hCst1', hLoNone, hOut1'⟩
  refine bufReaches_runBrChain 4 hB1 hSym hAlloca hCh1 hM259_1 fun m263_1 hM263_1 => ?_
  have hB263_1 := runBrChain_preserves_bases 4 hCh1 hB1
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk263 rfl hB263_1 hSym hAlloca hSt1
    (by rw [hCond1]; rfl) hM263_1 fun m2 hM2 => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, hArgs1, List.map_cons, List.map_nil, SymVal.eval, bases]
  rcases symBufsMatch_cons_elim hM2 with ⟨c0_2, mR2, rfl, hMc0_2, hMR2⟩
  rcases symBufsMatch_cons_elim hMR2 with ⟨c1_2, mN2, rfl, hMc1_2, hMN2⟩
  cases symBufsMatch_nil_elim hMN2
  rcases hMc0_2 with ⟨s2, rfl, hS2Len, hS2Bnd, hS2Const, hS2C16, hS2C8, hS2Ch⟩
  have hS2M : sb0_1'.Matches (.init base0 .full s2) := by
    rw [← hBase1', ← hDq1']; exact ⟨s2, rfl, hS2Len, hS2Bnd, hS2Const, hS2C16, hS2C8, hS2Ch⟩
  rw [hBase1', hDq1']
  rcases hMc1_2 with ⟨bs2, rfl, _, _, hBs2Const, _, _, _⟩
  have hBs2Eq : bs2 = bs := hBs2Const bs rfl
  subst bs2
  have hPres2 := symBuf_preserves_outside_pred (by decide) isCbd2LocalWritten16_sound hPres1.1 hLen1' hChunk1' hS2M hW1'
  have hCst2 : cbd2CstInStack s2 := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨idx, hlt, rfl⟩
    change ((cbd2SpillCache.map fun p => lookupNat sb0_1'.cache16 p.1) =
            (cbd2SpillCache.map fun p => some p.2)) at hCst1'
    have hGet := congrArg (fun l => l[idx]?) hCst1'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hGet
    exact (hS2M.get_cache16 hGet).2.2
  have hPoly : (s2.drop 11984).take 512 = poly16ToBytes (neonCbd2Poly16 bs) := by
    have hSz : (neonCbd2Poly16 bs).size = 256 := (neonCbd2Poly16_spec hBsLen).1.1
    apply poly16ToBytes_of_slices16 hPres2.1 (by omega) hSz
    intro k
    rw [← hwCbd2Full_eq_polyVec128 bs k]
    by_cases hk : k.val < 16
    · rw [dite_eq_left hk]
      have hMiss := congrArg (fun l => l[k.val]?) hLoNone
      simp only [List.getElem?_map, List.getElem?_range hk, List.getElem?_replicate, hk, ↓reduceIte,
        Option.map_some, Option.some.injEq] at hMiss
      have hK16 : 16 * (749 + k.val) = 11984 + 16 * k.val := by omega
      have hCh := hS2M.get_chunk16 hChunk1' (by rw [hK16]; exact hMiss) (by rw [hLen1']; omega)
      rw [hK16, leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)] at hCh
      exact hCh.trans (hOutLo ⟨k.val, hk⟩)
    · rw [dite_eq_right hk]
      let m : Fin 16 := ⟨k.val - 16, by omega⟩
      have hGet := congrArg (fun l => l[m.val]?) hOut1'
      simp only [List.getElem?_map, List.getElem?_range m.isLt,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact m.isLt), List.getElem_finRange,
        Fin.cast_mk, Option.map_some, Option.some.injEq] at hGet
      have hSl := (hS2M.get_cache16 hGet).2.2
      have hOffEq : 11984 + 16 * k.val = 12240 + 16 * m.val := by simp [m]; omega
      rw [hOffEq, hSl, leBytes128_eq_encodeLE]
      have hEq := hwCbd2PartBVars_eq_hwCbd2OutVec (bs.drop 64) m
      rw [word128OfBytesLE_drop64 hBsLen (off := 0) (by decide),
          word128OfBytesLE_drop64 hBsLen (off := 16) (by decide),
          word128OfBytesLE_drop64 hBsLen (off := 32) (by decide),
          word128OfBytesLE_drop64 hBsLen (off := 48) (by decide)] at hEq
      exact congrArg leBytes128 hEq
  exact hCont s2 hPres2.1 hCst2 (fun idx hIdx hNW => (hPres2.2 idx hIdx hNW).trans (hPres1.2 idx hIdx hNW)) hPoly

private def isTmpZeroWritten16 (off : Nat) : Bool :=
  Nat.beq (off % 16) 0 && Nat.ble 11984 off && Nat.blt off 12496

private theorem isTmpZeroWritten16_sound {off : Nat} (h : isTmpZeroWritten16 off = true) :
    off % 16 = 0 ∧ ∀ j < 16, 11984 ≤ off + j ∧ off + j < 12496 := by
  simp only [isTmpZeroWritten16, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1.1, fun j hj => by omega⟩

private def isPolySlotWritten16 (dstOff off : Nat) : Bool :=
  Nat.beq (off % 16) 0 && Nat.ble dstOff off && Nat.blt off (dstOff + 512)

private theorem isPolySlotWritten16_sound {dstOff off : Nat} (hDst16 : dstOff % 16 = 0)
    (h : isPolySlotWritten16 dstOff off = true) :
    off % 16 = 0 ∧ ∀ j < 16, dstOff ≤ off + j ∧ off + j < dstOff + 512 := by
  simp only [isPolySlotWritten16, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1.1, fun j hj => by omega⟩

private theorem fin3_ind {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | _ + 3, h => exact absurd h (by omega)

private theorem b257_step (i : Fin 3) (base0 base1 zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8))) :
    let sb0 : SymBuf := { base := base0, len := 22368, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := base1, len := 128, dq := .full, constBytes := bsOpt }
    let sargs : List SymVal :=
      [.val (.int .w64 (BitVec.ofNat 64 i.val)), .val (.int .w64 base1), .ptr 0 20832,
       .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)), .ptr 0 11984]
    ∃ sb0',
      runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 1 257 sargs [sb0, sb1] =
        some (258,
          [.val (.int .w64 (BitVec.ofNat 64 i.val)), .val (.int .w64 base1), .ptr 0 20832,
           .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
           .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))), .ptr 0 11984,
           .val (.int .w64 0#64), .val (.int .w64 (0#64 ||| base1))],
          [sb0', sb1]) ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isTmpZeroWritten16 p.1) = true := by
  revert i; apply fin3_ind <;> (
    intro sb0 sb1 sargs
    simp only [runBrChain_eq_FE]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl)

private theorem b264_step (i : Fin 3) (base0 base1 zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8))) :
    let sb0 : SymBuf := { base := base0, len := 22368, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := base1, len := 128, dq := .full, constBytes := bsOpt }
    let sargs : List SymVal :=
      [.val (.int .w64 (BitVec.ofNat 64 i.val)), .val (.int .w64 base1), .ptr 0 20832,
       .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)),
       .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))), .ptr 0 11984]
    ∃ senv' sb0',
      stepMlKemOpsFast emptySymMap allocaMap0 b264Ops sargs.reverse [sb0, sb1] =
        some (senv', [sb0', sb1]) ∧
      symEnvGet senv' 0 = .val (.bool (decide (i.val < 2))) ∧
      [115, 123, 145, 144, 143, 141].map (symEnvGet senv') =
        [.val (.int .w64 (BitVec.ofNat 64 (i.val + 1))), .val (.int .w64 (base1 + 128#64)),
         .ptr 0 20832, .val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64)), .ptr 0 11984] ∧
      [144, 143].map (symEnvGet senv') =
        [.val (.int .w64 zetasPtr), .val (.int .w64 (base0 + 25856#64))] ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isPolySlotWritten16 (20832 + 512 * i.val) p.1) = true ∧
      ((List.range 32).map fun k => lookupNat sb0'.cache16 (20832 + 512 * i.val + 16 * k)) =
        ((List.range 32).map fun k => some (f0 (749 + k))) := by
  revert i; apply fin3_ind <;> (
    intro sb0 sb1 sargs
    apply exists_senv_of_fe
    simp only [d768EnvGet_toList]
    refine ⟨_, _, stepMlKemOpsFast_ofArgs_of_FE rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl)

private theorem e1_iter_bufReaches (i : Fin 3)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base0 base1 zetasPtr : BitVec 64} {s0 bs : List (BitVec 8)}
    (hAb0 : ab 0 = base0) (hLen0 : s0.length = 22368) (hBsLen : bs.length = 128)
    (hCst0 : cbd2CstInStack s0)
    (hCont : ∀ s3 : List (BitVec 8),
      s3.length = 22368 → cbd2CstInStack s3 →
      (∀ idx < 22368, ¬ cbd2LocalWritten idx →
        ¬ (20832 + 512 * i.val ≤ idx ∧ idx < 20832 + 512 * i.val + 512) → s3[idx]? = s0[idx]?) →
      (s3.drop (20832 + 512 * i.val)).take 512 = poly16ToBytes (neonCbd2Poly16 bs) →
      if i.val < 2 then
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 257
          [.int .w64 (BitVec.ofNat 64 (i.val + 1)), .int .w64 (base1 + 128#64),
           .int .w64 (base0 + 20832#64), .int .w64 zetasPtr,
           .int .w64 (base0 + 25856#64), .int .w64 (base0 + 11984#64)] rs
          [.init base0 .full s3, .init base1 .full bs] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 265
          [.int .w64 zetasPtr, .int .w64 (base0 + 25856#64)] rs
          [.init base0 .full s3, .init base1 .full bs] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 257
      [.int .w64 (BitVec.ofNat 64 i.val), .int .w64 base1, .int .w64 (base0 + 20832#64),
       .int .w64 zetasPtr, .int .w64 (base0 + 25856#64), .int .w64 (base0 + 11984#64)] rs
      [.init base0 .full s0, .init base1 .full bs] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun j => match j with | 0 => base0 | 1 => base1 | _ => 0#64
  have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hBlk264 : mlkemV5Decaps768_l1.blocks[264]? = some (d768Blk 264) := d768Blk_lookup (by decide)
  -- Step 1: b257 -> b258
  let sb0_init : SymBuf :=
    { base := base0, len := 22368, dq := .full,
      chunk16 := some (fun k => AsmCore.word128OfBytesLE s0 (16 * k)) }
  let sb1_init : SymBuf := { base := base1, len := 128, dq := .full, constBytes := some bs }
  have hM0 : SymBufsMatch [sb0_init, sb1_init] [.init base0 .full s0, .init base1 .full bs] :=
    symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hLen0)
      (symBufsMatch_cons (symBuf_matches_const (by decide) hBsLen) symBufsMatch_nil)
  have hB0 : ∀ j sb, ([sb0_init, sb1_init] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h
    rcases j with _ | _ | j
    · cases h; rfl
    · cases h; rfl
    · cases h
  rcases b257_step i base0 base1 zetasPtr (fun k => AsmCore.word128OfBytesLE s0 (16 * k)) (some bs) with
    ⟨sb0_1, hCh257, hB1', hL1', hD1', hCh1', hW1'⟩
  refine bufReaches_runBrChain 1 hB0 hSym hAlloca hCh257 hM0 fun m1 hM1 => ?_
  simp only [List.map_cons, List.map_nil, SymVal.eval, bases, BitVec.zero_or]
  rcases symBufsMatch_cons_elim hM1 with ⟨c0_1, mR1, rfl, hMc0_1, hMR1⟩
  rcases symBufsMatch_cons_elim hMR1 with ⟨c1_1, mN1, rfl, hMc1_1, hMN1⟩
  cases symBufsMatch_nil_elim hMN1
  rcases hMc0_1 with ⟨s1, rfl, hS1Len, hS1Bnd, hS1Const, hS1C16, hS1C8, hS1Ch⟩
  have hS1M : sb0_1.Matches (.init base0 .full s1) := by
    rw [← hB1', ← hD1']; exact ⟨s1, rfl, hS1Len, hS1Bnd, hS1Const, hS1C16, hS1C8, hS1Ch⟩
  rw [hB1', hD1']
  rcases hMc1_1 with ⟨bs1, rfl, _, _, hBs1Const, _, _, _⟩
  have hBs1Eq : bs1 = bs := hBs1Const bs rfl
  subst bs1
  have hPres1 := symBuf_preserves_outside_pred (P := fun x => 11984 ≤ x ∧ x < 12496)
    (by decide) isTmpZeroWritten16_sound hLen0 hL1' hCh1' hS1M hW1'
  have hCst1 : cbd2CstInStack s1 := by
    intro p hp
    have hRange : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
      simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hSame : (s1.drop p.1).take 16 = (s0.drop p.1).take 16 := by
      apply List.ext_getElem
      · simp [hPres1.1, hLen0]
      · intro j hj1 hj2
        have hj : j < 16 := by simp at hj2; exact hj2.1
        have hEq := hPres1.2 (p.1 + j) (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hEq
        simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hEq
    rw [hSame]; exact hCst0 p hp
  -- Step 2: b258..b263 -> b264 via e1_cbd2_bufReaches
  refine e1_cbd2_bufReaches hAb0 hPres1.1 hBsLen hCst1 fun s2 hS2Len hCst2 hP2 hPoly2 => ?_
  -- Step 3: b264 copy [11984..12496) -> [20832 + 512*i .. +512)
  let sb0_2 : SymBuf :=
    { base := base0, len := 22368, dq := .full,
      chunk16 := some (fun k => AsmCore.word128OfBytesLE s2 (16 * k)) }
  have hM2 : SymBufsMatch [sb0_2, sb1_init] [.init base0 .full s2, .init base1 .full bs] :=
    symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hS2Len)
      (symBufsMatch_cons (symBuf_matches_const (by decide) hBsLen) symBufsMatch_nil)
  have hB2 : ∀ j sb, ([sb0_2, sb1_init] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h
    rcases j with _ | _ | j
    · cases h; rfl
    · cases h; rfl
    · cases h
  rcases b264_step i base0 base1 zetasPtr (fun k => AsmCore.word128OfBytesLE s2 (16 * k)) (some bs) with
    ⟨senv64, sb0_3, hSt64, hCond64, hArgsT64, hArgsF64, hB3', hL3', hD3', hCh3', hW3', hCopy64⟩
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk264 rfl hB2 hSym hAlloca hSt64
    (by rw [hCond64]; rfl) hM2 fun m3 hM3 => ?_
  rcases symBufsMatch_cons_elim hM3 with ⟨c0_3, mR3, rfl, hMc0_3, hMR3⟩
  rcases symBufsMatch_cons_elim hMR3 with ⟨c1_3, mN3, rfl, hMc1_3, hMN3⟩
  cases symBufsMatch_nil_elim hMN3
  rcases hMc0_3 with ⟨s3, rfl, hS3Len, hS3Bnd, hS3Const, hS3C16, hS3C8, hS3Ch⟩
  have hS3M : sb0_3.Matches (.init base0 .full s3) := by
    rw [← hB3', ← hD3']; exact ⟨s3, rfl, hS3Len, hS3Bnd, hS3Const, hS3C16, hS3C8, hS3Ch⟩
  rw [hB3', hD3']
  rcases hMc1_3 with ⟨bs3, rfl, _, _, hBs3Const, _, _, _⟩
  have hBs3Eq : bs3 = bs := hBs3Const bs rfl
  subst bs3
  have hPres3 := symBuf_preserves_outside_pred (P := fun x => 20832 + 512 * i.val ≤ x ∧ x < 20832 + 512 * i.val + 512)
    (by decide) (isPolySlotWritten16_sound (by omega)) hS2Len hL3' hCh3' hS3M hW3'
  have hCst3 : cbd2CstInStack s3 := by
    intro p hp
    have hRange : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
      simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hSame : (s3.drop p.1).take 16 = (s2.drop p.1).take 16 := by
      apply List.ext_getElem
      · simp [hPres3.1, hS2Len]
      · intro j hj1 hj2
        have hj : j < 16 := by simp at hj2; exact hj2.1
        have hEq := hPres3.2 (p.1 + j) (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hEq
        simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hEq
    rw [hSame]; exact hCst2 p hp
  have hSlot : (s3.drop (20832 + 512 * i.val)).take 512 = poly16ToBytes (neonCbd2Poly16 bs) := by
    rw [← hPoly2]
    apply List.ext_getElem
    · simp [hPres3.1, hS2Len]; omega
    · intro idx hi1 hi2
      have hIdx : idx < 512 := by simp [hS2Len] at hi2; exact hi2
      let k := idx / 16
      let r := idx % 16
      have hk : k < 32 := by omega
      have hr : r < 16 := Nat.mod_lt _ (by omega)
      have hGet := congrArg (fun l => l[k]?) hCopy64
      simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.some.injEq] at hGet
      have hSl := (hS3M.get_cache16 hGet).2.2
      rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)] at hSl
      have hK16 : 16 * (749 + k) = 11984 + 16 * k := by omega
      rw [hK16] at hSl
      have hEq := congrArg (fun l : List (BitVec 8) => l[r]?) hSl
      simp only [List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop] at hEq
      have hA1 : 20832 + 512 * i.val + 16 * k + r = 20832 + 512 * i.val + idx := by omega
      have hA2 : 11984 + 16 * k + r = 11984 + idx := by omega
      rw [hA1, hA2] at hEq
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hEq
      simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hEq
  have hPresAll : ∀ idx < 22368, ¬ cbd2LocalWritten idx →
      ¬ (20832 + 512 * i.val ≤ idx ∧ idx < 20832 + 512 * i.val + 512) → s3[idx]? = s0[idx]? := by
    intro idx hIdx hNotCbd hNotSlot
    have hNotTmp : ¬ (11984 ≤ idx ∧ idx < 12496) := by unfold cbd2LocalWritten at hNotCbd; omega
    exact (hPres3.2 idx hIdx hNotSlot).trans ((hP2 idx hIdx hNotCbd).trans (hPres1.2 idx hIdx hNotTmp))
  have hFin := hCont s3 hPres3.1 hCst3 hPresAll hSlot
  by_cases hi : i.val < 2
  · simp only [decide_eq_true hi, ↓reduceIte, hArgsT64, List.map_cons, List.map_nil, SymVal.eval, bases]
    simpa [hi] using hFin
  · simp only [decide_eq_false hi, Bool.false_eq_true, ↓reduceIte, hArgsF64, List.map_cons, List.map_nil,
      SymVal.eval, bases]
    simpa [hi] using hFin

private def b254Written (idx : Nat) : Prop :=
  (1616 ≤ idx ∧ idx < 2384) ∨
  (11984 ≤ idx ∧ idx < 12496) ∨
  idx = 19280 ∨
  (20832 ≤ idx ∧ idx < 22496) ∨
  (22528 ≤ idx ∧ idx < 22912) ∨
  (24576 ≤ idx ∧ idx < 24704) ∨
  (25104 ≤ idx ∧ idx < 25232) ∨
  (25424 ≤ idx ∧ idx < 25552)

private theorem b265Written_sub_b254 {idx : Nat} (h : b265Written idx) : b254Written idx := by
  unfold b265Written at h; unfold b254Written; omega

private theorem b254Written_sub_reenc {idx : Nat} (h : b254Written idx) : reencNoiseWritten idx := by
  unfold b254Written at h; unfold reencNoiseWritten
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact Or.inl h0
  · exact Or.inr (Or.inl ⟨by omega, h1.2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h3.2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))

private def isB255PostWritten16 (off : Nat) : Bool :=
  Nat.beq (off % 16) 0 && Nat.ble 22528 off && Nat.blt off 22912

private theorem isB255PostWritten16_sound {off : Nat} (h : isB255PostWritten16 off = true) :
    off % 16 = 0 ∧ ∀ j < 16, 22528 ≤ off + j ∧ off + j < 22912 := by
  simp only [isB255PostWritten16, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1.1, fun j hj => by omega⟩

private def b254OpsPre : List Op := (d768Blk 254).ops.take 12
private def b254OpsPost : List Op := (d768Blk 254).ops.drop 13
private def b255OpsPre1 : List Op := (d768Blk 255).ops.take 6
private def b255OpsPre2 : List Op := ((d768Blk 255).ops.drop 7).take 19
private def b255OpsPost : List Op := (d768Blk 255).ops.drop 27
private def b256Ops : List Op := (d768Blk 256).ops

private theorem b254_ops_split :
    (d768Blk 254).ops =
      b254OpsPre ++ [Op.call 1 1 [3, 7, 5]] ++ b254OpsPost := rfl

private theorem b255_ops_split :
    (d768Blk 255).ops =
      b255OpsPre1 ++ [Op.call 19 3 [14, 13, 12, 11, 3]] ++
      b255OpsPre2 ++ [Op.call 19 3 [10, 12, 6, 8, 4]] ++ b255OpsPost := rfl

private theorem b254_pre_step (zetasPtr x29Val : BitVec 64) :
    ∃ senvPre,
      stepStackOps 25792 [] b254OpsPre
        [.val (.int .w64 x29Val), .val (.int .w64 zetasPtr)] [] = some (senvPre, []) ∧
      [3, 7, 5].map (symEnvGet senvPre) =
        [.ptr 0 20832, .val (.int .w64 0#64), .val (.int .w64 1536#64)] := by
  exact ⟨_, rfl, rfl⟩

private theorem b254_post_step (zetasPtr x29Val : BitVec 64) (retM : Val) (cLo cHi : BitVec 128)
    {senvPre : List SymVal}
    (hPre : stepStackOps 25792 [] b254OpsPre
      [.val (.int .w64 x29Val), .val (.int .w64 zetasPtr)] [] = some (senvPre, [])) :
    let loads := [(19248, (MemW.w128, Val.v128 cLo)), (19264, (MemW.w128, Val.v128 cHi))]
    ∃ senvPost writesPost,
      stepStackOps 25792 loads b254OpsPost (.val retM :: senvPre) [] = some (senvPost, writesPost) ∧
      [59, 57, 45, 52, 30, 84, 97, 28, 96, 25, 63, 39].map (symEnvGet senvPost) =
        [.ptr 0 11984, .ptr 0 25104, .val (.int .w64 128#64), .ptr 0 25424,
         .ptr 0 22401, .ptr 0 20832, .val (.int .w64 zetasPtr), .ptr 0 22434,
         .val (.int .w64 x29Val), .ptr 0 11984, .val (.int .w64 33#64), .val (.int .w64 128#64)] ∧
      (writesPost.all fun wr =>
        Nat.ble (wr.1 + wr.2.1.bytes) 25792 &&
        ((Nat.ble 11984 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 11992) ||
         (Nat.ble 22368 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 22467) ||
         (Nat.ble 24576 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 24704) ||
         (Nat.ble 25104 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 25232) ||
         (Nat.ble 25424 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 25552))) = true ∧
      lookupLastWrite writesPost 22368 .w128 = some (.val (.v128 cLo)) ∧
      lookupLastWrite writesPost 22384 .w128 = some (.val (.v128 cHi)) ∧
      lookupLastWrite writesPost 22400 .w8 = some (.val (.int .w8 3#8)) ∧
      lookupLastWrite writesPost 22401 .w128 = some (.val (.v128 cLo)) ∧
      lookupLastWrite writesPost 22417 .w128 = some (.val (.v128 cHi)) ∧
      lookupLastWrite writesPost 22433 .w8 = some (.val (.int .w8 4#8)) ∧
      lookupLastWrite writesPost 22434 .w128 = some (.val (.v128 cLo)) ∧
      lookupLastWrite writesPost 22450 .w128 = some (.val (.v128 cHi)) ∧
      lookupLastWrite writesPost 22466 .w8 = some (.val (.int .w8 5#8)) ∧
      lookupLastWrite writesPost 11984 .w64 = some (.ptr 0 22368) := by
  injection hPre with hPair; injection hPair with hSenv _; subst hSenv
  intro loads
  refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem b255_pre_steps (zetasPtr x29Val : BitVec 64) (retK1 : Val) :
    let sargs255 : List SymVal :=
      [.ptr 0 11984, .ptr 0 25104, .val (.int .w64 128#64), .ptr 0 25424,
       .ptr 0 22401, .ptr 0 20832, .val (.int .w64 zetasPtr), .ptr 0 22434,
       .val (.int .w64 x29Val), .ptr 0 11984, .val (.int .w64 33#64), .val (.int .w64 128#64)]
    ∃ senv1 w1 senv2 w2,
      stepStackOps 25792 [] b255OpsPre1 sargs255.reverse [] = some (senv1, w1) ∧
      [14, 13, 12, 11, 3].map (symEnvGet senv1) =
        [.ptr 0 11984, .ptr 0 25104, .val (.int .w64 128#64), .ptr 0 25424, .val (.int .w64 128#64)] ∧
      (w1.all fun wr => Nat.ble 11992 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 12016) = true ∧
      lookupLastWrite w1 11992 .w64 = some (.val (.int .w64 33#64)) ∧
      lookupLastWrite w1 12000 .w64 = some (.ptr 0 22401) ∧
      lookupLastWrite w1 12008 .w64 = some (.val (.int .w64 33#64)) ∧
      stepStackOps 25792 [] b255OpsPre2 (.val retK1 :: senv1) [] = some (senv2, w2) ∧
      [10, 12, 6, 8, 4].map (symEnvGet senv2) =
        [.ptr 0 22528, .ptr 0 24576, .val (.int .w64 128#64), .ptr 0 11984, .val (.int .w64 128#64)] ∧
      (w2.all fun wr => Nat.ble 22528 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 22560) = true ∧
      lookupLastWrite w2 22528 .w64 = some (.ptr 0 22434) ∧
      lookupLastWrite w2 22536 .w64 = some (.val (.int .w64 33#64)) ∧
      lookupLastWrite w2 22544 .w64 = some (.ptr 0 22434) ∧
      lookupLastWrite w2 22552 .w64 = some (.val (.int .w64 33#64)) := by
  intro sargs255
  refine ⟨_, _, _, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl
  · simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem b255_post_and_b256_step (base0 zetasPtr x29Val : BitVec 64)
    (retK1 retK2 : Val) (f : Nat → BitVec 128)
    {senv1 senv2 : List SymVal} {w1 w2 : List (Nat × MemW × SymVal)}
    (h1 : stepStackOps 25792 [] b255OpsPre1
      ([SymVal.ptr 0 11984, .ptr 0 25104, .val (.int .w64 128#64), .ptr 0 25424,
        .ptr 0 22401, .ptr 0 20832, .val (.int .w64 zetasPtr), .ptr 0 22434,
        .val (.int .w64 x29Val), .ptr 0 11984, .val (.int .w64 33#64), .val (.int .w64 128#64)]).reverse
      [] = some (senv1, w1))
    (h2 : stepStackOps 25792 [] b255OpsPre2 (.val retK1 :: senv1) [] = some (senv2, w2)) :
    let sb0 : SymBuf := { base := base0, len := 25792, dq := .full, chunk16 := some f }
    ∃ senv255 sb0_255 senv256 sb0_256,
      stepMlKemOpsFast emptySymMap allocaMap0 b255OpsPost (.val retK2 :: senv2) [sb0] =
        some (senv255, [sb0_255]) ∧
      stepMlKemOpsFast emptySymMap allocaMap0 b256Ops
        ([63, 58, 101, 100, 98, 1, 66, 97, 4].map (symEnvGet senv255)).reverse [sb0_255] =
        some (senv256, [sb0_256]) ∧
      [11, 10, 9, 8, 7, 4].map (symEnvGet senv256) =
        [.val (.int .w64 0#64), .ptr 0 22528, .ptr 0 20832,
         .val (.int .w64 zetasPtr), .val (.int .w64 x29Val), .ptr 0 11984] ∧
      sb0_256.base = base0 ∧ sb0_256.len = 25792 ∧ sb0_256.dq = .full ∧ sb0_256.chunk16 = some f ∧
      (sb0_256.cache16.all fun p => isB255PostWritten16 p.1) = true ∧
      ((List.range 8).map fun m => lookupNat sb0_256.cache16 (22528 + 16 * m)) =
        ((List.range 8).map fun m => some (f (1569 + m))) ∧
      ((List.range 8).map fun m => lookupNat sb0_256.cache16 (22656 + 16 * m)) =
        ((List.range 8).map fun m => some (f (1589 + m))) ∧
      ((List.range 8).map fun m => lookupNat sb0_256.cache16 (22784 + 16 * m)) =
        ((List.range 8).map fun m => some (f (1536 + m))) := by
  injection h1 with hp1; injection hp1 with hs1 _; subst hs1
  injection h2 with hp2; injection hp2 with hs2 _; subst hs2
  intro sb0
  apply exists_senv2_of_fe
  simp only [d768EnvGet_toList]
  refine ⟨_, _, _, _, stepMlKemOpsFast_ofList_of_FE rfl, stepMlKemOpsFast_ofArgs_of_FE rfl,
    rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem e1_iter_wp (i : Fin 3)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack bs : List (BitVec 8)} {zetasPtr x29Val : BitVec 64} {regs : RegEnv} {F : SepProp}
    (hX29 : x29Val = ab 0 + 25856#64)
    (hStackLen : stack.length = 25792) (hBsLen : bs.length = 128)
    (hBsSlice : (stack.drop (22528 + 128 * i.val)).take 128 = bs)
    (hCst : cbd2CstInStack stack)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25792 → cbd2CstInStack stack' →
      (∀ idx < 25792, ¬ cbd2LocalWritten idx →
        ¬ (20832 + 512 * i.val ≤ idx ∧ idx < 20832 + 512 * i.val + 512) → stack'[idx]? = stack[idx]?) →
      (stack'.drop (20832 + 512 * i.val)).take 512 = poly16ToBytes (neonCbd2Poly16 bs) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        if i.val < 2 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 257
            [.int .w64 (BitVec.ofNat 64 (i.val + 1)),
             .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 128 * (i.val + 1))),
             .int .w64 (ab 0 + 20832#64), .int .w64 zetasPtr,
             .int .w64 x29Val, .int .w64 (ab 0 + 11984#64)] regs
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 265 [.int .w64 zetasPtr, .int .w64 x29Val] regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 257
        [.int .w64 (BitVec.ofNat 64 i.val),
         .int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 128 * i.val)),
         .int .w64 (ab 0 + 20832#64), .int .w64 zetasPtr,
         .int .w64 x29Val, .int .w64 (ab 0 + 11984#64)] regs := by
  let base0 := ab 0
  let inOff := 22528 + 128 * i.val
  let base1 := base0 + BitVec.ofNat 64 inOff
  have hInOffBnd : 22368 ≤ inOff ∧ inOff + 128 ≤ 25792 := by omega
  have hSpLo : ptsTo base0 .full stack =
      (ptsTo base0 .full (stack.take 22368) ∗ ptsTo (base0 + 22368#64) .full (stack.drop 22368)) := by
    exact AtomSep.ptsTo_split_prefix (addr := base0) (dq := .full) (bs := stack) (n := 22368) (by omega) (by omega)
  have hSpHi := ptsTo_split_slice (base := base0 + 22368#64) (s := stack.drop 22368)
    (off := inOff - 22368) (len := 128) (by simp [hStackLen]; omega) (by simp [hStackLen])
  have hAddr1 : base0 + 22368#64 + BitVec.ofNat 64 (inOff - 22368) = base1 :=
    bv64_add_ofNat_eq base0 (by omega)
  have hSliceBs : ((stack.drop 22368).drop (inOff - 22368)).take 128 = bs := by
    rw [List.drop_drop, show 22368 + (inOff - 22368) = inOff by omega]; exact hBsSlice
  rw [hAddr1, hSliceBs] at hSpHi
  let Frest :=
    ptsTo (base0 + 22368#64) .full ((stack.drop 22368).take (inOff - 22368)) ∗
    ptsTo (base0 + 22368#64 + BitVec.ofNat 64 (inOff - 22368 + 128)) .full
      ((stack.drop 22368).drop (inOff - 22368 + 128)) ∗ F
  have hEnter : (ptsTo base0 .full stack ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic [.init base0 .full (stack.take 22368), .init base1 .full bs] ∗ Frest) := by
    dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, Frest]
    rw [hSpLo, hSpHi]; sep_perm
  have hCstLo : cbd2CstInStack (stack.take 22368) := by
    intro p hp
    have hR : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
      simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hEq : ((stack.take 22368).drop p.1).take 16 = (stack.drop p.1).take 16 := by
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    rw [hEq]; exact hCst p hp
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ sLo' : List (BitVec 8),
      (if i.val < 2 then
        out = .jump 257 [.int .w64 (BitVec.ofNat 64 (i.val + 1)), .int .w64 (base1 + 128#64),
          .int .w64 (base0 + 20832#64), .int .w64 zetasPtr,
          .int .w64 (base0 + 25856#64), .int .w64 (base0 + 11984#64)] regs
       else
        out = .jump 265 [.int .w64 zetasPtr, .int .w64 (base0 + 25856#64)] regs) ∧
      m' = [.init base0 .full sLo', .init base1 .full bs] ∧
      sLo'.length = 22368 ∧ cbd2CstInStack sLo' ∧
      (∀ idx < 22368, ¬ cbd2LocalWritten idx →
        ¬ (20832 + 512 * i.val ≤ idx ∧ idx < 20832 + 512 * i.val + 512) →
        sLo'[idx]? = (stack.take 22368)[idx]?) ∧
      (sLo'.drop (20832 + 512 * i.val)).take 512 = poly16ToBytes (neonCbd2Poly16 bs)
  refine AtomSep.Entails.trans hEnter ?_
  rw [hX29]
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768_local
    (bufReaches_keptAllocaPlan (sz := 25792) (e1_iter_bufReaches i (Stop := Stop) rfl
      (by simp [hStackLen]) hBsLen hCstLo fun sLo' hLLo hCLo hPLo hSlot => by
        by_cases hi : i.val < 2
        · simp only [hi, ↓reduceIte]
          exact BufReaches.done _ _ _ _ ⟨sLo', by rw [ite_eq_left hi], rfl, hLLo, hCLo, hPLo, hSlot⟩
        · simp only [hi, ↓reduceIte]
          exact BufReaches.done _ _ _ _ ⟨sLo', by rw [ite_eq_right hi], rfl, hLLo, hCLo, hPLo, hSlot⟩))
    ?_ (fun _ _ _ hS => by rcases hS with ⟨_, hOut, _⟩; split at hOut <;> cases hOut)
  intro nb nvs nrs m' hStop
  rcases hStop with ⟨sLo', hOut, rfl, hLLo, hCLo, hPLo, hSlot⟩
  let stack' := sLo' ++ stack.drop 22368
  have hLen' : stack'.length = 25792 := by simp [stack', hLLo, hStackLen]
  have hRej : (interpBufMem arm64V4Arch.logic [.init base0 .full sLo', .init base1 .full bs] ∗ Frest) ⊢
      (ptsTo base0 .full stack' ∗ F) := by
    dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, Frest]
    have hJ : ptsTo base0 .full stack' =
        (ptsTo base0 .full sLo' ∗ ptsTo (base0 + 22368#64) .full (stack.drop 22368)) := by
      simpa [stack', hLLo] using ptsTo_append_eq (base := base0) (dq := .full) (a := sLo') (b := stack.drop 22368)
        (by simp [hLLo, hStackLen])
    rw [hJ, hSpHi]; sep_perm
  refine AtomSep.Entails.trans hRej ?_
  have hCst' : cbd2CstInStack stack' := by
    intro p hp
    have hR : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
      simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hEq : (stack'.drop p.1).take 16 = (sLo'.drop p.1).take 16 := by
      dsimp only [stack']
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hLLo]; omega)]
    rw [hEq]; exact hCLo p hp
  have hPres' : ∀ idx < 25792, ¬ cbd2LocalWritten idx →
      ¬ (20832 + 512 * i.val ≤ idx ∧ idx < 20832 + 512 * i.val + 512) → stack'[idx]? = stack[idx]? := by
    intro idx hIdx hNotCbd hNotSlot
    by_cases hLt : idx < 22368
    · rw [show stack'[idx]? = sLo'[idx]? from List.getElem?_append_left (by omega),
          hPLo idx hLt hNotCbd hNotSlot, List.getElem?_take_of_lt hLt]
    · dsimp only [stack']
      rw [List.getElem?_append_right (by omega), List.getElem?_drop, hLLo, show 22368 + (idx - 22368) = idx by omega]
  have hSlot' : (stack'.drop (20832 + 512 * i.val)).take 512 = poly16ToBytes (neonCbd2Poly16 bs) := by
    dsimp only [stack']
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hLLo]; omega)]
    exact hSlot
  have hNext := hCont stack' hLen' hCst' hPres' hSlot'
  by_cases hi : i.val < 2
  · simp only [hi, ↓reduceIte] at hOut hNext
    injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
    have hAdd : base1 + 128#64 = base0 + BitVec.ofNat 64 (22528 + 128 * (i.val + 1)) :=
      bv64_add_ofNat_eq base0 (by omega)
    simpa [hAdd, hX29] using hNext
  · simp only [hi, ↓reduceIte] at hOut hNext
    injection hOut with hNb hNvs hNrs; subst hNb; subst hNvs; subst hNrs
    simpa [hX29] using hNext

/-- `b254 -> b255`: `memset(e1)` + writes `coins‖3,4,5` and `desc1[0]`. -/
private theorem decaps768V5_b254_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack coins : List (BitVec 8)} {zetasPtr x29Val : BitVec 64}
    {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768ReencNoiseCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25792)
    (hCoinsLen : coins.length = 32)
    (hCoins19248 : (stack.drop 19248).take 32 = coins)
    (hCst : cbd2CstInStack stack)
    (hCont : ∀ s2 : List (BitVec 8),
      s2.length = 25792 →
      cbd2CstInStack s2 →
      (s2.drop 22368).take 33 = coins ++ [3#8] →
      (s2.drop 22401).take 33 = coins ++ [4#8] →
      (s2.drop 22434).take 33 = coins ++ [5#8] →
      (s2.drop 11984).take 8 = AsmCore.leBytes64 (ab 0 + 22368#64) →
      (∀ idx < 25792, ¬ b254Written idx → s2[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full s2 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 255
          (([SymVal.ptr 0 11984, .ptr 0 25104, .val (.int .w64 128#64), .ptr 0 25424,
            .ptr 0 22401, .ptr 0 20832, .val (.int .w64 zetasPtr), .ptr 0 22434,
            .val (.int .w64 x29Val), .ptr 0 11984, .val (.int .w64 33#64), .val (.int .w64 128#64)]).map
            (SymVal.eval (fun i => match i with | 0 => ab 0 | _ => 0#64))) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 254 [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  let base0 := ab 0
  let bases : Nat → BitVec 64 := fun i => match i with | 0 => base0 | _ => 0#64
  have hBlk254 : mlkemV5Decaps768_l1.blocks[254]? = some (d768Blk 254) := d768Blk_lookup (by decide)
  -- Step 1: Enter b254, run b254OpsPre, call memset(20832, 0, 1536)
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768_local)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 254 hBlk254, promoteBlock_keptAllocaPlan_ops,
      b254_ops_split, List.map_append, List.map_append, List.map_singleton, List.append_assoc]
  rcases b254_pre_step zetasPtr x29Val with ⟨senvPre, hPre, hMemsetArgs⟩
  have hStartEnv : ([Val.int .w64 zetasPtr, Val.int .w64 x29Val]).reverse =
      ([SymVal.val (.int .w64 x29Val), SymVal.val (.int .w64 zetasPtr)]).map (SymVal.eval bases) := rfl
  rw [hStartEnv]
  refine arm64WpFuncM_of_stepStackOps (bases := bases) (base0 := base0) (len := 25792)
    rfl rfl hStackLen (by decide) (fun _ _ _ h => by cases h) hPre ?_
  dsimp only [applyStackWrites, List.singleton_append, evalPromotedOps]
  have hMemArgsEval : envGetList (senvPre.map (SymVal.eval bases)) [3, 7, 5] =
      [.int .w64 (base0 + 20832#64), .int .w64 0#64, .int .w64 1536#64] := by
    rw [envGetList_map_symVal, hMemsetArgs]; rfl
  rw [hMemArgsEval]
  have hSpMem := ptsTo_split_slice (base := base0) (s := stack) (off := 20832) (len := 1536)
    (by omega) (by omega)
  let specM := reencNoiseMemsetFullV4Spec 1 ((stack.drop 20832).take 1536)
  refine arm64WpFuncM_call specM (hCalls.memset_ok ((stack.drop 20832).take 1536))
    (F := ptsTo base0 .full (stack.take 20832) ∗ ptsTo (base0 + 22368#64) .full (stack.drop 22368) ∗ F) ?_ ?_
  · rw [hSpMem]
    simp only [specM, reencNoiseMemsetFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine AtomSep.Entails.trans ?_
      (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)))
    · sep_perm
    · refine ⟨slice_length_eq (by omega), bv64_add_off_le hAb (by decide) (by decide)⟩
  · intro retsM
    simp only [specM, reencNoiseMemsetFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine elim_pure_1 fun hRetM => ?_
    subst hRetM
    let z1536 := List.replicate 1536 (0#8)
    have hZ1536L : z1536.length = 1536 := List.length_replicate
    let s1 := sliceReplace stack z1536 20832
    have hRejM := ptsTo_rejoin_slice (base := base0) (s := stack) (u := z1536) (off := 20832) (len := 1536)
      (by omega) (by omega) hZ1536L
    refine AtomSep.Entails.trans (Q := ptsTo base0 .full s1 ∗ F)
      (by
        have hZ : List.replicate (1536#64).toNat ((0#64).truncate 8) = z1536 := rfl
        rw [hZ, ← hRejM]; sep_perm) ?_
    have hS1Len : s1.length = 25792 := by rw [sliceReplace_length (by omega), hStackLen]
    have hS1Coins : (s1.drop 19248).take 32 = coins := by
      rw [sliceReplace_drop_take_disjoint (by omega) (by omega), hCoins19248]
    -- Step 2: b254OpsPost via stepStackOps (writes coins‖3,4,5 and desc1[0])
    let cLo := AsmCore.word128OfBytesLE coins 0
    let cHi := AsmCore.word128OfBytesLE coins 16
    have hDecLo : Val.decodeLE .w128 ((s1.drop 19248).take 16) = .v128 cLo := by
      have hSl : (s1.drop 19248).take 16 = (coins.drop 0).take 16 := by
        have h := congrArg (List.take 16) hS1Coins; simpa [List.take_take] using h
      rw [hSl, ← leBytes128_word128OfBytesLE (bs := coins) (off := 0) (by omega),
          ← leBytes128_eq_encodeLE, Val.decodeLE_encodeLE .w128 rfl]
    have hDecHi : Val.decodeLE .w128 ((s1.drop 19264).take 16) = .v128 cHi := by
      have hSl : (s1.drop 19264).take 16 = (coins.drop 16).take 16 := by
        have h := congrArg (fun l => (l.drop 16).take 16) hS1Coins
        simpa [List.drop_take, List.drop_drop, List.take_take] using h
      rw [hSl, ← leBytes128_word128OfBytesLE (bs := coins) (off := 16) (by omega),
          ← leBytes128_eq_encodeLE, Val.decodeLE_encodeLE .w128 rfl]
    rcases b254_post_step zetasPtr x29Val (.int .w64 (base0 + 20832#64)) cLo cHi hPre with
      ⟨senvPost, writesPost, hPost, hArgs255, hWrPost,
       h3Lo, h3Hi, h3B, h4Lo, h4Hi, h4B, h5Lo, h5Hi, h5B, hDesc1_0⟩
    have hBndPost : ∀ wr ∈ writesPost, wr.1 + wr.2.1.bytes ≤ s1.length := by
      intro wr hM; have h := List.all_eq_true.mp hWrPost wr hM
      simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega
    have hLoadsPost : ∀ off w v,
        lookupNat [(19248, (MemW.w128, Val.v128 cLo)), (19264, (MemW.w128, Val.v128 cHi))] off = some (w, v) →
        ([] : List (Nat × Nat)).all (fun r => disjointRange r.1 r.2 off w.bytes) = true →
        off + w.bytes ≤ 25792 → Val.decodeLE w ((s1.drop off).take w.bytes) = v := by
      intro off w v hLk _ _
      simp only [lookupNat] at hLk
      by_cases h1 : Nat.beq 19248 off = true
      · simp only [h1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLk
        rcases hLk with ⟨rfl, rfl⟩; rw [← Nat.beq_eq.mp h1]; exact hDecLo
      · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hLk
        by_cases h2 : Nat.beq 19264 off = true
        · simp only [h2, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLk
          rcases hLk with ⟨rfl, rfl⟩; rw [← Nat.beq_eq.mp h2]; exact hDecHi
        · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hLk; cases hLk
    have hAppNil : b254OpsPost.map PromotedOp.orig = b254OpsPost.map PromotedOp.orig ++ [] := by simp
    have hRetMCons : [Val.int .w64 (base0 + 20832#64)].reverse ++ senvPre.map (SymVal.eval bases) =
        (.val (.int .w64 (base0 + 20832#64)) :: senvPre).map (SymVal.eval bases) := rfl
    rw [hAppNil, hRetMCons]
    refine arm64WpFuncM_of_stepStackOps (bases := bases) (base0 := base0) (len := 25792)
      rfl rfl hS1Len (by decide) hLoadsPost hPost ?_
    let s2 := applyStackWrites bases writesPost s1
    have hS2Len : s2.length = 25792 := (applyStackWrites_length bases hBndPost).trans hS1Len
    have hS2Pres : ∀ idx < 25792, ¬ b254Written idx → s2[idx]? = stack[idx]? := by
      intro idx hIdx hNW
      have hDisj : ∀ wr ∈ writesPost, disjointRange wr.1 wr.2.1.bytes idx 1 = true := by
        intro wr hM; have h := List.all_eq_true.mp hWrPost wr hM
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
        rw [disjointRange_iff]; unfold b254Written at hNW; omega
      have hSl := applyStackWrites_disjoint bases hBndPost hDisj
      have hG := congrArg (fun l : List (BitVec 8) => l[0]?) hSl
      simp only [List.getElem?_take, show 0 < 1 by omega, ↓reduceIte, List.getElem?_drop, Nat.add_zero] at hG
      have hOutM : idx < 20832 ∨ 20832 + z1536.length ≤ idx := by unfold b254Written at hNW; omega
      rw [hG, sliceReplace_getElem?_outside (by omega) hOutM]
    have hS2Cst : cbd2CstInStack s2 := by
      intro p hp
      have hR : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
        simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hDisj : ∀ wr ∈ writesPost, disjointRange wr.1 wr.2.1.bytes p.1 16 = true := by
        intro wr hM; have h := List.all_eq_true.mp hWrPost wr hM
        simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
        rw [disjointRange_iff]; omega
      rw [applyStackWrites_disjoint bases hBndPost hDisj,
          sliceReplace_drop_take_disjoint (by omega) (by omega)]
      exact hCst p hp
    have hCoinsApp : leBytes128 cLo ++ leBytes128 cHi = coins := by
      rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega)]
      have h := slice_append_eq (s := coins) (off := 0) (a := 16) (b := 16)
      simp only [Nat.zero_add, List.drop_zero, show 16 + 16 = coins.length from by omega, List.take_length] at h
      simpa using h.symm
    have hS2Msg3 : (s2.drop 22368).take 33 = coins ++ [3#8] := by
      have h1 := slice_append_eq (s := s2) (off := 22368) (a := 16) (b := 17)
      have h2 := slice_append_eq (s := s2) (off := 22384) (a := 16) (b := 1)
      have hA : (s2.drop 22368).take 16 = leBytes128 cLo := by
        simpa [leBytes128_eq_encodeLE, SymVal.eval] using applyStackWrites_lookupLastWrite bases hBndPost h3Lo
      have hB : (s2.drop 22384).take 16 = leBytes128 cHi := by
        simpa [leBytes128_eq_encodeLE, SymVal.eval] using applyStackWrites_lookupLastWrite bases hBndPost h3Hi
      have hC : (s2.drop 22400).take 1 = [3#8] := applyStackWrites_lookupLastWrite bases hBndPost h3B
      rw [h1, h2, hA, hB, hC, ← List.append_assoc, hCoinsApp]
    have hS2Msg4 : (s2.drop 22401).take 33 = coins ++ [4#8] := by
      have h1 := slice_append_eq (s := s2) (off := 22401) (a := 16) (b := 17)
      have h2 := slice_append_eq (s := s2) (off := 22417) (a := 16) (b := 1)
      have hA : (s2.drop 22401).take 16 = leBytes128 cLo := by
        simpa [leBytes128_eq_encodeLE, SymVal.eval] using applyStackWrites_lookupLastWrite bases hBndPost h4Lo
      have hB : (s2.drop 22417).take 16 = leBytes128 cHi := by
        simpa [leBytes128_eq_encodeLE, SymVal.eval] using applyStackWrites_lookupLastWrite bases hBndPost h4Hi
      have hC : (s2.drop 22433).take 1 = [4#8] := applyStackWrites_lookupLastWrite bases hBndPost h4B
      rw [h1, h2, hA, hB, hC, ← List.append_assoc, hCoinsApp]
    have hS2Msg5 : (s2.drop 22434).take 33 = coins ++ [5#8] := by
      have h1 := slice_append_eq (s := s2) (off := 22434) (a := 16) (b := 17)
      have h2 := slice_append_eq (s := s2) (off := 22450) (a := 16) (b := 1)
      have hA : (s2.drop 22434).take 16 = leBytes128 cLo := by
        simpa [leBytes128_eq_encodeLE, SymVal.eval] using applyStackWrites_lookupLastWrite bases hBndPost h5Lo
      have hB : (s2.drop 22450).take 16 = leBytes128 cHi := by
        simpa [leBytes128_eq_encodeLE, SymVal.eval] using applyStackWrites_lookupLastWrite bases hBndPost h5Hi
      have hC : (s2.drop 22466).take 1 = [5#8] := applyStackWrites_lookupLastWrite bases hBndPost h5B
      rw [h1, h2, hA, hB, hC, ← List.append_assoc, hCoinsApp]
    have hS2D1_0 : (s2.drop 11984).take 8 = AsmCore.leBytes64 (base0 + 22368#64) := by
      simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBndPost hDesc1_0
    dsimp only [evalPromotedOps]
    have hTerm254 : (d768Blk 254).term =
        Term.br 255 [59, 57, 45, 52, 30, 84, 97, 28, 96, 25, 63, 39] := rfl
    rw [hTerm254]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
    rw [envGetList_map_symVal, hArgs255]
    exact hCont s2 hS2Len hS2Cst hS2Msg3 hS2Msg4 hS2Msg5 hS2D1_0 hS2Pres

/-- `b255..b256 -> b257`: `keccak2(coins‖3,4)` + `keccak1(coins‖5)` + copy `sha3..5` to `22528..22912`. -/
private theorem decaps768V5_b255_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {s2 coins : List (BitVec 8)} {zetasPtr x29Val : BitVec 64}
    {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768ReencNoiseCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hS2Len : s2.length = 25792)
    (hCoinsLen : coins.length = 32)
    (hS2Cst : cbd2CstInStack s2)
    (hS2Msg3 : (s2.drop 22368).take 33 = coins ++ [3#8])
    (hS2Msg4 : (s2.drop 22401).take 33 = coins ++ [4#8])
    (hS2Msg5 : (s2.drop 22434).take 33 = coins ++ [5#8])
    (hS2D1_0 : (s2.drop 11984).take 8 = AsmCore.leBytes64 (ab 0 + 22368#64))
    (hCont : ∀ s7 : List (BitVec 8),
      s7.length = 25792 →
      cbd2CstInStack s7 →
      (s7.drop 22528).take 128 = shake256List 128 (coins ++ [3#8]) →
      (s7.drop 22656).take 128 = shake256List 128 (coins ++ [4#8]) →
      (s7.drop 22784).take 128 = shake256List 128 (coins ++ [5#8]) →
      (∀ idx < 25792, ¬ b254Written idx → s7[idx]? = s2[idx]?) →
      (ptsTo (ab 0) .full s7 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 257
          [.int .w64 0#64, .int .w64 (ab 0 + 22528#64), .int .w64 (ab 0 + 20832#64),
           .int .w64 zetasPtr, .int .w64 x29Val, .int .w64 (ab 0 + 11984#64)] regs) :
    (ptsTo (ab 0) .full s2 ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 255
        (([SymVal.ptr 0 11984, .ptr 0 25104, .val (.int .w64 128#64), .ptr 0 25424,
          .ptr 0 22401, .ptr 0 20832, .val (.int .w64 zetasPtr), .ptr 0 22434,
          .val (.int .w64 x29Val), .ptr 0 11984, .val (.int .w64 33#64), .val (.int .w64 128#64)]).map
          (SymVal.eval (fun i => match i with | 0 => ab 0 | _ => 0#64))) regs := by
    let base0 := ab 0
    let bases : Nat → BitVec 64 := fun i => match i with | 0 => base0 | _ => 0#64
    have hBlk255 : mlkemV5Decaps768_l1.blocks[255]? = some (d768Blk 255) := d768Blk_lookup (by decide)
    have hBlk256 : mlkemV5Decaps768_l1.blocks[256]? = some (d768Blk 256) := d768Blk_lookup (by decide)
    have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => cases h; rfl | succ _ => cases h
    have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
    refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768_local)
    rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 255 hBlk255, promoteBlock_keptAllocaPlan_ops,
        b255_ops_split]
    simp only [List.map_append, List.map_singleton, List.append_assoc]
    rw [← List.map_reverse]
    rcases b255_pre_steps zetasPtr x29Val (.int .w64 0#64) with
      ⟨senv1, w1, _, _, hPre1, hK1Args, hW1, hD1_1, hD1_2, hD1_3, _, _, _, _, _, _, _⟩
    have hBnd1 : ∀ wr ∈ w1, wr.1 + wr.2.1.bytes ≤ s2.length := by
      intro wr hM; have h := List.all_eq_true.mp hW1 wr hM
      simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega
    refine arm64WpFuncM_of_stepStackOps (bases := bases) (base0 := base0) (len := 25792)
      rfl rfl hS2Len (by decide) (fun _ _ _ h => by cases h) hPre1 ?_
    let s3 := applyStackWrites bases w1 s2
    have hS3Len : s3.length = 25792 := (applyStackWrites_length bases hBnd1).trans hS2Len
    have hS3Desc1 : (s3.drop 11984).take 32 =
        keccakSlicePairBytes (base0 + 22368#64) 33 (base0 + 22401#64) 33 := by
      have hDisj0 : ∀ wr ∈ w1, disjointRange wr.1 wr.2.1.bytes 11984 8 = true := by
        intro wr hM; have h := List.all_eq_true.mp hW1 wr hM
        simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
      have hW0 : (s3.drop 11984).take 8 = AsmCore.leBytes64 (base0 + 22368#64) := by
        rw [applyStackWrites_disjoint bases hBnd1 hDisj0, hS2D1_0]
      have hW1' : (s3.drop 11992).take 8 = AsmCore.leBytes64 33#64 := by
        simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBnd1 hD1_1
      have hW2' : (s3.drop 12000).take 8 = AsmCore.leBytes64 (base0 + 22401#64) := by
        simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBnd1 hD1_2
      have hW3' : (s3.drop 12008).take 8 = AsmCore.leBytes64 33#64 := by
        simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBnd1 hD1_3
      rw [slice_append_eq (a := 8) (b := 24), slice_append_eq (a := 8) (b := 16),
          slice_append_eq (a := 8) (b := 8), hW0, hW1', hW2', hW3']; rfl
    have hDisjMsgs : ∀ off len, 22368 ≤ off → ∀ wr ∈ w1, disjointRange wr.1 wr.2.1.bytes off len = true := by
      intro off len hOff wr hM; have h := List.all_eq_true.mp hW1 wr hM
      simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
    have hS3Msg3 : (s3.drop 22368).take 33 = coins ++ [3#8] := by
      rw [applyStackWrites_disjoint bases hBnd1 (hDisjMsgs 22368 33 (by decide)), hS2Msg3]
    have hS3Msg4 : (s3.drop 22401).take 33 = coins ++ [4#8] := by
      rw [applyStackWrites_disjoint bases hBnd1 (hDisjMsgs 22401 33 (by decide)), hS2Msg4]
    have hS3Msg5 : (s3.drop 22434).take 33 = coins ++ [5#8] := by
      rw [applyStackWrites_disjoint bases hBnd1 (hDisjMsgs 22434 33 (by decide)), hS2Msg5]
    dsimp only [List.singleton_append, evalPromotedOps]
    have hK1Eval : envGetList (senv1.map (SymVal.eval bases)) [14, 13, 12, 11, 3] =
        [.int .w64 (base0 + 11984#64), .int .w64 (base0 + 25104#64), .int .w64 128#64,
         .int .w64 (base0 + 25424#64), .int .w64 128#64] := by
      rw [envGetList_map_symVal, hK1Args]; rfl
    rw [hK1Eval]
    let msg3 := coins ++ [3#8]; let msg4 := coins ++ [4#8]; let msg5 := coins ++ [5#8]
    have hM3L : msg3.length = 33 := by simp [msg3, hCoinsLen]
    have hM4L : msg4.length = 33 := by simp [msg4, hCoinsLen]
    have hM5L : msg5.length = 33 := by simp [msg5, hCoinsLen]
    let sha3 := shake256List 128 msg3
    let sha4 := shake256List 128 msg4
    let sha5 := shake256List 128 msg5
    have hSh3L : sha3.length = 128 := shake256List_length 128 msg3
    have hSh4L : sha4.length = 128 := shake256List_length 128 msg4
    have hSh5L : sha5.length = 128 := shake256List_length 128 msg5
    have hSp5 := ptsTo_split_5 (base := base0) (s := s3)
      (o1 := 11984) (l1 := 32) (o2 := 22368) (l2 := 33) (o3 := 22401) (l3 := 33)
      (o4 := 25104) (l4 := 128) (o5 := 25424) (l5 := 128)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
    let specK1 := reencNoiseKeccak136_1fFullV4Spec 3 128 .full .full .full
      (base0 + 22368#64) (base0 + 22401#64) msg3 msg4 ((s3.drop 25104).take 128) ((s3.drop 25424).take 128)
    refine arm64WpFuncM_call specK1 (hCalls.keccak1f_ok 128 (base0 + 22368#64) (base0 + 22401#64) msg3 msg4 _ _)
      (F := ptsTo base0 .full (s3.take 11984) ∗
            ptsTo (base0 + 12016#64) .full ((s3.drop 12016).take 10352) ∗
            ptsTo (base0 + 22401#64) .full ((s3.drop 22401).take 0) ∗
            ptsTo (base0 + 22434#64) .full ((s3.drop 22434).take 2670) ∗
            ptsTo (base0 + 25232#64) .full ((s3.drop 25232).take 192) ∗
            ptsTo (base0 + 25552#64) .full (s3.drop 25552) ∗ F) ?_ ?_
    · rw [hSp5, hS3Desc1, hS3Msg3, hS3Msg4]
      simp only [specK1, reencNoiseKeccak136_1fFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
      refine AtomSep.Entails.trans ?_
        (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)))
      · rw [hM3L, hM4L]; sep_perm
      · refine ⟨Or.inr trivial, trivial, trivial, by omega, by omega,
          bv64_add_off_le hAb (by omega) (by decide),
          bv64_add_off_le hAb (by omega) (by decide),
          slice_length_eq (by omega), slice_length_eq (by omega)⟩
    · intro retsK1
      simp only [specK1, reencNoiseKeccak136_1fFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
      refine elim_pure_5 fun hRetK1 => ?_
      rcases List.length_eq_one_iff.mp hRetK1 with ⟨retK1, rfl⟩
      let s4 := sliceReplace (sliceReplace s3 sha3 25104) sha4 25424
      have hRej5 := ptsTo_rejoin_5 (base := base0) (s := s3)
        (u1 := keccakSlicePairBytes (base0 + 22368#64) msg3.length (base0 + 22401#64) msg4.length)
        (u2 := msg3) (u3 := msg4) (u4 := sha3) (u5 := sha4)
        (o1 := 11984) (l1 := 32) (o2 := 22368) (l2 := 33) (o3 := 22401) (l3 := 33)
        (o4 := 25104) (l4 := 128) (o5 := 25424) (l5 := 128)
        (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
        (by simp) hM3L hM4L hSh3L hSh4L
      have hS4Eq :
          sliceReplace (sliceReplace (sliceReplace (sliceReplace (sliceReplace s3
            (keccakSlicePairBytes (base0 + 22368#64) msg3.length (base0 + 22401#64) msg4.length) 11984)
            msg3 22368) msg4 22401) sha3 25104) sha4 25424 = s4 := by
        have h1 : sliceReplace s3 (keccakSlicePairBytes (base0 + 22368#64) msg3.length (base0 + 22401#64) msg4.length) 11984 = s3 := by
          rw [hM3L, hM4L, ← hS3Desc1]; exact sliceReplace_eq_self (by omega)
        have h2 : sliceReplace s3 msg3 22368 = s3 := by
          rw [show msg3 = (s3.drop 22368).take 33 from hS3Msg3.symm]; exact sliceReplace_eq_self (by omega)
        have h3 : sliceReplace s3 msg4 22401 = s3 := by
          rw [show msg4 = (s3.drop 22401).take 33 from hS3Msg4.symm]; exact sliceReplace_eq_self (by omega)
        rw [h1, h2, h3]
      rw [hS4Eq] at hRej5
      have hS4Len : s4.length = 25792 := by
        have h1 : (sliceReplace s3 sha3 25104).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
        rw [sliceReplace_length (by omega), h1]
      refine AtomSep.Entails.trans (Q := ptsTo base0 .full s4 ∗ F) (by rw [← hRej5]; sep_perm) ?_
      -- Step 4: b255OpsPre2 via stepStackOps + call keccak1(coins‖5)
      rcases b255_pre_steps zetasPtr x29Val retK1 with
        ⟨senv1', w1', senv2, w2, hPre1', _, _, _, _, _, hPre2, hK2Args, hW2, hD2_0, hD2_1, hD2_2, hD2_3⟩
      have hEqS1 : senv1' = senv1 := by
        have h := hPre1'.symm.trans hPre1; injection h with hp; exact congrArg Prod.fst hp
      subst senv1'
      have hBnd2 : ∀ wr ∈ w2, wr.1 + wr.2.1.bytes ≤ s4.length := by
        intro wr hM; have h := List.all_eq_true.mp hW2 wr hM
        simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega
      have hRetK1Cons : [retK1].reverse ++ senv1.map (SymVal.eval bases) =
          (.val retK1 :: senv1).map (SymVal.eval bases) := rfl
      rw [hRetK1Cons]
      refine arm64WpFuncM_of_stepStackOps (bases := bases) (base0 := base0) (len := 25792)
        rfl rfl hS4Len (by decide) (fun _ _ _ h => by cases h) hPre2 ?_
      let s5 := applyStackWrites bases w2 s4
      have hS5Len : s5.length = 25792 := (applyStackWrites_length bases hBnd2).trans hS4Len
      have hS5Desc2 : (s5.drop 22528).take 32 =
          keccakSlicePairBytes (base0 + 22434#64) 33 (base0 + 22434#64) 33 := by
        have h0 : (s5.drop 22528).take 8 = AsmCore.leBytes64 (base0 + 22434#64) := by
          simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBnd2 hD2_0
        have h1 : (s5.drop 22536).take 8 = AsmCore.leBytes64 33#64 := by
          simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBnd2 hD2_1
        have h2 : (s5.drop 22544).take 8 = AsmCore.leBytes64 (base0 + 22434#64) := by
          simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBnd2 hD2_2
        have h3 : (s5.drop 22552).take 8 = AsmCore.leBytes64 33#64 := by
          simpa [Val.encodeLE, SymVal.eval, bases] using applyStackWrites_lookupLastWrite bases hBnd2 hD2_3
        rw [slice_append_eq (a := 8) (b := 24), slice_append_eq (a := 8) (b := 16),
            slice_append_eq (a := 8) (b := 8), h0, h1, h2, h3]; rfl
      have hS5Msg5 : (s5.drop 22434).take 33 = msg5 := by
        have hD : ∀ wr ∈ w2, disjointRange wr.1 wr.2.1.bytes 22434 33 = true := by
          intro wr hM; have h := List.all_eq_true.mp hW2 wr hM
          simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
        have h1L : (sliceReplace s3 sha3 25104).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
        rw [applyStackWrites_disjoint bases hBnd2 hD,
            sliceReplace_drop_take_disjoint (by omega) (by omega),
            sliceReplace_drop_take_disjoint (by omega) (by omega), hS3Msg5]
      dsimp only [List.singleton_append, evalPromotedOps]
      have hK2Eval : envGetList (senv2.map (SymVal.eval bases)) [10, 12, 6, 8, 4] =
          [.int .w64 (base0 + 22528#64), .int .w64 (base0 + 24576#64), .int .w64 128#64,
           .int .w64 (base0 + 11984#64), .int .w64 128#64] := by
        rw [envGetList_map_symVal, hK2Args]; rfl
      rw [hK2Eval]
      have hSp4 := ptsTo_split_4 (base := base0) (s := s5)
        (o1 := 11984) (l1 := 128) (o2 := 22434) (l2 := 33) (o3 := 22528) (l3 := 32) (o4 := 24576) (l4 := 128)
        (by decide) (by decide) (by decide) (by omega) (by omega)
      let specK2 := reencNoiseKeccak136_1fSingleFullV4Spec 3 128 .full .full (base0 + 22434#64)
        msg5 ((s5.drop 24576).take 128) ((s5.drop 11984).take 128)
      refine arm64WpFuncM_call specK2 (hCalls.keccak1fSingle_ok 128 (base0 + 22434#64) msg5 _ _)
        (F := ptsTo base0 .full (s5.take 11984) ∗
              ptsTo (base0 + 12112#64) .full ((s5.drop 12112).take 10322) ∗
              ptsTo (base0 + 22467#64) .full ((s5.drop 22467).take 61) ∗
              ptsTo (base0 + 22560#64) .full ((s5.drop 22560).take 2016) ∗
              ptsTo (base0 + 24704#64) .full (s5.drop 24704) ∗ F) ?_ ?_
      · rw [hSp4, hS5Msg5, hS5Desc2]
        simp only [specK2, reencNoiseKeccak136_1fSingleFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
        refine AtomSep.Entails.trans ?_
          (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)))
        · rw [hM5L]; sep_perm
        · refine ⟨Or.inr trivial, trivial, trivial, by omega,
            bv64_add_off_le hAb (by omega) (by decide),
            slice_length_eq (by omega), slice_length_eq (by omega)⟩
      · intro retsK2
        simp only [specK2, reencNoiseKeccak136_1fSingleFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
        refine elim_pure_4 fun hRetK2 => ?_
        rcases List.length_eq_one_iff.mp hRetK2 with ⟨retK2, rfl⟩
        let s6 := sliceReplace (sliceReplace s5 sha5 11984) sha5 24576
        have hRej4 := ptsTo_rejoin_4 (base := base0) (s := s5)
          (u1 := sha5) (u2 := msg5)
          (u3 := keccakSlicePairBytes (base0 + 22434#64) msg5.length (base0 + 22434#64) msg5.length)
          (u4 := sha5)
          (o1 := 11984) (l1 := 128) (o2 := 22434) (l2 := 33) (o3 := 22528) (l3 := 32) (o4 := 24576) (l4 := 128)
          (by decide) (by decide) (by decide) (by omega) (by omega)
          hSh5L hM5L (by simp) hSh5L
        have hS6Eq :
            sliceReplace (sliceReplace (sliceReplace (sliceReplace s5 sha5 11984) msg5 22434)
              (keccakSlicePairBytes (base0 + 22434#64) msg5.length (base0 + 22434#64) msg5.length) 22528)
              sha5 24576 = s6 := by
          have h1L : (sliceReplace s5 sha5 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS5Len]
          have h2 : sliceReplace (sliceReplace s5 sha5 11984) msg5 22434 = sliceReplace s5 sha5 11984 := by
            have hSame : ((sliceReplace s5 sha5 11984).drop 22434).take 33 = msg5 := by
              rw [sliceReplace_drop_take_disjoint (by omega) (by omega), hS5Msg5]
            rw [← hSame]; exact sliceReplace_eq_self (by omega)
          rw [h2]
          have h3 : sliceReplace (sliceReplace s5 sha5 11984)
              (keccakSlicePairBytes (base0 + 22434#64) msg5.length (base0 + 22434#64) msg5.length) 22528 =
              sliceReplace s5 sha5 11984 := by
            have hSame : ((sliceReplace s5 sha5 11984).drop 22528).take 32 =
                keccakSlicePairBytes (base0 + 22434#64) msg5.length (base0 + 22434#64) msg5.length := by
              rw [sliceReplace_drop_take_disjoint (by omega) (by omega), hM5L, hS5Desc2]
            rw [← hSame]; exact sliceReplace_eq_self (by omega)
          rw [h3]
        rw [hS6Eq] at hRej4
        have hS6Len : s6.length = 25792 := by
          have h1L : (sliceReplace s5 sha5 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS5Len]
          rw [sliceReplace_length (by omega), h1L]
        have hS6Sha3 : (s6.drop 25104).take 128 = sha3 := by
          have h1L : (sliceReplace s5 sha5 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS5Len]
          have hD : ∀ wr ∈ w2, disjointRange wr.1 wr.2.1.bytes 25104 128 = true := by
            intro wr hM; have h := List.all_eq_true.mp hW2 wr hM
            simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
          have h3L : (sliceReplace s3 sha3 25104).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
          rw [sliceReplace_drop_take_disjoint (by omega) (by omega),
              sliceReplace_drop_take_disjoint (by omega) (by omega),
              applyStackWrites_disjoint bases hBnd2 hD,
              sliceReplace_drop_take_disjoint (by omega) (by omega)]
          simpa [hSh3L] using sliceReplace_self (s := s3) (u := sha3) (off := 25104) (by omega)
        have hS6Sha4 : (s6.drop 25424).take 128 = sha4 := by
          have h1L : (sliceReplace s5 sha5 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS5Len]
          have hD : ∀ wr ∈ w2, disjointRange wr.1 wr.2.1.bytes 25424 128 = true := by
            intro wr hM; have h := List.all_eq_true.mp hW2 wr hM
            simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
          have h3L : (sliceReplace s3 sha3 25104).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
          rw [sliceReplace_drop_take_disjoint (by omega) (by omega),
              sliceReplace_drop_take_disjoint (by omega) (by omega),
              applyStackWrites_disjoint bases hBnd2 hD]
          simpa [hSh4L] using sliceReplace_self (s := sliceReplace s3 sha3 25104) (u := sha4) (off := 25424) (by omega)
        have hS6Sha5 : (s6.drop 24576).take 128 = sha5 := by
          have h1L : (sliceReplace s5 sha5 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS5Len]
          simpa [s6, hSh5L] using sliceReplace_self (s := sliceReplace s5 sha5 11984) (u := sha5) (off := 24576) (by omega)
        have hS6Pres : ∀ idx < 25792, ¬ b254Written idx → s6[idx]? = s2[idx]? := by
          intro idx hIdx hNW
          have h1L : (sliceReplace s5 sha5 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS5Len]
          have h3L : (sliceReplace s3 sha3 25104).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
          have hD2 : ∀ wr ∈ w2, disjointRange wr.1 wr.2.1.bytes idx 1 = true := by
            intro wr hM; have h := List.all_eq_true.mp hW2 wr hM
            simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; unfold b254Written at hNW; omega
          have hD1 : ∀ wr ∈ w1, disjointRange wr.1 wr.2.1.bytes idx 1 = true := by
            intro wr hM; have h := List.all_eq_true.mp hW1 wr hM
            simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; unfold b254Written at hNW; omega
          have h5Eq : s5[idx]? = s4[idx]? := by
            have hSl := applyStackWrites_disjoint bases hBnd2 hD2
            have hG := congrArg (fun l : List (BitVec 8) => l[0]?) hSl; simpa using hG
          have h3Eq : s3[idx]? = s2[idx]? := by
            have hSl := applyStackWrites_disjoint bases hBnd1 hD1
            have hG := congrArg (fun l : List (BitVec 8) => l[0]?) hSl; simpa using hG
          rw [sliceReplace_getElem?_outside (by omega) (by unfold b254Written at hNW; omega),
              sliceReplace_getElem?_outside (by omega) (by unfold b254Written at hNW; omega),
              h5Eq,
              sliceReplace_getElem?_outside (by omega) (by unfold b254Written at hNW; omega),
              sliceReplace_getElem?_outside (by omega) (by unfold b254Written at hNW; omega),
              h3Eq]
        have hS6Cst : cbd2CstInStack s6 := by
          intro p hp
          have hR : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
            simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have h1L : (sliceReplace s5 sha5 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS5Len]
          have h3L : (sliceReplace s3 sha3 25104).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
          have hD2 : ∀ wr ∈ w2, disjointRange wr.1 wr.2.1.bytes p.1 16 = true := by
            intro wr hM; have h := List.all_eq_true.mp hW2 wr hM
            simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
          have hD1 : ∀ wr ∈ w1, disjointRange wr.1 wr.2.1.bytes p.1 16 = true := by
            intro wr hM; have h := List.all_eq_true.mp hW1 wr hM
            simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
          rw [sliceReplace_drop_take_disjoint (by omega) (by omega),
              sliceReplace_drop_take_disjoint (by omega) (by omega),
              applyStackWrites_disjoint bases hBnd2 hD2,
              sliceReplace_drop_take_disjoint (by omega) (by omega),
              sliceReplace_drop_take_disjoint (by omega) (by omega),
              applyStackWrites_disjoint bases hBnd1 hD1]
          exact hS2Cst p hp
        -- Step 5: b255OpsPost + b256 via stepMlKemOpsFast -> b257
        rcases b255_post_and_b256_step base0 zetasPtr x29Val retK1 retK2
            (fun k => AsmCore.word128OfBytesLE s6 (16 * k)) hPre1 hPre2 with
          ⟨senv255, sb0_255, senv256, sb0_256, hPost255, hStep256, hArgs257,
           hB56, hL56, hD56, hCh56, hW56, hCp3, hCp4, hCp5⟩
        let sb0_init : SymBuf :=
          { base := base0, len := 25792, dq := .full,
            chunk16 := some (fun k => AsmCore.word128OfBytesLE s6 (16 * k)) }
        have hM6 : SymBufsMatch [sb0_init] [.init base0 .full s6] :=
          symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hS6Len) symBufsMatch_nil
        have hB6 : ∀ i sb, ([sb0_init] : List SymBuf)[i]? = some sb → sb.base = bases i := by
          intro i sb h; rcases i with _ | i
          · cases h; rfl
          · simp only [List.getElem?_cons_succ, List.getElem?_nil] at h; cases h
        refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic [.init base0 .full s6] ∗ F)
          (by dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; rw [← hRej4]; sep_perm) ?_
        have hAppNil2 : b255OpsPost.map PromotedOp.orig = b255OpsPost.map PromotedOp.orig ++ [] := by simp
        have hRetK2Cons : [retK2].reverse ++ senv2.map (SymVal.eval bases) =
            (.val retK2 :: senv2).map (SymVal.eval bases) := rfl
        rw [hAppNil2, hRetK2Cons]
        refine arm64WpFuncM_of_stepMlKemOpsFast hB6 hSym hAlloca hPost255 hM6 fun m255 hM255 => ?_
        dsimp only [evalPromotedOps]
        have hTerm255 : (d768Blk 255).term =
            Term.br 256 [63, 58, 101, 100, 98, 1, 66, 97, 4] := rfl
        rw [hTerm255]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
        refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768_local)
        rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 256 hBlk256, promoteBlock_keptAllocaPlan_ops]
        have hB255 := stepMlKemOpsFast_preserves_bases hPost255 hB6
        have hArgs256Eq : (envGetList (senv255.map (SymVal.eval bases)) [63, 58, 101, 100, 98, 1, 66, 97, 4]).reverse =
            (([63, 58, 101, 100, 98, 1, 66, 97, 4].map (symEnvGet senv255)).reverse).map (SymVal.eval bases) := by
          rw [envGetList_map_symVal, List.map_reverse]
        have hAppNil3 : (d768Blk 256).ops.map PromotedOp.orig = b256Ops.map PromotedOp.orig ++ [] := by
          rw [List.append_nil]; rfl
        rw [hAppNil3, hArgs256Eq]
        refine arm64WpFuncM_of_stepMlKemOpsFast hB255 hSym hAlloca hStep256 hM255 fun m256 hM256 => ?_
        dsimp only [evalPromotedOps]
        have hTerm256 : (d768Blk 256).term =
            Term.br 257 [11, 10, 9, 8, 7, 4] := rfl
        rw [hTerm256]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
        have hArgs257Eq : envGetList (senv256.map (SymVal.eval bases)) [11, 10, 9, 8, 7, 4] =
            [.int .w64 0#64, .int .w64 (base0 + 22528#64), .int .w64 (base0 + 20832#64),
             .int .w64 zetasPtr, .int .w64 x29Val, .int .w64 (base0 + 11984#64)] := by
          rw [envGetList_map_symVal, hArgs257]; rfl
        rw [hArgs257Eq]
        rcases symBufsMatch_cons_elim hM256 with ⟨c0_7, mN7, rfl, hMc0_7, hMN7⟩
        cases symBufsMatch_nil_elim hMN7
        rcases hMc0_7 with ⟨s7, rfl, hS7Len, hS7Bnd, hS7Const, hS7C16, hS7C8, hS7Ch⟩
        have hS7M : sb0_256.Matches (.init base0 .full s7) := by
          rw [← hB56, ← hD56]; exact ⟨s7, rfl, hS7Len, hS7Bnd, hS7Const, hS7C16, hS7C8, hS7Ch⟩
        have hPres7 := symBuf_preserves_outside_pred (P := fun x => 22528 ≤ x ∧ x < 22912)
          (by decide) isB255PostWritten16_sound hS6Len hL56 hCh56 hS7M hW56
        have hExtractSha : ∀ (dstOff srcBlk : Nat) (sha : List (BitVec 8)),
            sha.length = 128 →
            (s6.drop (16 * srcBlk)).take 128 = sha →
            ((List.range 8).map fun m => lookupNat sb0_256.cache16 (dstOff + 16 * m)) =
              ((List.range 8).map fun m => some (AsmCore.word128OfBytesLE s6 (16 * (srcBlk + m)))) →
            dstOff + 128 ≤ 25792 → 16 * srcBlk + 128 ≤ 25792 →
            (s7.drop dstOff).take 128 = sha := by
          intro dstOff srcBlk sha hShL hS6Sh hCp hDB hSB
          apply List.ext_getElem
          · simp [hPres7.1, hShL]; omega
          · intro idx hi1 hi2
            have hIdx : idx < 128 := by rw [hShL] at hi2; exact hi2
            let m := idx / 16; let r := idx % 16
            have hm : m < 8 := by omega
            have hr : r < 16 := Nat.mod_lt _ (by omega)
            have hGet := congrArg (fun l => l[m]?) hCp
            simp only [List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.some.injEq] at hGet
            have hSl := (hS7M.get_cache16 hGet).2.2
            rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)] at hSl
            have hEq := congrArg (fun l : List (BitVec 8) => l[r]?) hSl
            simp only [List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop] at hEq
            have hShG := congrArg (fun l : List (BitVec 8) => l[idx]?) hS6Sh
            simp only [List.getElem?_take, hIdx, ↓reduceIte, List.getElem?_drop] at hShG
            have hA1 : dstOff + 16 * m + r = dstOff + idx := by omega
            have hA2 : 16 * (srcBlk + m) + r = 16 * srcBlk + idx := by omega
            rw [hA1, hA2] at hEq
            have hFin := hEq.trans hShG
            rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi2] at hFin
            simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hFin
        have hS7Sha3 : (s7.drop 22528).take 128 = sha3 :=
          hExtractSha 22528 1569 sha3 hSh3L hS6Sha3 hCp3 (by decide) (by decide)
        have hS7Sha4 : (s7.drop 22656).take 128 = sha4 :=
          hExtractSha 22656 1589 sha4 hSh4L hS6Sha4 hCp4 (by decide) (by decide)
        have hS7Sha5 : (s7.drop 22784).take 128 = sha5 :=
          hExtractSha 22784 1536 sha5 hSh5L hS6Sha5 hCp5 (by decide) (by decide)
        have hS7Cst : cbd2CstInStack s7 := by
          intro p hp
          have hR : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
            simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          have hSame : (s7.drop p.1).take 16 = (s6.drop p.1).take 16 := by
            apply List.ext_getElem
            · simp [hPres7.1, hS6Len]
            · intro j hj1 hj2
              have hj : j < 16 := by simp at hj2; exact hj2.1
              have hEq := hPres7.2 (p.1 + j) (by omega) (by omega)
              rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hEq
              simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hEq
          rw [hSame]; exact hS6Cst p hp
        have hS7Pres : ∀ idx < 25792, ¬ b254Written idx → s7[idx]? = s2[idx]? := by
          intro idx hIdx hNW
          exact (hPres7.2 idx hIdx (by unfold b254Written at hNW; omega)).trans (hS6Pres idx hIdx hNW)
        have hUnpack : (interpBufMem arm64V4Arch.logic [.init sb0_256.base sb0_256.dq s7] ∗ F) ⊢
            (ptsTo base0 .full s7 ∗ F) := by
          dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]; rw [hB56, hD56]; sep_perm
        refine AtomSep.Entails.trans hUnpack ?_
        exact hCont s7 hPres7.1 hS7Cst hS7Sha3 hS7Sha4 hS7Sha5 hS7Pres

/-- **Part B (`b254..b272 -> b273`)**: `memset(e1)` + `keccak2(coins‖3,4,5)` + `e1[0..2]` CBD2
    + `keccak2(coins‖6)` + `e2` CBD2. -/
private theorem decaps768V5_partB_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (post tailPost : List Val → SepProp)
    (stack coins : List (BitVec 8)) (zetasPtr x29Val : BitVec 64)
    (regs : RegEnv) (F : SepProp)
    (hCalls : Decaps768ReencNoiseCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hX29 : x29Val = ab 0 + 25856#64)
    (hStackLen : stack.length = 25792)
    (hCoinsLen : coins.length = 32)
    (hCoins19248 : (stack.drop 19248).take 32 = coins)
    (hCst : cbd2CstInStack stack)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25792 →
      (stack'.drop 20832).take 512 = poly16ToBytes (reencNoiseE1 coins 0) →
      (stack'.drop 21344).take 512 = poly16ToBytes (reencNoiseE1 coins 1) →
      (stack'.drop 21856).take 512 = poly16ToBytes (reencNoiseE1 coins 2) →
      (stack'.drop 11984).take 512 = poly16ToBytes (reencNoiseE2 coins) →
      (∀ idx < 25792, ¬ b254Written idx → stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 273 [.int .w64 zetasPtr, .int .w64 x29Val] regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 254 [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  let sha3 := shake256List 128 (coins ++ [3#8])
  let sha4 := shake256List 128 (coins ++ [4#8])
  let sha5 := shake256List 128 (coins ++ [5#8])
  have hSh3L : sha3.length = 128 := shake256List_length 128 (coins ++ [3#8])
  have hSh4L : sha4.length = 128 := shake256List_length 128 (coins ++ [4#8])
  have hSh5L : sha5.length = 128 := shake256List_length 128 (coins ++ [5#8])
  refine decaps768V5_b254_ok hCalls hAb hStackLen hCoinsLen hCoins19248 hCst
    fun s2 hS2Len hS2Cst hS2Msg3 hS2Msg4 hS2Msg5 hS2D1_0 hS2Pres => ?_
  refine decaps768V5_b255_ok hCalls hAb hS2Len hCoinsLen hS2Cst hS2Msg3 hS2Msg4 hS2Msg5 hS2D1_0
    fun s7 hL7 hS7Cst hS7Sha3 hS7Sha4 hS7Sha5 hS7Pres2 => ?_
  have hS7Pres : ∀ idx < 25792, ¬ b254Written idx → s7[idx]? = stack[idx]? := fun idx hIdx hNW =>
    (hS7Pres2 idx hIdx hNW).trans (hS2Pres idx hIdx hNW)
  -- e1[0], e1[1], e1[2] via e1_iter_wp
  refine e1_iter_wp 0 hX29 hL7 hSh3L hS7Sha3 hS7Cst fun s8 hL8 hC8 hP8 hE1_0 => ?_
  rw [ite_eq_left (by decide : (0 : Fin 3).val < 2)]
  have hE1_0' : (s8.drop 20832).take 512 = poly16ToBytes (neonCbd2Poly16 sha3) := by
    simpa using hE1_0
  have hSlicePres : ∀ {sa sb : List (BitVec 8)} {off len : Nat},
      sa.length = 25792 → sb.length = 25792 → off + len ≤ 25792 →
      (∀ j < len, sb[off + j]? = sa[off + j]?) → (sb.drop off).take len = (sa.drop off).take len := by
    intro sa sb off len hLa hLb hBnd hEq
    apply List.ext_getElem
    · simp [hLa, hLb]
    · intro j hj1 hj2
      have hj : j < len := by simp [hLa] at hj2; omega
      have h := hEq j hj
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
      simpa [List.getElem_take, List.getElem_drop] using Option.some.inj h
  have hS8Sha4 : (s8.drop 22656).take 128 = sha4 := by
    rw [hSlicePres hL7 hL8 (by decide) (fun j hj => hP8 (22656 + j) (by omega)
          (by unfold cbd2LocalWritten; omega) (by omega)), hS7Sha4]
  have hS8Sha5 : (s8.drop 22784).take 128 = sha5 := by
    rw [hSlicePres hL7 hL8 (by decide) (fun j hj => hP8 (22784 + j) (by omega)
          (by unfold cbd2LocalWritten; omega) (by omega)), hS7Sha5]
  refine e1_iter_wp 1 hX29 hL8 hSh4L hS8Sha4 hC8 fun s9 hL9 hC9 hP9 hE1_1 => ?_
  rw [ite_eq_left (by decide : (1 : Fin 3).val < 2)]
  have hE1_1' : (s9.drop 21344).take 512 = poly16ToBytes (neonCbd2Poly16 sha4) := by
    simpa using hE1_1
  have hS9Sha5 : (s9.drop 22784).take 128 = sha5 := by
    rw [hSlicePres hL8 hL9 (by decide) (fun j hj => hP9 (22784 + j) (by omega)
          (by unfold cbd2LocalWritten; omega) (by omega)), hS8Sha5]
  have hS9E1_0 : (s9.drop 20832).take 512 = poly16ToBytes (neonCbd2Poly16 sha3) := by
    rw [hSlicePres hL8 hL9 (by decide) (fun j hj => hP9 (20832 + j) (by omega)
          (by unfold cbd2LocalWritten; omega) (by omega)), hE1_0']
  refine e1_iter_wp 2 hX29 hL9 hSh5L hS9Sha5 hC9 fun s10 hL10 hC10 hP10 hE1_2 => ?_
  rw [ite_eq_right (by decide : ¬ ((2 : Fin 3).val < 2))]
  have hS10Pres : ∀ idx < 25792, ¬ b254Written idx → s10[idx]? = stack[idx]? := by
    intro idx hIdx hNW
    have hNC : ¬ cbd2LocalWritten idx := by unfold cbd2LocalWritten; unfold b254Written at hNW; omega
    have h10 := hP10 idx hIdx hNC (by unfold b254Written at hNW; omega)
    have h9 := hP9 idx hIdx hNC (by unfold b254Written at hNW; omega)
    have h8 := hP8 idx hIdx hNC (by unfold b254Written at hNW; omega)
    exact h10.trans (h9.trans (h8.trans (hS7Pres idx hIdx hNW)))
  have hS10Coins : (s10.drop 19248).take 32 = coins := by
    rw [hSlicePres hStackLen hL10 (by decide) (fun j hj => hS10Pres (19248 + j) (by omega)
          (by unfold b254Written; omega)), hCoins19248]
  have hS10E1_0 : (s10.drop 20832).take 512 = poly16ToBytes (reencNoiseE1 coins 0) := by
    rw [hSlicePres hL9 hL10 (by decide) (fun j hj => hP10 (20832 + j) (by omega)
          (by unfold cbd2LocalWritten; omega) (by omega)), hS9E1_0]; rfl
  have hS10E1_1 : (s10.drop 21344).take 512 = poly16ToBytes (reencNoiseE1 coins 1) := by
    rw [hSlicePres hL9 hL10 (by decide) (fun j hj => hP10 (21344 + j) (by omega)
          (by unfold cbd2LocalWritten; omega) (by omega)), hE1_1']; rfl
  have hS10E1_2 : (s10.drop 21856).take 512 = poly16ToBytes (reencNoiseE1 coins 2) := by
    exact hE1_2
  -- Enter b265 -> b273 via decaps768V5_b265_ok
  refine decaps768V5_b265_ok envCtx cfg ab onExit post tailPost s10 coins zetasPtr x29Val regs F
    hCalls hAb hX29 hL10 hCoinsLen hS10Coins hC10 fun s11 hL11 hE2 hP11 => ?_
  refine hCont s11 hL11 ?_ ?_ ?_ hE2 ?_
  · rw [hSlicePres hL10 hL11 (by decide) (fun j hj => hP11 (20832 + j) (by omega)
          (by unfold b265Written; omega)), hS10E1_0]
  · rw [hSlicePres hL10 hL11 (by decide) (fun j hj => hP11 (21344 + j) (by omega)
          (by unfold b265Written; omega)), hS10E1_1]
  · rw [hSlicePres hL10 hL11 (by decide) (fun j hj => hP11 (21856 + j) (by omega)
          (by unfold b265Written; omega)), hS10E1_2]
  · intro idx hIdx hNW
    exact (hP11 idx hIdx (fun h => hNW (b265Written_sub_b254 h))).trans (hS10Pres idx hIdx hNW)

/-! ## 4. Part A (`b224..b253 -> b254`): Prologue, `rHat[0..2]` CBD2 + Forward NTT -/

private structure NttC where
  c1 : BitVec 64
  c5 : BitVec 64
  c6 : BitVec 64
  c7 : BitVec 64
  c9 : BitVec 64
  c10 : BitVec 64
  c11 : BitVec 64
  c12 : BitVec 64
  c13 : BitVec 64
  c14 : BitVec 64
  c15 : BitVec 64
  c16 : BitVec 64
  c17 : BitVec 64
  c18 : BitVec 64
  c19 : BitVec 64
  c20 : BitVec 64
  c22 : BitVec 64
  c23 : BitVec 64
  c24 : BitVec 64
  c25 : BitVec 64
  c26 : BitVec 64

private def nttCActual : NttC where
  c1 := 64434#64
  c5 := 1017#64
  c6 := 732#64
  c7 := 8800#64
  c9 := 411#64
  c10 := 18426#64
  c11 := 55004#64
  c12 := 608#64
  c13 := 24313#64
  c14 := 8859#64
  c15 := 37463#64
  c16 := 26675#64
  c17 := 63965#64
  c18 := 49373#64
  c19 := 62209#64
  c20 := 20159#64
  c22 := 63934#64
  c23 := 21438#64
  c24 := 39294#64
  c25 := 64855#64
  c26 := 63994#64

private def b228SArgs (inPtr dstP16 zetas x29 : SymVal) (iVal : BitVec 64) (nc : NttC) : List SymVal :=
  [inPtr, .val (.int .w64 nc.c1), dstP16, .ptr 0 11984, zetas,
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), x29,
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15), .val (.int .w64 nc.c16),
   .val (.int .w64 nc.c17), .val (.int .w64 nc.c18), .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
   .val (.int .w64 iVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def b229SArgs (offVal : BitVec 64) (inPtr dstP16 curIn zetas x29 : SymVal)
    (iVal iNextVal : BitVec 64) (nc : NttC) : List SymVal :=
  [.val (.int .w64 offVal), inPtr, .val (.int .w64 nc.c1), dstP16, curIn, .ptr 0 11984, zetas,
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), x29,
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15), .val (.int .w64 nc.c16),
   .val (.int .w64 nc.c17), .val (.int .w64 nc.c18), .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
   .val (.int .w64 iVal), .val (.int .w64 iNextVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def b235SArgs (inPtr dstP16 zetas x29 : SymVal) (iVal iNextVal : BitVec 64) (nc : NttC) :
    List SymVal :=
  [inPtr, .val (.int .w64 nc.c1), dstP16, .ptr 0 11984, zetas,
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), x29,
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15), .val (.int .w64 nc.c16),
   .val (.int .w64 nc.c17), .val (.int .w64 nc.c18), .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
   .val (.int .w64 iVal), .val (.int .w64 iNextVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def b234Ops : List Op := (d768Blk 234).ops

private theorem symBuf_matches_slot8 {base : BitVec 64} {bs : List (BitVec 8)} (hLen : bs.length = 8) :
    ({ base := base, len := 8, dq := .full } : SymBuf).Matches (.init base .full bs) := by
  refine ⟨bs, rfl, hLen, by show 8 ≤ 2 ^ 64; decide, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h
  · intro _ _ h; cases h

private theorem b228_step (i : Fin 3) (base0 base1 base2 dstP16Val zetasPtr : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8))) (nc : NttC) :
    let sb0 : SymBuf := { base := base0, len := 22368, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := base1, len := 128, dq := .full, constBytes := bsOpt }
    let sb2 : SymBuf := { base := base2, len := 8, dq := .full }
    let sargs := b228SArgs (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val))
      (.val (.int .w64 zetasPtr)) (.ptr 2 72) (BitVec.ofNat 64 i.val) nc
    ∃ sb0',
      runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 1 228 sargs [sb0, sb1, sb2] =
        some (229,
          b229SArgs 0#64 (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val))
            (.val (.int .w64 (0#64 ||| base1))) (.val (.int .w64 zetasPtr)) (.ptr 2 72)
            (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) nc,
          [sb0', sb1, sb2]) ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isTmpZeroWritten16 p.1) = true := by
  revert i; apply fin3_ind <;> (
    intro sb0 sb1 sb2 sargs
    simp only [runBrChain_eq_FE]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl)

private theorem rHat_partA_step_0 (base0 base1 base2 dstP16Val zetasPtr iVal iNextVal : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 128) (k : Cbd2K) (nc : NttC) :
    let sb0 : SymBuf := { base := base0, len := 22368, dq := .full, chunk16 := some f0, cache16 := cbd2SpillCacheK k }
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    let sb2 : SymBuf := { base := base2, len := 8, dq := .full }
    let sb2' : SymBuf := { base := base2, len := 8, dq := .full, cache8 := [(0, dstP16Val)] }
    let t1 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c0 c1 c2 c3
    let t2 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c0 c1 c2 c3
    let t3 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c0 c1 c2 c3
    let t4 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c0 c1 c2 c3
    let w4_7 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k.k480
    let w0_3 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k.k490
    let w12_15 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k.k460
    let w8_11 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k.k470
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
    let h0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e0 o0
    let s1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e1 o1
    runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 1 229
      (b229SArgs 0#64 (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val)) (.ptr 1 0)
        (.val (.int .w64 zetasPtr)) (.ptr 2 72) iVal iNextVal nc)
      [sb0, sb1, sb2] =
      some (230,
        [.val (.int .w64 0#64), .val (.int .w64 base1), .ptr 0 1952, .val (.int .w64 nc.c1),
         .ptr 0 1952, .ptr 1 64, .ptr 0 11984, .val (.int .w64 zetasPtr),
         .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), .ptr 2 72,
         .val (.v128 o1),
         .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
         .val (.v128 h0),
         .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15),
         .val (.v128 s1), .val (.v128 o3), .val (.v128 e3), .val (.v128 s0),
         .val (.v128 o2), .val (.v128 e1), .val (.v128 e2),
         .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
         .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
         .val (.int .w64 iVal), .val (.int .w64 iNextVal),
         .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
         .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)],
        [sb0, sb1, sb2']) :=
  runBrChainFE_sound rfl

private theorem rHat_partA_step_256 (base0 base1 base2 dstP16Val zetasPtr iVal iNextVal : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7 : BitVec 128) (k : Cbd2K) (nc : NttC) :
    let sb0 : SymBuf := { base := base0, len := 22368, dq := .full, chunk16 := some f0, cache16 := cbd2SpillCacheK k }
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    let sb2 : SymBuf := { base := base2, len := 8, dq := .full, cache8 := [(0, dstP16Val)] }
    let t1 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 0 c4 c5 c6 c7
    let t2 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 1 c4 c5 c6 c7
    let t3 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 2 c4 c5 c6 c7
    let t4 := MlKemV5SimdBridgesWave4.simdDeinterleave4_16b 3 c4 c5 c6 c7
    let w4_7 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k.k480
    let w0_3 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k.k490
    let w12_15 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k.k460
    let w8_11 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure.hwGatherU32x4 t1 t2 t3 t4 k.k470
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
    let h0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e0 o0
    let s1 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e1 o1
    runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 1 229
      (b229SArgs 256#64 (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val)) (.ptr 1 64)
        (.val (.int .w64 zetasPtr)) (.ptr 2 72) iVal iNextVal nc)
      [sb0, sb1, sb2] =
      some (230,
        [.val (.int .w64 256#64), .val (.int .w64 base1), .ptr 0 1952, .val (.int .w64 nc.c1),
         .ptr 0 1952, .ptr 1 128, .ptr 0 11984, .val (.int .w64 zetasPtr),
         .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), .ptr 2 72,
         .val (.v128 o1),
         .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
         .val (.v128 h0),
         .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15),
         .val (.v128 s1), .val (.v128 o3), .val (.v128 e3), .val (.v128 s0),
         .val (.v128 o2), .val (.v128 e1), .val (.v128 e2),
         .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
         .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
         .val (.int .w64 iVal), .val (.int .w64 iNextVal),
         .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
         .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)],
        [sb0, sb1, sb2]) :=
  runBrChainFE_sound rfl

private theorem rHat_partB_step_0 (base0 base1 base2 dstP16Val zetasPtr iVal iNextVal : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7 e0 o0 e1 o1 e2 o2 e3 o3 s1 : BitVec 128) (k : Cbd2K) (nc : NttC) :
    let sb0 : SymBuf := { base := base0, len := 22368, dq := .full, chunk16 := some f0, cache16 := cbd2SpillCacheK k }
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    let sb2 : SymBuf := { base := base2, len := 8, dq := .full, cache8 := [(0, dstP16Val)] }
    let s0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e0 o0
    let h0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e0 o0
    let s2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e2 o2
    let s3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e3 o3
    let a230 : List SymVal :=
      [.val (.int .w64 0#64), .val (.int .w64 base1), .ptr 0 1952, .val (.int .w64 nc.c1),
       .ptr 0 1952, .ptr 1 64, .ptr 0 11984, .val (.int .w64 zetasPtr),
       .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), .ptr 2 72,
       .val (.v128 o1),
       .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
       .val (.v128 h0),
       .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15),
       .val (.v128 s1), .val (.v128 o3), .val (.v128 e3), .val (.v128 s0),
       .val (.v128 o2), .val (.v128 e1), .val (.v128 e2),
       .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
       .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
       .val (.int .w64 iVal), .val (.int .w64 iNextVal),
       .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
       .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]
    ∃ a234 b234 senv' sb0',
      runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 4 230 a230 [sb0, sb1, sb2] = some (234, a234, b234) ∧
      stepMlKemOpsFast emptySymMap allocaMap0 b234Ops a234.reverse b234 = some (senv', [sb0', sb1, sb2]) ∧
      symEnvGet senv' 0 = .val (.bool true) ∧
      [77, 76, 74, 17, 73, 72, 71, 70, 69, 68, 67, 63, 62, 61, 60, 57, 56, 54,
       44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33].map (symEnvGet senv') =
        b229SArgs 256#64 (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val)) (.ptr 1 64)
          (.val (.int .w64 zetasPtr)) (.ptr 2 72) iVal iNextVal nc ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isCbd2LocalWritten16 p.1) = true ∧
      ((cbd2SpillCacheK k).map fun p => lookupNat sb0'.cache16 p.1) = ((cbd2SpillCacheK k).map fun p => some p.2) ∧
      ((List.range 16).map fun m => lookupNat sb0'.cache16 (11984 + 16 * m)) =
        ((List.finRange 16).map fun m =>
          some (hwCbd2PartBVars e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
            k.k4a0 k.k4b0 k.k4c0 k.k4d0 k.k4e0 k.k4f0 k.k500 k.k510 k.k520 k.k530
            k.k540 k.k550 k.k560 k.k570 k.k580 k.k590 k.k5a0 k.k5b0 m)) := by
  intro sb0 sb1 sb2 s0 h0 s2 s3 a230
  rw [runBrChain_eq_FE]
  apply exists_ab_senv_of_fe
  simp only [d768EnvGet_toList]
  refine ⟨_, _, _, _, rfl, stepMlKemOpsFast_ofArgs_of_FE rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem rHat_partB_step_256 (base0 base1 base2 dstP16Val zetasPtr iVal iNextVal : BitVec 64)
    (f0 : Nat → BitVec 128) (bsOpt : Option (List (BitVec 8)))
    (c0 c1 c2 c3 c4 c5 c6 c7 e0 o0 e1 o1 e2 o2 e3 o3 s1 : BitVec 128) (k : Cbd2K) (nc : NttC) :
    let sb0 : SymBuf := { base := base0, len := 22368, dq := .full, chunk16 := some f0, cache16 := cbd2SpillCacheK k }
    let sb1 : SymBuf :=
      { base := base1, len := 128, dq := .full, constBytes := bsOpt,
        cache16 := [(0, c0), (16, c1), (32, c2), (48, c3), (64, c4), (80, c5), (96, c6), (112, c7)] }
    let sb2 : SymBuf := { base := base2, len := 8, dq := .full, cache8 := [(0, dstP16Val)] }
    let s0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e0 o0
    let h0 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAddhn4h e0 o0
    let s2 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e2 o2
    let s3 := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdAdd4s e3 o3
    let a230 : List SymVal :=
      [.val (.int .w64 256#64), .val (.int .w64 base1), .ptr 0 1952, .val (.int .w64 nc.c1),
       .ptr 0 1952, .ptr 1 128, .ptr 0 11984, .val (.int .w64 zetasPtr),
       .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), .ptr 2 72,
       .val (.v128 o1),
       .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
       .val (.v128 h0),
       .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15),
       .val (.v128 s1), .val (.v128 o3), .val (.v128 e3), .val (.v128 s0),
       .val (.v128 o2), .val (.v128 e1), .val (.v128 e2),
       .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
       .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
       .val (.int .w64 iVal), .val (.int .w64 iNextVal),
       .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
       .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]
    ∃ a234 b234 senv' sb0',
      runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 4 230 a230 [sb0, sb1, sb2] = some (234, a234, b234) ∧
      stepMlKemOpsFast emptySymMap allocaMap0 b234Ops a234.reverse b234 = some (senv', [sb0', sb1, sb2]) ∧
      symEnvGet senv' 0 = .val (.bool false) ∧
      [76, 74, 17, 72, 71, 70, 69, 68, 67, 63, 62, 61, 60, 57, 56, 54,
       44, 43, 42, 41, 40, 39, 38, 37, 36, 35, 34, 33].map (symEnvGet senv') =
        b235SArgs (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val))
          (.val (.int .w64 zetasPtr)) (.ptr 2 72) iVal iNextVal nc ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isCbd2LocalWritten16 p.1) = true ∧
      ((cbd2SpillCacheK k).map fun p => lookupNat sb0'.cache16 p.1) = ((cbd2SpillCacheK k).map fun p => some p.2) ∧
      ((List.range 16).map fun m => lookupNat sb0'.cache16 (11984 + 16 * m)) = List.replicate 16 none ∧
      ((List.range 16).map fun m => lookupNat sb0'.cache16 (12240 + 16 * m)) =
        ((List.finRange 16).map fun m =>
          some (hwCbd2PartBVars e0 o0 e1 o1 e2 o2 e3 o3 s1 s2 s3
            k.k4a0 k.k4b0 k.k4c0 k.k4d0 k.k4e0 k.k4f0 k.k500 k.k510 k.k520 k.k530
            k.k540 k.k550 k.k560 k.k570 k.k580 k.k590 k.k5a0 k.k5b0 m)) := by
  intro sb0 sb1 sb2 s0 h0 s2 s3 a230
  rw [runBrChain_eq_FE]
  apply exists_ab_senv_of_fe
  simp only [d768EnvGet_toList]
  refine ⟨_, _, _, _, rfl, stepMlKemOpsFast_ofArgs_of_FE rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem rHat_cbd2_bufReaches (i : Fin 3)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base0 base1 base2 dstP16Val zetasPtr : BitVec 64} {s0 bs slot8 : List (BitVec 8)}
    (hAb0 : ab 0 = base0) (hLen0 : s0.length = 22368) (hBsLen : bs.length = 128) (hSl8 : slot8.length = 8)
    (hCst0 : cbd2CstInStack s0)
    (hCont : ∀ s3 slot8' : List (BitVec 8),
      s3.length = 22368 → slot8'.length = 8 → cbd2CstInStack s3 →
      (∀ idx < 22368, ¬ cbd2LocalWritten idx → s3[idx]? = s0[idx]?) →
      (s3.drop 11984).take 512 = poly16ToBytes (neonCbd2Poly16 bs) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 235
        ((b235SArgs (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val))
          (.val (.int .w64 zetasPtr)) (.ptr 2 72)
          (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) nttCActual).map
          (SymVal.eval (fun j => match j with | 0 => base0 | 1 => base1 | 2 => base2 | _ => 0#64)))
        rs [.init base0 .full s3, .init base1 .full bs, .init base2 .full slot8'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 228
      ((b228SArgs (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val))
        (.val (.int .w64 zetasPtr)) (.ptr 2 72) (BitVec.ofNat 64 i.val) nttCActual).map
        (SymVal.eval (fun j => match j with | 0 => base0 | 1 => base1 | 2 => base2 | _ => 0#64)))
      rs [.init base0 .full s0, .init base1 .full bs, .init base2 .full slot8] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun j => match j with | 0 => base0 | 1 => base1 | 2 => base2 | _ => 0#64
  have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  have hBlk234 : mlkemV5Decaps768_l1.blocks[234]? = some (d768Blk 234) := d768Blk_lookup (by decide)
  -- Step 1: b228 -> b229
  let sb0_init : SymBuf :=
    { base := base0, len := 22368, dq := .full,
      chunk16 := some (fun k => AsmCore.word128OfBytesLE s0 (16 * k)) }
  let sb1_init : SymBuf := { base := base1, len := 128, dq := .full, constBytes := some bs }
  let sb2_init : SymBuf := { base := base2, len := 8, dq := .full }
  have hM0 : SymBufsMatch [sb0_init, sb1_init, sb2_init]
      [.init base0 .full s0, .init base1 .full bs, .init base2 .full slot8] :=
    symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hLen0)
      (symBufsMatch_cons (symBuf_matches_const (by decide) hBsLen)
        (symBufsMatch_cons (symBuf_matches_slot8 hSl8) symBufsMatch_nil))
  have hB0 : ∀ j sb, ([sb0_init, sb1_init, sb2_init] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h
    rcases j with _ | _ | _ | j
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h
  rcases b228_step i base0 base1 base2 dstP16Val zetasPtr
      (fun k => AsmCore.word128OfBytesLE s0 (16 * k)) (some bs) nttCActual with
    ⟨sb0_1, hCh228, hB1', hL1', hD1', hCh1', hW1'⟩
  refine bufReaches_runBrChain 1 hB0 hSym hAlloca hCh228 hM0 fun m1 hM1 => ?_
  rcases symBufsMatch_cons_elim hM1 with ⟨c0_1, mR1, rfl, hMc0_1, hMR1⟩
  rcases symBufsMatch_cons_elim hMR1 with ⟨c1_1, mR1b, rfl, hMc1_1, hMR1b⟩
  rcases symBufsMatch_cons_elim hMR1b with ⟨c2_1, mN1, rfl, hMc2_1, hMN1⟩
  cases symBufsMatch_nil_elim hMN1
  rcases hMc0_1 with ⟨s1, rfl, hS1Len, hS1Bnd, hS1Const, hS1C16, hS1C8, hS1Ch⟩
  have hS1M : sb0_1.Matches (.init base0 .full s1) := by
    rw [← hB1', ← hD1']; exact ⟨s1, rfl, hS1Len, hS1Bnd, hS1Const, hS1C16, hS1C8, hS1Ch⟩
  rw [hB1', hD1']
  rcases hMc1_1 with ⟨bs1, rfl, _, _, hBs1Const, _, _, _⟩
  have hBs1Eq : bs1 = bs := hBs1Const bs rfl; subst bs1
  rcases hMc2_1 with ⟨sl1, rfl, hSl1Len, _, _, _, _, _⟩
  dsimp only at hSl1Len ⊢
  have hPres1 := symBuf_preserves_outside_pred (P := fun x => 11984 ≤ x ∧ x < 12496)
    (by decide) isTmpZeroWritten16_sound hLen0 hL1' hCh1' hS1M hW1'
  have hCst1 : cbd2CstInStack s1 := by
    intro p hp
    have hRange : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
      simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hSame : (s1.drop p.1).take 16 = (s0.drop p.1).take 16 := by
      apply List.ext_getElem
      · simp [hPres1.1, hLen0]
      · intro j hj1 hj2
        have hj : j < 16 := by simp at hj2; exact hj2.1
        have hEq := hPres1.2 (p.1 + j) (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hEq
        simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hEq
    rw [hSame]; exact hCst0 p hp
  -- Rewrite curIn from `0 ||| base1` to `.ptr 1 0`
  have hSwap229 :
      (b229SArgs 0#64 (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val))
        (.val (.int .w64 (0#64 ||| base1))) (.val (.int .w64 zetasPtr)) (.ptr 2 72)
        (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) nttCActual).map (SymVal.eval bases) =
      (b229SArgs 0#64 (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val))
        (.ptr 1 0) (.val (.int .w64 zetasPtr)) (.ptr 2 72)
        (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) nttCActual).map (SymVal.eval bases) := by
    rw [BitVec.zero_or]; rfl
  rw [hSwap229]
  -- Step 2: CBD2 iter 0 (b229..b234 -> b229)
  let sb1 : SymBuf :=
    { base := base1, len := 128, dq := .full, constBytes := some bs,
      cache16 := [(0, AsmCore.word128OfBytesLE bs 0), (16, AsmCore.word128OfBytesLE bs 16),
                  (32, AsmCore.word128OfBytesLE bs 32), (48, AsmCore.word128OfBytesLE bs 48),
                  (64, AsmCore.word128OfBytesLE bs 64), (80, AsmCore.word128OfBytesLE bs 80),
                  (96, AsmCore.word128OfBytesLE bs 96), (112, AsmCore.word128OfBytesLE bs 112)] }
  let sb0_a : SymBuf :=
    { base := base0, len := 22368, dq := .full,
      chunk16 := some (fun k => AsmCore.word128OfBytesLE s1 (16 * k)),
      cache16 := cbd2SpillCache }
  have hMa : SymBufsMatch [sb0_a, sb1, sb2_init]
      [.init base0 .full s1, .init base1 .full bs, .init base2 .full sl1] :=
    symBufsMatch_cons (symBuf_matches_chunk16_cbd2 (by decide) (by decide) (by decide) hPres1.1 hCst1)
      (symBufsMatch_cons (symBuf_matches_bytes128 hBsLen)
        (symBufsMatch_cons (symBuf_matches_slot8 hSl1Len) symBufsMatch_nil))
  have hBa : ∀ j sb, ([sb0_a, sb1, sb2_init] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h
    rcases j with _ | _ | _ | j
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h
  refine bufReaches_runBrChain 1 hBa hSym hAlloca
    (rHat_partA_step_0 base0 base1 base2 dstP16Val zetasPtr (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1))
      (fun k => AsmCore.word128OfBytesLE s1 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112) cbd2KActual nttCActual)
    hMa fun m230_0 hM230_0 => ?_
  rcases rHat_partB_step_0 base0 base1 base2 dstP16Val zetasPtr (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1))
      (fun k => AsmCore.word128OfBytesLE s1 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112)
      _ _ _ _ _ _ _ _ _ cbd2KActual nttCActual with
    ⟨a234_0, b234_0, senv0', sb0_0', hCh0, hSt0, hCond0, hArgs0, hBase0', hLen0', hDq0', hChunk0', hW0', hCst0', hOut0'⟩
  have hB230_0 : ∀ j sb, ([sb0_a, sb1, { base := base2, len := 8, dq := .full, cache8 := [(0, dstP16Val)] }] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h
    rcases j with _ | _ | _ | j
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h
  refine bufReaches_runBrChain 4 hB230_0 hSym hAlloca hCh0 hM230_0 fun m234_0 hM234_0 => ?_
  have hB234_0 := runBrChain_preserves_bases 4 hCh0 hB230_0
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk234 rfl hB234_0 hSym hAlloca hSt0
    (by rw [hCond0]; rfl) hM234_0 fun m2 hM2 => ?_
  simp only [ite_true, hArgs0]
  rcases symBufsMatch_cons_elim hM2 with ⟨c0_2, mR2, rfl, hMc0_2, hMR2⟩
  rcases symBufsMatch_cons_elim hMR2 with ⟨c1_2, mR2b, rfl, hMc1_2, hMR2b⟩
  rcases symBufsMatch_cons_elim hMR2b with ⟨c2_2, mN2, rfl, hMc2_2, hMN2⟩
  cases symBufsMatch_nil_elim hMN2
  rcases hMc0_2 with ⟨s2, rfl, hS2Len, hS2Bnd, hS2Const, hS2C16, hS2C8, hS2Ch⟩
  have hS2M : sb0_0'.Matches (.init base0 .full s2) := by
    rw [← hBase0', ← hDq0']; exact ⟨s2, rfl, hS2Len, hS2Bnd, hS2Const, hS2C16, hS2C8, hS2Ch⟩
  rw [hBase0', hDq0']
  rcases hMc1_2 with ⟨bs2, rfl, _, _, hBs2Const, _, _, _⟩
  have hBs2Eq : bs2 = bs := hBs2Const bs rfl; subst bs2
  have hPres2 := symBuf_preserves_outside_pred (by decide) isCbd2LocalWritten16_sound hPres1.1 hLen0' hChunk0' hS2M hW0'
  have hCst2 : cbd2CstInStack s2 := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨idx, hlt, rfl⟩
    change ((cbd2SpillCache.map fun p => lookupNat sb0_0'.cache16 p.1) =
            (cbd2SpillCache.map fun p => some p.2)) at hCst0'
    have hGet := congrArg (fun l => l[idx]?) hCst0'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hGet
    exact (hS2M.get_cache16 hGet).2.2
  have hOutLo : ∀ m : Fin 16, (s2.drop (11984 + 16 * m.val)).take 16 = leBytes128 (hwCbd2OutVec (bs.take 64) m) := by
    intro m
    have hGet := congrArg (fun l => l[m.val]?) hOut0'
    simp only [List.getElem?_map, List.getElem?_range m.isLt,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact m.isLt), List.getElem_finRange,
      Fin.cast_mk, Option.map_some, Option.some.injEq] at hGet
    have hSl := (hS2M.get_cache16 hGet).2.2
    rw [leBytes128_eq_encodeLE] at hSl
    rw [hSl]
    have hEq := hwCbd2PartBVars_eq_hwCbd2OutVec (bs.take 64) m
    rw [word128OfBytesLE_take64 hBsLen (off := 0) (by decide),
        word128OfBytesLE_take64 hBsLen (off := 16) (by decide),
        word128OfBytesLE_take64 hBsLen (off := 32) (by decide),
        word128OfBytesLE_take64 hBsLen (off := 48) (by decide)] at hEq
    exact congrArg leBytes128 hEq
  -- Step 3: CBD2 iter 1 (b229..b234 -> b235)
  let sb0_b : SymBuf :=
    { base := base0, len := 22368, dq := .full,
      chunk16 := some (fun k => AsmCore.word128OfBytesLE s2 (16 * k)),
      cache16 := cbd2SpillCache }
  let sb2_b : SymBuf := { base := base2, len := 8, dq := .full, cache8 := [(0, dstP16Val)] }
  have hMb : SymBufsMatch [sb0_b, sb1, sb2_b] [.init base0 .full s2, .init base1 .full bs, c2_2] :=
    symBufsMatch_cons (symBuf_matches_chunk16_cbd2 (by decide) (by decide) (by decide) hPres2.1 hCst2)
      (symBufsMatch_cons (symBuf_matches_bytes128 hBsLen)
        (symBufsMatch_cons hMc2_2 symBufsMatch_nil))
  have hBb : ∀ j sb, ([sb0_b, sb1, sb2_b] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h
    rcases j with _ | _ | _ | j
    · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h
  refine bufReaches_runBrChain 1 hBb hSym hAlloca
    (rHat_partA_step_256 base0 base1 base2 dstP16Val zetasPtr (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1))
      (fun k => AsmCore.word128OfBytesLE s2 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112) cbd2KActual nttCActual)
    hMb fun m230_1 hM230_1 => ?_
  rcases rHat_partB_step_256 base0 base1 base2 dstP16Val zetasPtr (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1))
      (fun k => AsmCore.word128OfBytesLE s2 (16 * k)) (some bs)
      (AsmCore.word128OfBytesLE bs 0) (AsmCore.word128OfBytesLE bs 16)
      (AsmCore.word128OfBytesLE bs 32) (AsmCore.word128OfBytesLE bs 48)
      (AsmCore.word128OfBytesLE bs 64) (AsmCore.word128OfBytesLE bs 80)
      (AsmCore.word128OfBytesLE bs 96) (AsmCore.word128OfBytesLE bs 112)
      _ _ _ _ _ _ _ _ _ cbd2KActual nttCActual with
    ⟨a234_1, b234_1, senv1', sb0_1', hCh1, hSt1, hCond1, hArgs1, hBase1', hLen1', hDq1', hChunk1', hW1', hCst1', hLoNone, hOut1'⟩
  refine bufReaches_runBrChain 4 hBb hSym hAlloca hCh1 hM230_1 fun m234_1 hM234_1 => ?_
  have hB234_1 := runBrChain_preserves_bases 4 hCh1 hBb
  refine bufReaches_condBr_of_stepMlKemOpsFast hBlk234 rfl hB234_1 hSym hAlloca hSt1
    (by rw [hCond1]; rfl) hM234_1 fun m3 hM3 => ?_
  simp only [Bool.false_eq_true, ↓reduceIte, hArgs1]
  rcases symBufsMatch_cons_elim hM3 with ⟨c0_3, mR3, rfl, hMc0_3, hMR3⟩
  rcases symBufsMatch_cons_elim hMR3 with ⟨c1_3, mR3b, rfl, hMc1_3, hMR3b⟩
  rcases symBufsMatch_cons_elim hMR3b with ⟨c2_3, mN3, rfl, hMc2_3, hMN3⟩
  cases symBufsMatch_nil_elim hMN3
  rcases hMc0_3 with ⟨s3, rfl, hS3Len, hS3Bnd, hS3Const, hS3C16, hS3C8, hS3Ch⟩
  have hS3M : sb0_1'.Matches (.init base0 .full s3) := by
    rw [← hBase1', ← hDq1']; exact ⟨s3, rfl, hS3Len, hS3Bnd, hS3Const, hS3C16, hS3C8, hS3Ch⟩
  rw [hBase1', hDq1']
  rcases hMc1_3 with ⟨bs3, rfl, _, _, hBs3Const, _, _, _⟩
  have hBs3Eq : bs3 = bs := hBs3Const bs rfl; subst bs3
  rcases hMc2_3 with ⟨slot8', rfl, hSl8'Len, _, _, _, _, _⟩
  dsimp only at hSl8'Len ⊢
  have hPres3 := symBuf_preserves_outside_pred (by decide) isCbd2LocalWritten16_sound hPres2.1 hLen1' hChunk1' hS3M hW1'
  have hCst3 : cbd2CstInStack s3 := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨idx, hlt, rfl⟩
    change ((cbd2SpillCache.map fun p => lookupNat sb0_1'.cache16 p.1) =
            (cbd2SpillCache.map fun p => some p.2)) at hCst1'
    have hGet := congrArg (fun l => l[idx]?) hCst1'
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq] at hGet
    exact (hS3M.get_cache16 hGet).2.2
  have hPoly : (s3.drop 11984).take 512 = poly16ToBytes (neonCbd2Poly16 bs) := by
    have hSz : (neonCbd2Poly16 bs).size = 256 := (neonCbd2Poly16_spec hBsLen).1.1
    apply poly16ToBytes_of_slices16 hPres3.1 (by omega) hSz
    intro k
    rw [← hwCbd2Full_eq_polyVec128 bs k]
    by_cases hk : k.val < 16
    · rw [dite_eq_left hk]
      have hMiss := congrArg (fun l => l[k.val]?) hLoNone
      simp only [List.getElem?_map, List.getElem?_range hk, List.getElem?_replicate, hk, ↓reduceIte,
        Option.map_some, Option.some.injEq] at hMiss
      have hK16 : 16 * (749 + k.val) = 11984 + 16 * k.val := by omega
      have hCh := hS3M.get_chunk16 hChunk1' (by rw [hK16]; exact hMiss) (by rw [hLen1']; omega)
      rw [hK16, leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)] at hCh
      exact hCh.trans (hOutLo ⟨k.val, hk⟩)
    · rw [dite_eq_right hk]
      let m : Fin 16 := ⟨k.val - 16, by omega⟩
      have hGet := congrArg (fun l => l[m.val]?) hOut1'
      simp only [List.getElem?_map, List.getElem?_range m.isLt,
        List.getElem?_eq_getElem (by rw [List.length_finRange]; exact m.isLt), List.getElem_finRange,
        Fin.cast_mk, Option.map_some, Option.some.injEq] at hGet
      have hSl := (hS3M.get_cache16 hGet).2.2
      have hOffEq : 11984 + 16 * k.val = 12240 + 16 * m.val := by simp [m]; omega
      rw [hOffEq, hSl, leBytes128_eq_encodeLE]
      have hEq := hwCbd2PartBVars_eq_hwCbd2OutVec (bs.drop 64) m
      rw [word128OfBytesLE_drop64 hBsLen (off := 0) (by decide),
          word128OfBytesLE_drop64 hBsLen (off := 16) (by decide),
          word128OfBytesLE_drop64 hBsLen (off := 32) (by decide),
          word128OfBytesLE_drop64 hBsLen (off := 48) (by decide)] at hEq
      exact congrArg leBytes128 hEq
  have hPresAll : ∀ idx < 22368, ¬ cbd2LocalWritten idx → s3[idx]? = s0[idx]? := by
    intro idx hIdx hNW
    have hNotTmp : ¬ (11984 ≤ idx ∧ idx < 12496) := by unfold cbd2LocalWritten at hNW; omega
    exact (hPres3.2 idx hIdx hNW).trans ((hPres2.2 idx hIdx hNW).trans (hPres1.2 idx hIdx hNotTmp))
  exact hCont s3 slot8' hPres3.1 hSl8'Len hCst3 hPresAll hPoly

/-! ### 4B. Forward NTT Stages 1–5 (`b235..b247 -> b248`) & Stages 6–8 (`b248..b253 -> b228/b254`) -/

private def isNtt1To5Written16 (dstOff off : Nat) : Bool :=
  Nat.beq (off % 16) 0 &&
    ((Nat.ble 1744 off && Nat.blt off 2032) ||
     (Nat.ble dstOff off && Nat.blt off (dstOff + 512)))

private theorem isNtt1To5Written16_sound {dstOff off : Nat} (hDst16 : dstOff % 16 = 0)
    (h : isNtt1To5Written16 dstOff off = true) :
    off % 16 = 0 ∧ ∀ j < 16,
      (1744 ≤ off + j ∧ off + j < 2032) ∨ (dstOff ≤ off + j ∧ off + j < dstOff + 512) := by
  simp only [isNtt1To5Written16, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  refine ⟨h.1, fun j hj => ?_⟩
  rcases h.2 with h1 | h2
  · left; omega
  · right; omega

private def b248SArgs (c : Nat) (inPtrVal dstP16Val : BitVec 64) (ptr zetas x29 dstBase : SymVal)
    (vOff3d0 vQ : BitVec 128) (iNextVal : BitVec 64) (nc : NttC) : List SymVal :=
  [.val (.int .w64 (BitVec.ofNat 64 (4 * c))), .val (.int .w64 inPtrVal), .val (.int .w64 nc.c1),
   .val (.int .w64 dstP16Val), ptr, .ptr 0 11984, zetas,
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), x29,
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15),
   .val (.v128 vOff3d0), .val (.v128 vQ),
   .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
   .val (.int .w64 nc.c19), .val (.int .w64 nc.c20), dstBase, .val (.int .w64 iNextVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def b249SArgs (inPtrVal dstP16Val : BitVec 64) (zetas x29 dstBase : SymVal)
    (vQinv vQ : BitVec 128) (iNextVal : BitVec 64) (nc : NttC) : List SymVal :=
  [.val (.int .w64 inPtrVal), .val (.int .w64 nc.c1), .val (.int .w64 dstP16Val),
   .ptr 0 11984, zetas,
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), x29, .val (.v128 vQinv),
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15), .val (.v128 vQ),
   .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
   .val (.int .w64 nc.c19), .val (.int .w64 nc.c20), dstBase, .val (.int .w64 iNextVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def b250SArgs (c : Nat) (ptr : SymVal) (inPtrVal dstP16Val : BitVec 64) (zetas x29 dstBase : SymVal)
    (vQinv vOff3e0 vQ : BitVec 128) (iNextVal : BitVec 64) (nc : NttC) : List SymVal :=
  [ptr, .val (.int .w64 inPtrVal), .val (.int .w64 nc.c1), .val (.int .w64 dstP16Val),
   .val (.int .w64 (BitVec.ofNat 64 (8 * c))), .ptr 0 11984, zetas,
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), x29, .val (.v128 vQinv),
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15),
   .val (.v128 vOff3e0), .val (.v128 vQ),
   .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
   .val (.int .w64 nc.c19), .val (.int .w64 nc.c20), dstBase, .val (.int .w64 iNextVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def b251SArgs (inPtrVal dstP16Val : BitVec 64) (zetas x29 dstBase : SymVal)
    (iNextVal : BitVec 64) (nc : NttC) : List SymVal :=
  [.val (.int .w64 inPtrVal), .val (.int .w64 nc.c1), .val (.int .w64 dstP16Val),
   .ptr 0 11984, zetas,
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7), x29,
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.int .w64 nc.c15),
   .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
   .val (.int .w64 nc.c19), .val (.int .w64 nc.c20), dstBase, .val (.int .w64 iNextVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def b248Ops : List Op := (d768Blk 248).ops
private def b250Ops : List Op := (d768Blk 250).ops
private def b253Ops : List Op := (d768Blk 253).ops

private def dup16OrLit (x : BitVec 16) : BitVec 128 :=
  if x == 0xff55#16 then 0xff55ff55ff55ff55ff55ff55ff55ff55#128
  else if x == 0x00ca#16 then 0x00ca00ca00ca00ca00ca00ca00ca00ca#128
  else if x == 0x00b6#16 then 0x00b600b600b600b600b600b600b600b6#128
  else if x == 0xff33#16 then 0xff33ff33ff33ff33ff33ff33ff33ff33#128
  else if x == 0xff7e#16 then 0xff7eff7eff7eff7eff7eff7eff7eff7e#128
  else LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 x

private theorem dup16OrLit_eq (x : BitVec 16) :
    dup16OrLit x = LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 x := by
  unfold dup16OrLit
  by_cases h1 : x == 0xff55#16
  · rw [ite_eq_left h1, beq_iff_eq.mp h1]; decide +kernel
  · rw [ite_eq_right h1]
    by_cases h2 : x == 0x00ca#16
    · rw [ite_eq_left h2, beq_iff_eq.mp h2]; decide +kernel
    · rw [ite_eq_right h2]
      by_cases h3 : x == 0x00b6#16
      · rw [ite_eq_left h3, beq_iff_eq.mp h3]; decide +kernel
      · rw [ite_eq_right h3]
        by_cases h4 : x == 0xff33#16
        · rw [ite_eq_left h4, beq_iff_eq.mp h4]; decide +kernel
        · rw [ite_eq_right h4]
          by_cases h5 : x == 0xff7e#16
          · rw [ite_eq_left h5, beq_iff_eq.mp h5]; decide +kernel
          · rw [ite_eq_right h5]

private def hwMontMulTwisted8hLit (d : BitVec 128) (k : Nat) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h d
        (dup16OrLit (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwMontZeta k))) 1)
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h d
          (dup16OrLit (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwMontZetaTw k)))
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)) 1)

private theorem hwMontMulTwisted8hLit_eq (d : BitVec 128) (k : Nat) :
    hwMontMulTwisted8hLit d k =
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwMontMulTwisted8h d k := by
  unfold hwMontMulTwisted8hLit LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwMontMulTwisted8h
  rw [dup16OrLit_eq, dup16OrLit_eq]

private def hwFwdStage4Lit (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  let add := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
  let sub := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
  let m := hwMontMulTwisted8hLit
  LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.mk
    (add (m s.v2 8) s.v0) (add (m s.v3 8) s.v1) (sub s.v0 (m s.v2 8)) (sub s.v1 (m s.v3 8))
    (add (m s.v6 9) s.v4) (add (m s.v7 9) s.v5) (sub s.v4 (m s.v6 9)) (sub s.v5 (m s.v7 9))
    (add (m s.v10 10) s.v8) (add (m s.v11 10) s.v9) (sub s.v8 (m s.v10 10)) (sub s.v9 (m s.v11 10))
    (add (m s.v14 11) s.v12) (add (m s.v15 11) s.v13) (sub s.v12 (m s.v14 11)) (sub s.v13 (m s.v15 11))
    (add (m s.v18 12) s.v16) (add (m s.v19 12) s.v17) (sub s.v16 (m s.v18 12)) (sub s.v17 (m s.v19 12))
    (add (m s.v22 13) s.v20) (add (m s.v23 13) s.v21) (sub s.v20 (m s.v22 13)) (sub s.v21 (m s.v23 13))
    (add (m s.v26 14) s.v24) (add (m s.v27 14) s.v25) (sub s.v24 (m s.v26 14)) (sub s.v25 (m s.v27 14))
    (add (m s.v30 15) s.v28) (add (m s.v31 15) s.v29) (sub s.v28 (m s.v30 15)) (sub s.v29 (m s.v31 15))

private theorem hwFwdStage4Lit_eq (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwFwdStage4Lit s = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage4 s := by
  unfold hwFwdStage4Lit LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage4
  simp only [hwMontMulTwisted8hLit_eq]

private def hwFwdStage5Lit (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  let add := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
  let sub := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
  let m := hwMontMulTwisted8hLit
  LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.mk
    (add (m s.v1 16) s.v0) (sub s.v0 (m s.v1 16)) (add (m s.v3 17) s.v2) (sub s.v2 (m s.v3 17))
    (add (m s.v5 18) s.v4) (sub s.v4 (m s.v5 18)) (add (m s.v7 19) s.v6) (sub s.v6 (m s.v7 19))
    (add (m s.v9 20) s.v8) (sub s.v8 (m s.v9 20)) (add (m s.v11 21) s.v10) (sub s.v10 (m s.v11 21))
    (add (m s.v13 22) s.v12) (sub s.v12 (m s.v13 22)) (add (m s.v15 23) s.v14) (sub s.v14 (m s.v15 23))
    (add (m s.v17 24) s.v16) (sub s.v16 (m s.v17 24)) (add (m s.v19 25) s.v18) (sub s.v18 (m s.v19 25))
    (add (m s.v21 26) s.v20) (sub s.v20 (m s.v21 26)) (add (m s.v23 27) s.v22) (sub s.v22 (m s.v23 27))
    (add (m s.v25 28) s.v24) (sub s.v24 (m s.v25 28)) (add (m s.v27 29) s.v26) (sub s.v26 (m s.v27 29))
    (add (m s.v29 30) s.v28) (sub s.v28 (m s.v29 30)) (add (m s.v31 31) s.v30) (sub s.v30 (m s.v31 31))

private theorem hwFwdStage5Lit_eq (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwFwdStage5Lit s = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage5 s := by
  unfold hwFwdStage5Lit LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage5
  simp only [hwMontMulTwisted8hLit_eq]

private def hwFwdStage3Lit (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  let add := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
  let sub := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h
  let m := hwMontMulTwisted8hLit
  LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.mk
    (add (m s.v4 4) s.v0) (add (m s.v5 4) s.v1) (add (m s.v6 4) s.v2) (add (m s.v7 4) s.v3)
    (sub s.v0 (m s.v4 4)) (sub s.v1 (m s.v5 4)) (sub s.v2 (m s.v6 4)) (sub s.v3 (m s.v7 4))
    (add (m s.v12 5) s.v8) (add (m s.v13 5) s.v9) (add (m s.v14 5) s.v10) (add (m s.v15 5) s.v11)
    (sub s.v8 (m s.v12 5)) (sub s.v9 (m s.v13 5)) (sub s.v10 (m s.v14 5)) (sub s.v11 (m s.v15 5))
    (add (m s.v20 6) s.v16) (add (m s.v21 6) s.v17) (add (m s.v22 6) s.v18) (add (m s.v23 6) s.v19)
    (sub s.v16 (m s.v20 6)) (sub s.v17 (m s.v21 6)) (sub s.v18 (m s.v22 6)) (sub s.v19 (m s.v23 6))
    (add (m s.v28 7) s.v24) (add (m s.v29 7) s.v25) (add (m s.v30 7) s.v26) (add (m s.v31 7) s.v27)
    (sub s.v24 (m s.v28 7)) (sub s.v25 (m s.v29 7)) (sub s.v26 (m s.v30 7)) (sub s.v27 (m s.v31 7))

private theorem hwFwdStage3Lit_eq (s : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    hwFwdStage3Lit s = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 s := by
  unfold hwFwdStage3Lit LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3
  simp only [hwMontMulTwisted8hLit_eq]

private def s3Mix (s2 s3 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  let u := hwFwdStage3Lit s2
  LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.mk
    s3.v0 s3.v1 s3.v2 s3.v3 s3.v4 s3.v5 s3.v6 s3.v7
    s3.v8 s3.v9 s3.v10 s3.v11 s3.v12 s3.v13 s3.v14 s3.v15
    s3.v16 s3.v17 u.v18 u.v19 s3.v20 s3.v21 u.v22 u.v23
    u.v24 u.v25 u.v26 u.v27 u.v28 u.v29 u.v30 u.v31

private theorem s3Mix_eq_hwFwdStage3 (s2 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    s3Mix s2 (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 s2) =
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 s2 := by
  unfold s3Mix
  rw [hwFwdStage3Lit_eq]

private def b241SArgs (inPtrVal dstP16Val zetasPtr x29Val iNextVal : BitVec 64)
    (dstBase : SymVal) (s2 s3 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32)
    (nc : NttC) : List SymVal :=
  let dup := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16
  let sq := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
  let mul := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
  let mt := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwMontMulTwisted8h
  [.val (.int .w64 0#64), .val (.int .w64 inPtrVal), .val (.int .w64 nc.c1),
   .val (.int .w64 dstP16Val), .val (.int .w64 48842#64), .ptr 0 11984,
   .val (.int .w64 zetasPtr),
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7),
   .val (.int .w64 x29Val),
   .val (.v128 s2.v18), .val (.v128 (mt s2.v23 6)),
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.v128 s3.v14), .val (.v128 s3.v4), .val (.v128 s2.v29), .val (.v128 s2.v19),
   .val (.v128 s3.v0), .val (.v128 (sq s3.v2 0xff55ff55ff55ff55ff55ff55ff55ff55#128)),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14),
   .val (.v128 (sq (mul s3.v2 (dup 44629#16)) (dup 3329#16))),
   .val (.int .w64 nc.c15),
   .val (.v128 (mt s2.v22 6)),
   .val (.v128 s3.v11), .val (.v128 s3.v5), .val (.v128 s3.v17), .val (.v128 s2.v31),
   .val (.v128 (dup 3329#16)), .val (.v128 s3.v15), .val (.v128 s3.v6),
   .val (.v128 (sq (mul s3.v3 (dup 44629#16)) (dup 3329#16))),
   .val (.v128 s3.v9), .val (.v128 s3.v8), .val (.v128 (dup 27758#16)), .val (.v128 s3.v7),
   .val (.v128 (sq s3.v3 0xff55ff55ff55ff55ff55ff55ff55ff55#128)),
   .val (.v128 s3.v10), .val (.v128 s3.v1), .val (.v128 s2.v28),
   .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
   .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
   dstBase, .val (.int .w64 iNextVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def b241SpillCache (s2 s3 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    List (Nat × BitVec 128) :=
  [(1824, s2.v30), (1856, s3.v13), (1872, s3.v12), (1888, s3.v21), (1920, s3.v20),
   (1952, s2.v27), (1984, s2.v26), (2000, s2.v24), (2016, s2.v25)]

private def s2Mix (s1 s2 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  let u := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage2 s1
  LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.mk
    s2.v0 s2.v1 s2.v2 s2.v3 s2.v4 s2.v5 s2.v6 u.v7
    s2.v8 s2.v9 s2.v10 s2.v11 s2.v12 s2.v13 s2.v14 u.v15
    u.v16 u.v17 u.v18 u.v19 u.v20 u.v21 u.v22 u.v23
    u.v24 u.v25 u.v26 u.v27 u.v28 u.v29 u.v30 u.v31

private theorem s2Mix_eq (s1 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    s2Mix s1 (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage2 s1) =
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage2 s1 := rfl

private def s3Mix240 (s2 s3 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  let u := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 s2
  LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.mk
    s3.v0 s3.v1 s3.v2 s3.v3 s3.v4 s3.v5 s3.v6 s3.v7
    u.v8 u.v9 u.v10 u.v11 u.v12 u.v13 u.v14 u.v15
    u.v16 u.v17 u.v18 u.v19 u.v20 u.v21 u.v22 u.v23
    u.v24 u.v25 u.v26 u.v27 u.v28 u.v29 u.v30 u.v31

private theorem s3Mix240_eq (s2 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    s3Mix240 s2 (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 s2) =
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 s2 := rfl

private def s4Mix (s2 s3m s4 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32 :=
  let u3 := hwFwdStage3Lit s2
  let s3' := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.mk
    s3m.v0 s3m.v1 s3m.v2 s3m.v3 s3m.v4 s3m.v5 s3m.v6 s3m.v7
    s3m.v8 s3m.v9 s3m.v10 s3m.v11 s3m.v12 s3m.v13 s3m.v14 s3m.v15
    s3m.v16 s3m.v17 s3m.v18 s3m.v19 s3m.v20 s3m.v21 s3m.v22 s3m.v23
    s3m.v24 u3.v25 s3m.v26 s3m.v27 s3m.v28 u3.v29 s3m.v30 s3m.v31
  let u4 := hwFwdStage4Lit s3'
  LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.mk
    s4.v0 s4.v1 s4.v2 s4.v3 s4.v4 s4.v5 s4.v6 s4.v7
    s4.v8 s4.v9 s4.v10 s4.v11 s4.v12 s4.v13 s4.v14 s4.v15
    s4.v16 s4.v17 s4.v18 s4.v19 s4.v20 s4.v21 s4.v22 s4.v23
    s4.v24 u4.v25 u4.v26 u4.v27 u4.v28 u4.v29 u4.v30 u4.v31

private theorem s4Mix_eq (s2 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    s4Mix s2 (hwFwdStage3Lit s2) (hwFwdStage4Lit (hwFwdStage3Lit s2)) =
      hwFwdStage4Lit (hwFwdStage3Lit s2) := rfl

private def b238SArgs (inPtrVal dstP16Val zetasPtr x29Val iVal iNextVal : BitVec 64)
    (s1 s2 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32)
    (nc : NttC) : List SymVal :=
  let dup := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16
  let sq := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
  let mul := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
  let sh1 := fun v => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h v 1
  let mt := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwMontMulTwisted8h
  [.val (.int .w64 0#64), .val (.int .w64 inPtrVal), .val (.int .w64 nc.c1),
   .val (.int .w64 dstP16Val), .val (.int .w64 13525#64), .ptr 0 11984,
   .val (.int .w64 zetasPtr),
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7),
   .val (.int .w64 x29Val),
   .val (.v128 (dup 787#16)), .val (.v128 s1.v7), .val (.v128 s2.v5),
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.v128 s1.v31), .val (.v128 s1.v30), .val (.v128 s1.v28),
   .val (.v128 (sh1 (sq s1.v25 (dup 64019#16)))), .val (.v128 s2.v12),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.v128 s1.v16), .val (.int .w64 nc.c15),
   .val (.v128 (dup 64019#16)),
   .val (.v128 (sh1 (sq (mul s1.v24 (dup 787#16)) (dup 3329#16)))),
   .val (.v128 (sh1 (sq (mul s1.v26 (dup 787#16)) (dup 3329#16)))),
   .val (.v128 s2.v0), .val (.v128 s2.v4), .val (.v128 (dup 3329#16)), .val (.v128 s2.v14),
   .val (.v128 (sh1 (sq s1.v24 (dup 64019#16)))), .val (.v128 (sh1 (sq s1.v26 (dup 64019#16)))),
   .val (.v128 s2.v13), .val (.v128 (sq (mul s1.v27 (dup 787#16)) (dup 3329#16))),
   .val (.v128 s2.v1), .val (.v128 s2.v6), .val (.v128 (mt s1.v15 2)),
   .val (.v128 (sh1 (sq (mul s1.v25 (dup 787#16)) (dup 3329#16)))),
   .val (.v128 (sq s1.v27 (dup 64019#16))), .val (.v128 s2.v3), .val (.v128 s1.v29),
   .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
   .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
   .val (.int .w64 iVal), .val (.int .w64 iNextVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def b238SpillCache (s1 s2 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    List (Nat × BitVec 128) :=
  [(1744, s2.v2), (1760, s1.v7), (1776, s2.v8), (1792, s1.v19), (1808, s2.v9),
   (1824, s1.v20), (1840, s2.v11), (1856, s1.v22), (1872, s1.v21), (1888, s1.v23),
   (1920, s2.v10), (1952, s1.v18), (1984, s1.v17), (2000, s1.v6), (2016, s1.v16)]

private def b240SArgs (inPtrVal dstP16Val zetasPtr x29Val iVal iNextVal : BitVec 64)
    (s2 s3 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32)
    (nc : NttC) : List SymVal :=
  let dup := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16
  let sq := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
  let mul := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
  let sh1 := fun v => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h v 1
  let mt := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwMontMulTwisted8h
  [.val (.int .w64 0#64), .val (.int .w64 inPtrVal), .val (.int .w64 nc.c1),
   .val (.int .w64 dstP16Val), .val (.int .w64 44629#64), .ptr 0 11984,
   .val (.int .w64 zetasPtr),
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7),
   .val (.int .w64 x29Val),
   .val (.v128 (mul s2.v21 (dup 28191#16))),
   .val (.v128 (sq (mul s2.v15 (dup 53134#16)) (dup 3329#16))),
   .val (.v128 (mul s2.v20 (dup 28191#16))),
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.v128 s3.v4), .val (.v128 s2.v29), .val (.v128 s2.v19), .val (.v128 s3.v0), .val (.v128 s3.v2),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14), .val (.v128 (mt s2.v12 5)), .val (.int .w64 nc.c15),
   .val (.v128 (dup 287#16)), .val (.v128 s2.v8), .val (.v128 s2.v17), .val (.v128 s3.v5),
   .val (.v128 s2.v16), .val (.v128 (sq s2.v14 (dup 1422#16))), .val (.v128 (dup 3329#16)),
   .val (.v128 (sh1 (sq s2.v13 (dup 1422#16)))), .val (.v128 s2.v23), .val (.v128 s3.v6),
   .val (.v128 s3.v3), .val (.v128 s2.v21),
   .val (.v128 (sq (mul s2.v14 (dup 53134#16)) (dup 3329#16))),
   .val (.v128 (sh1 (sq (mul s2.v13 (dup 53134#16)) (dup 3329#16)))),
   .val (.v128 (sq s2.v15 (dup 1422#16))), .val (.v128 s2.v22), .val (.v128 s3.v7),
   .val (.v128 (dup 28191#16)), .val (.v128 (sq s2.v20 (dup 287#16))),
   .val (.v128 s3.v1), .val (.v128 s2.v28),
   .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
   .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
   .val (.int .w64 iVal), .val (.int .w64 iNextVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def b240SpillCache (s2 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    List (Nat × BitVec 128) :=
  [(1760, s2.v18), (1792, s2.v31), (1808, s2.v9), (1824, s2.v30), (1840, s2.v11),
   (1920, s2.v10), (1952, s2.v27), (1984, s2.v26), (2000, s2.v24), (2016, s2.v25)]

private def b244SArgs (inPtrVal dstP16Val zetasPtr x29Val iNextVal : BitVec 64)
    (dstBase : SymVal)
    (s2 s3m s4 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32)
    (nc : NttC) : List SymVal :=
  let dup := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16
  let sq := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h
  let mul := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMul8h
  let sh1 := fun v => LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h v 1
  [.val (.int .w64 0#64), .val (.int .w64 inPtrVal), .val (.int .w64 nc.c1),
   .val (.int .w64 dstP16Val), .val (.int .w64 59709#64), .ptr 0 11984,
   .val (.int .w64 zetasPtr),
   .val (.int .w64 nc.c5), .val (.int .w64 nc.c6), .val (.int .w64 nc.c7),
   .val (.int .w64 x29Val),
   .val (.v128 s3m.v28), .val (.v128 (sq s3m.v30 (dup 1468#16))),
   .val (.int .w64 nc.c9), .val (.int .w64 nc.c10), .val (.int .w64 nc.c11), .val (.int .w64 nc.c12),
   .val (.v128 (sh1 (sq s3m.v27 (dup 64062#16)))),
   .val (.int .w64 nc.c13), .val (.int .w64 nc.c14),
   .val (.v128 (hwMontMulTwisted8hLit s3m.v26 14)), .val (.int .w64 nc.c15),
   .val (.v128 (sq s3m.v31 (dup 1468#16))), .val (.v128 (mul s3m.v31 (dup 31164#16))),
   .val (.v128 (sh1 (sq (mul s3m.v27 (dup 54334#16)) (dup 3329#16)))),
   .val (.v128 (dup 3329#16)),
   .val (.v128 s4.v0), .val (.v128 s4.v1), .val (.v128 (mul s3m.v30 (dup 31164#16))),
   .val (.v128 s2.v25), .val (.v128 s4.v17), .val (.v128 s4.v24), .val (.v128 s3m.v24),
   .val (.v128 (hwMontMulTwisted8hLit s2.v29 7)),
   .val (.int .w64 nc.c16), .val (.int .w64 nc.c17), .val (.int .w64 nc.c18),
   .val (.int .w64 nc.c19), .val (.int .w64 nc.c20),
   dstBase, .val (.int .w64 iNextVal),
   .val (.int .w64 nc.c22), .val (.int .w64 nc.c23), .val (.int .w64 nc.c24),
   .val (.int .w64 nc.c25), .val (.int .w64 nc.c26)]

private def isNttSpillOnlyWritten16 (off : Nat) : Bool :=
  Nat.beq (off % 16) 0 && Nat.ble 1744 off && Nat.blt off 2032

private theorem isNttSpillOnlyWritten16_sound {off : Nat} (h : isNttSpillOnlyWritten16 off = true) :
    off % 16 = 0 ∧ ∀ j < 16, 1744 ≤ off + j ∧ off + j < 2032 := by
  simp only [isNttSpillOnlyWritten16, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1.1, fun j hj => by omega⟩

private theorem b235_237_step
    (base0 inPtrVal dstP16Val zetasPtr x29Val iVal iNextVal : BitVec 64) (f0 : Nat → BitVec 128) :
    let sb0 : SymBuf := { base := base0, len := 22368, dq := .full, chunk16 := some f0 }
    let sargs := b235SArgs (.val (.int .w64 inPtrVal)) (.val (.int .w64 dstP16Val))
      (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val)) iVal iNextVal nttCActual
    let s0 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.ofFn (fun j => f0 (749 + j.val))
    let s1 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage1 s0
    let s2 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage2 s1
    ∃ sb0',
      runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 3 235 sargs [sb0] =
        some (238, b238SArgs inPtrVal dstP16Val zetasPtr x29Val iVal iNextVal s1 s2 nttCActual, [sb0']) ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isNttSpillOnlyWritten16 p.1) = true ∧
      ((b238SpillCache s1 s2).map fun p => lookupNat sb0'.cache16 p.1) =
        ((b238SpillCache s1 s2).map fun p => some p.2) := by
  intro sb0 sargs s0 s1 s2
  have hFE : ∃ sb0',
      runBrChainFE emptySymMap allocaMap0 3 235 sargs [sb0] =
        some (238, b238SArgs inPtrVal dstP16Val zetasPtr x29Val iVal iNextVal s1 s2 nttCActual, [sb0']) ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isNttSpillOnlyWritten16 p.1) = true ∧
      ((b238SpillCache s1 s2).map fun p => lookupNat sb0'.cache16 p.1) =
        ((b238SpillCache s1 s2).map fun p => some p.2) := by
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl
  rcases hFE with ⟨sb0', hCh, hRest⟩
  exact ⟨sb0', runBrChainFE_sound hCh, hRest⟩

private theorem b238_239_step
    (base0 inPtrVal dstP16Val zetasPtr x29Val iVal iNextVal : BitVec 64) (f0 : Nat → BitVec 128)
    (s1 s2 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    let sb0 : SymBuf :=
      { base := base0, len := 22368, dq := .full, chunk16 := some f0, cache16 := b238SpillCache s1 s2 }
    let sargs := b238SArgs inPtrVal dstP16Val zetasPtr x29Val iVal iNextVal s1 s2 nttCActual
    let s2m := s2Mix s1 s2
    let s3 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 s2m
    ∃ sb0',
      runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 2 238 sargs [sb0] =
        some (240, b240SArgs inPtrVal dstP16Val zetasPtr x29Val iVal iNextVal s2m s3 nttCActual, [sb0']) ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isNttSpillOnlyWritten16 p.1) = true ∧
      ((b240SpillCache s2m).map fun p => lookupNat sb0'.cache16 p.1) =
        ((b240SpillCache s2m).map fun p => some p.2) := by
  intro sb0 sargs s2m s3
  rw [runBrChain_eq_FE]
  refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem b240_step (i : Fin 3)
    (base0 inPtrVal dstP16Val zetasPtr x29Val : BitVec 64) (f0 : Nat → BitVec 128)
    (s2 s3 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    let sb0 : SymBuf :=
      { base := base0, len := 22368, dq := .full, chunk16 := some f0, cache16 := b240SpillCache s2 }
    let sargs := b240SArgs inPtrVal dstP16Val zetasPtr x29Val
      (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) s2 s3 nttCActual
    let s3' := s3Mix240 s2 s3
    ∃ sb0',
      runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 1 240 sargs [sb0] =
        some (241,
          b241SArgs inPtrVal dstP16Val zetasPtr x29Val (BitVec.ofNat 64 (i.val + 1))
            (.ptr 0 (19296 + 512 * i.val)) s2 s3' nttCActual,
          [sb0']) ∧
      sb0'.base = base0 ∧ sb0'.len = 22368 ∧ sb0'.dq = .full ∧ sb0'.chunk16 = some f0 ∧
      (sb0'.cache16.all fun p => isNtt1To5Written16 (19296 + 512 * i.val) p.1) = true ∧
      ((b241SpillCache s2 s3').map fun p => lookupNat sb0'.cache16 p.1) =
        ((b241SpillCache s2 s3').map fun p => some p.2) ∧
      lookupNat sb0'.cache16 (19296 + 512 * i.val + 256) = some s3'.v16 ∧
      lookupNat sb0'.cache16 (19296 + 512 * i.val + 272) = some s3'.v17 := by
  revert i; apply fin3_ind <;> (
    intro sb0 sargs s3'
    rw [runBrChain_eq_FE]
    refine ⟨_, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
    simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl)

private theorem b241_243_step
    (base0 base2 inPtrVal dstP16Val zetasPtr x29Val iNextVal : BitVec 64)
    (f0 f2 : Nat → BitVec 128) (vOff3d0 : BitVec 128)
    (s2 s3 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    let sb0 : SymBuf :=
      { base := base0, len := 19296, dq := .full, chunk16 := some f0,
        cache16 := (592, vOff3d0) :: b241SpillCache s2 s3 }
    let sb2 : SymBuf :=
      { base := base2, len := 512, dq := .full, chunk16 := some f2,
        cache16 := [(256, s3.v16), (272, s3.v17)] }
    let sargs := b241SArgs inPtrVal dstP16Val zetasPtr x29Val iNextVal (.ptr 1 0) s2 s3 nttCActual
    let s3m := s3Mix s2 s3
    let s4 := hwFwdStage4Lit s3m
    ∃ sb2',
      runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 3 241 sargs [sb0, sb2] =
        some (244, b244SArgs inPtrVal dstP16Val zetasPtr x29Val iNextVal (.ptr 1 0) s2 s3m s4 nttCActual,
          [sb0, sb2']) ∧
      sb2'.base = base2 ∧ sb2'.len = 512 ∧ sb2'.dq = .full ∧
      ((List.finRange 24).map fun k => lookupNat sb2'.cache16 (16 * k.val)) =
        ((List.finRange 24).map fun k => some (s4.get ⟨k.val, by omega⟩)) := by
  intro sb0 sb2 sargs s3m s4
  exact exists_chain_sb2_of_proj rfl

private theorem b244_247_step
    (base0 base2 inPtrVal dstP16Val zetasPtr x29Val iNextVal : BitVec 64)
    (f0 f2 : Nat → BitVec 128) (vOff3d0 : BitVec 128)
    (s2 s3m s4 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32) :
    let sb0 : SymBuf :=
      { base := base0, len := 19296, dq := .full, chunk16 := some f0, cache16 := [(592, vOff3d0)] }
    let sb2 : SymBuf :=
      { base := base2, len := 512, dq := .full, chunk16 := some f2,
        cache16 := (List.finRange 24).map fun k => (16 * k.val, s4.get ⟨k.val, by omega⟩) }
    let sargs := b244SArgs inPtrVal dstP16Val zetasPtr x29Val iNextVal (.ptr 1 0) s2 s3m s4 nttCActual
    let outVecs := (hwFwdStage5Lit (s4Mix s2 s3m s4)).get
    ∃ sb2',
      runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 4 244 sargs [sb0, sb2] =
        some (248,
          b248SArgs 0 inPtrVal dstP16Val (.val (.int .w64 (0#64 ||| dstP16Val)))
            (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val)) (.ptr 1 0)
            vOff3d0 (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
            iNextVal nttCActual,
          [sb0, sb2']) ∧
      sb2'.base = base2 ∧ sb2'.len = 512 ∧ sb2'.dq = .full ∧
      ((List.finRange 32).map fun k => lookupNat sb2'.cache16 (16 * k.val)) =
        ((List.finRange 32).map fun k => some (outVecs k)) := by
  intro sb0 sb2 sargs outVecs
  exact exists_chain_sb2_of_proj rfl

private theorem bvInsertBits_64_64_or_self (a b : BitVec 128) :
    bvInsertBits 64 64 (a ||| a) b =
      LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64 a 1
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64 b 0) := by
  rw [BitVec.or_self]
  unfold LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdIns64
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane64
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack2x64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bvInsertBits_getLsbD 64 64 a b hi, BitVec.getLsbD_append]
  by_cases h64 : i < 64
  · simp [h64, show ¬ (64 ≤ i ∧ i < 64 + 64) by omega]
  · simp [h64, show 64 ≤ i ∧ i < 64 + 64 by omega, show i - 64 < 64 by omega]

private theorem hwZetaTblFwd4_eq_sym (c : Fin 16) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      (match Val.decodeLE .w32 ((zetasAtom.bytes.drop (64 + 4 * c.val)).take 4) with
       | .int .w32 v => v.zeroExtend 128
       | _ => 0#128)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0) =
    hwZetaTblFwd4 c.val := by
  fin_cases c <;> decide +kernel

private theorem hwZetaTblFwd2_eq_sym (c : Fin 16) :
    LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      (match Val.decodeLE .w64 ((zetasAtom.bytes.drop (128 + 8 * c.val)).take 8) with
       | .int .w64 v => v.zeroExtend 128
       | _ => 0#128)
      (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0) =
    hwZetaTblFwd2 c.val := by
  fin_cases c <;> decide +kernel

private def hwFwdLayer4PairSym (vLo vHi zTbl : BitVec 128) : BitVec 128 × BitVec 128 :=
  let a := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip1_2d vLo vHi
  let b := LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d vLo vHi
  let t := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwMontMulFwd8h b zTbl
  let a' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h t a
  let b' := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSub8h a t
  (bvInsertBits 64 64 (a' ||| a') b',
   LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase.simdZip2_2d a' b')

private theorem hwFwdLayer4PairSym_eq (vLo vHi zTbl : BitVec 128) :
    hwFwdLayer4PairSym vLo vHi zTbl = hwFwdLayer4Pair vLo vHi zTbl := by
  unfold hwFwdLayer4PairSym hwFwdLayer4Pair
  dsimp only
  rw [bvInsertBits_64_64_or_self]

private def isPair32Written16 (c off : Nat) : Bool :=
  Nat.beq off (32 * c) || Nat.beq off (32 * c + 16)

private theorem isPair32Written16_sound {c off : Nat} (h : isPair32Written16 c off = true) :
    off % 16 = 0 ∧ ∀ j < 16, 32 * c ≤ off + j ∧ off + j < 32 * c + 32 := by
  simp only [isPair32Written16, Bool.or_eq_true, Nat.beq_eq] at h
  rcases h with rfl | rfl <;> exact ⟨by omega, fun j hj => by omega⟩

private theorem fin16_ind {P : Fin 16 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7)
    (h8 : P 8) (h9 : P 9) (h10 : P 10) (h11 : P 11) (h12 : P 12) (h13 : P 13) (h14 : P 14) (h15 : P 15)
    (c : Fin 16) : P c := by
  rcases c with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | _ + 16, h => exact absurd h (by omega)

private theorem b248_step (c : Fin 16)
    (base0 zetasPtr base2 inPtrVal dstP16Val x29Val iNextVal : BitVec 64)
    (f0 f2 : Nat → BitVec 128) (dqZ : Dfrac) :
    let sb0 : SymBuf := { base := base0, len := 19296, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
    let sb2 : SymBuf := { base := base2, len := 512, dq := .full, chunk16 := some f2 }
    let vOff3d0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0
    let vQ := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16
    let vQinv := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16
    let sargs := b248SArgs c.val inPtrVal dstP16Val (.ptr 2 (16 + 32 * c.val)) (.ptr 1 0)
      (.val (.int .w64 x29Val)) (.ptr 2 0) vOff3d0 vQ iNextVal nttCActual
    let zTbl := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      (match Val.decodeLE .w32 ((zetasAtom.bytes.drop (64 + 4 * c.val)).take 4) with
       | .int .w32 v => v.zeroExtend 128 | _ => 0#128) vOff3d0
    let pair := hwFwdLayer4PairSym (f2 (2 * c.val)) (f2 (2 * c.val + 1)) zTbl
    ∃ senv' sb2',
      stepMlKemOpsFast emptySymMap allocaMap0 b248Ops sargs.reverse [sb0, sb1, sb2] =
        some (senv', [sb0, sb1, sb2']) ∧
      symEnvGet senv' 0 = .val (.bool (decide (c.val < 15))) ∧
      [29, 73, 72, 71, 1, 69, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59,
       58, 57, 56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43].map (symEnvGet senv') =
        b248SArgs (c.val + 1) inPtrVal dstP16Val (.ptr 2 (16 + 32 * (c.val + 1))) (.ptr 1 0)
          (.val (.int .w64 x29Val)) (.ptr 2 0) vOff3d0 vQ iNextVal nttCActual ∧
      [73, 72, 71, 69, 68, 67, 66, 65, 64, 35, 63, 62, 61, 60, 59, 58,
       57, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43].map (symEnvGet senv') =
        b249SArgs inPtrVal dstP16Val (.ptr 1 0) (.val (.int .w64 x29Val)) (.ptr 2 0)
          vQinv vQ iNextVal nttCActual ∧
      sb2'.base = base2 ∧ sb2'.len = 512 ∧ sb2'.dq = .full ∧ sb2'.chunk16 = some f2 ∧
      (sb2'.cache16.all fun p => isPair32Written16 c.val p.1) = true ∧
      lookupNat sb2'.cache16 (32 * c.val) = some pair.1 ∧
      lookupNat sb2'.cache16 (32 * c.val + 16) = some pair.2 := by
  revert c; apply fin16_ind <;> (
    intro sb0 sb1 sb2 vOff3d0 vQ vQinv sargs zTbl pair
    exact exists_fe_sb2_of_proj2 rfl)

private theorem b249_step
    (base0 zetasPtr base2 inPtrVal dstP16Val x29Val iNextVal : BitVec 64)
    (f0 f2 : Nat → BitVec 128) (dqZ : Dfrac) :
    let sb0 : SymBuf := { base := base0, len := 19296, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
    let sb2 : SymBuf := { base := base2, len := 512, dq := .full, chunk16 := some f2 }
    let vQ := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16
    let vQinv := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16
    let sargs := b249SArgs inPtrVal dstP16Val (.ptr 1 0) (.val (.int .w64 x29Val)) (.ptr 2 0)
      vQinv vQ iNextVal nttCActual
    runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 1 249 sargs [sb0, sb1, sb2] =
      some (250,
        b250SArgs 0 (.val (.int .w64 (0#64 ||| dstP16Val))) inPtrVal dstP16Val
          (.ptr 1 0) (.val (.int .w64 x29Val)) (.ptr 2 0) vQinv (f0 36) vQ iNextVal nttCActual,
        [sb0, sb1, sb2]) :=
  runBrChainFE_sound rfl

private theorem b250_step (c : Fin 16)
    (base0 zetasPtr base2 inPtrVal dstP16Val x29Val iNextVal : BitVec 64)
    (f0 f2 : Nat → BitVec 128) (dqZ : Dfrac) :
    let sb0 : SymBuf := { base := base0, len := 19296, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
    let sb2 : SymBuf := { base := base2, len := 512, dq := .full, chunk16 := some f2 }
    let vOff3e0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0
    let vQ := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16
    let vQinv := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16
    let sargs := b250SArgs c.val (.ptr 2 (16 + 32 * c.val)) inPtrVal dstP16Val (.ptr 1 0)
      (.val (.int .w64 x29Val)) (.ptr 2 0) vQinv vOff3e0 vQ iNextVal nttCActual
    let zTbl := LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdTbl16b
      (match Val.decodeLE .w64 ((zetasAtom.bytes.drop (128 + 8 * c.val)).take 8) with
       | .int .w64 v => v.zeroExtend 128 | _ => 0#128) vOff3e0
    let pair := hwFwdLayer2Pair (f2 (2 * c.val)) (f2 (2 * c.val + 1)) zTbl
    ∃ senv' sb2',
      stepMlKemOpsFast emptySymMap allocaMap0 b250Ops sargs.reverse [sb0, sb1, sb2] =
        some (senv', [sb0, sb1, sb2']) ∧
      symEnvGet senv' 0 = .val (.bool (decide (c.val < 15))) ∧
      [1, 72, 71, 70, 28, 68, 67, 66, 65, 64, 63, 62, 61, 60, 59, 58, 57,
       56, 55, 54, 53, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41].map (symEnvGet senv') =
        b250SArgs (c.val + 1) (.ptr 2 (16 + 32 * (c.val + 1))) inPtrVal dstP16Val (.ptr 1 0)
          (.val (.int .w64 x29Val)) (.ptr 2 0) vQinv vOff3e0 vQ iNextVal nttCActual ∧
      [72, 71, 70, 68, 67, 66, 65, 64, 63, 61, 60, 59, 58, 57,
       56, 55, 52, 51, 50, 49, 48, 47, 46, 45, 44, 43, 42, 41].map (symEnvGet senv') =
        b251SArgs inPtrVal dstP16Val (.ptr 1 0) (.val (.int .w64 x29Val)) (.ptr 2 0) iNextVal nttCActual ∧
      sb2'.base = base2 ∧ sb2'.len = 512 ∧ sb2'.dq = .full ∧ sb2'.chunk16 = some f2 ∧
      (sb2'.cache16.all fun p => isPair32Written16 c.val p.1) = true ∧
      lookupNat sb2'.cache16 (32 * c.val) = some pair.1 ∧
      lookupNat sb2'.cache16 (32 * c.val + 16) = some pair.2 := by
  revert c; apply fin16_ind <;> (
    intro sb0 sb1 sb2 vOff3e0 vQ vQinv sargs zTbl pair
    exact exists_fe_sb2_of_proj2 rfl)

private def hwBarrett8hLit (v : BitVec 128) : BitVec 128 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdMla8h v
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSshr8h
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdAdd8h
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps.simdSqdmulh8h v
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 20159#16))
        0x04000400040004000400040004000400#128) 11)
    0xf2fff2fff2fff2fff2fff2fff2fff2ff#128

private theorem hwBarrett8hLit_eq (v : BitVec 128) :
    hwBarrett8hLit v = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwBarrett8h v := by
  unfold hwBarrett8hLit LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwBarrett8h
  rw [show LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 1024#16 =
        0x04000400040004000400040004000400#128 by decide +kernel,
      show LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 0xf2ff#16 =
        0xf2fff2fff2fff2fff2fff2fff2fff2ff#128 by decide +kernel]

private theorem b251_253_step
    (base0 zetasPtr base2 inPtrVal dstP16Val x29Val iNextVal : BitVec 64)
    (f0 f2 : Nat → BitVec 128) (dqZ : Dfrac) :
    let sb0 : SymBuf := { base := base0, len := 19296, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
    let sb2 : SymBuf := { base := base2, len := 512, dq := .full, chunk16 := some f2 }
    let sargs := b251SArgs inPtrVal dstP16Val (.ptr 1 0) (.val (.int .w64 x29Val)) (.ptr 2 0)
      iNextVal nttCActual
    ∃ a253 b253 senv' sb2',
      runBrChain mlkemV5Decaps768_l1 emptySymMap allocaMap0 2 251 sargs [sb0, sb1, sb2] =
        some (253, a253, b253) ∧
      stepMlKemOpsFast emptySymMap allocaMap0 b253Ops a253.reverse b253 =
        some (senv', [sb0, sb1, sb2']) ∧
      symEnvGet senv' 0 = .val (.bool (!((iNextVal - 3#64) == 0#64))) ∧
      [102, 101, 100, 99, 98, 97, 96, 95, 94, 90, 89, 88, 87, 85, 84, 81,
       67, 66, 65, 64, 63, 1, 60, 59, 58, 57, 56].map (symEnvGet senv') =
        b228SArgs (.val (.int .w64 (inPtrVal + 128#64))) (.val (.int .w64 (dstP16Val + 512#64)))
          (.ptr 1 0) (.val (.int .w64 x29Val)) (0#64 ||| iNextVal) nttCActual ∧
      [98, 94].map (symEnvGet senv') = [.ptr 1 0, .val (.int .w64 x29Val)] ∧
      sb2'.base = base2 ∧ sb2'.len = 512 ∧ sb2'.dq = .full ∧
      ((List.finRange 32).map fun k => lookupNat sb2'.cache16 (16 * k.val)) =
        ((List.finRange 32).map fun k => some (hwBarrett8hLit (f2 k.val))) := by
  intro sb0 sb1 sb2 sargs
  exact exists_chain_fe_sb2_of_proj rfl

/-! ### 4C. Forward NTT Composition (`b235..b253 -> b228/b254`) & `rHat_iter_wp` -/

private theorem leBytes128_inj {x y : BitVec 128} (h : leBytes128 x = leBytes128 y) : x = y := by
  have hEnc : Val.encodeLE .w128 (.v128 x) = Val.encodeLE .w128 (.v128 y) := by
    rw [leBytes128_eq_encodeLE, leBytes128_eq_encodeLE, h]
  have hDec := congrArg (Val.decodeLE .w128) hEnc
  rw [Val.decodeLE_encodeLE .w128 rfl, Val.decodeLE_encodeLE .w128 rfl] at hDec
  cases hDec; rfl

private theorem word128OfBytesLE_eq_of_slice16 {s : List (BitVec 8)} {off : Nat} {v : BitVec 128}
    (hBnd : off + 16 ≤ s.length) (hSl : (s.drop off).take 16 = leBytes128 v) :
    AsmCore.word128OfBytesLE s off = v :=
  leBytes128_inj ((leBytes128_word128OfBytesLE hBnd).trans hSl)

private theorem word128OfBytesLE_poly16ToBytes {s : List (BitVec 8)} {off : Nat} {p : Poly16}
    (hLen : off + 512 ≤ s.length) (hp : p.size = 256)
    (hPoly : (s.drop off).take 512 = poly16ToBytes p) (k : Fin 32) :
    AsmCore.word128OfBytesLE s (off + 16 * k.val) =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p k := by
  apply word128OfBytesLE_eq_of_slice16 (by omega)
  have hSl : (s.drop (off + 16 * k.val)).take 16 = ((poly16ToBytes p).drop (16 * k.val)).take 16 := by
    rw [← hPoly, List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
  have hP : poly16ToBytes p =
      vec32ToBytes (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p) := by
    have h1 := poly16ToBytes_bytesToPoly16
      (vec32ToBytes_length (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p))
    rw [bytesToPoly16_vec32ToBytes,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.vec128ToPoly16_polyVec128 hp] at h1
    exact h1.symm
  rw [hSl, hP, vec32ToBytes_slice16]

private theorem symBuf_chunk16_eq_of_matches {L : Nat} {base : BitVec 64} {dq : Dfrac}
    {s s' : List (BitVec 8)} {cache : List (Nat × BitVec 128)}
    (hL16 : L % 16 = 0) (hLen : s.length = L)
    (hCache : ∀ p ∈ cache, p.1 % 16 = 0 ∧ p.1 + 16 ≤ L ∧ (s.drop p.1).take 16 = leBytes128 p.2)
    (hM : ({ base := base, len := L, dq := dq,
             chunk16 := some (fun k => AsmCore.word128OfBytesLE s (16 * k)),
             cache16 := cache } : SymBuf).Matches (.init base dq s')) :
    s' = s := by
  have hLen' : s'.length = L := by rcases hM with ⟨_, hEq, hL, _⟩; cases hEq; exact hL
  apply List.ext_getElem?
  intro idx
  by_cases hIdx : idx < L
  · let k := idx / 16
    let r := idx % 16
    have hk : 16 * k + 16 ≤ L := by omega
    have hr : r < 16 := by omega
    have hChunkEq : (s'.drop (16 * k)).take 16 = (s.drop (16 * k)).take 16 := by
      cases hLk : lookupNat cache (16 * k) with
      | none =>
        have h1 := hM.get_chunk16 rfl hLk hk
        rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)] at h1
        exact h1
      | some v =>
        have h1 := (hM.get_cache16 hLk).2.2
        have hMem : (16 * k, v) ∈ cache := by
          have hAux : ∀ l : List (Nat × BitVec 128), lookupNat l (16 * k) = some v → (16 * k, v) ∈ l := by
            intro l; induction l with
            | nil => intro h; cases h
            | cons hd tl ih =>
              intro h; simp only [lookupNat] at h
              by_cases hEq : Nat.beq hd.1 (16 * k) = true
              · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
                have hK := Nat.beq_eq.mp hEq
                cases hd; simp only at hK; subst hK; subst h; exact List.mem_cons_self
              · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
                exact List.mem_cons_of_mem _ (ih h)
          exact hAux cache hLk
        rw [h1, leBytes128_eq_encodeLE, (hCache _ hMem).2.2]
    have hG := congrArg (fun l : List (BitVec 8) => l[r]?) hChunkEq
    simp only [List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop] at hG
    have hIdxEq : 16 * k + r = idx := by simp [k, r]; omega
    rw [hIdxEq] at hG; exact hG
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

private theorem hwStage8Barrett_get (v : Fin 32 → BitVec 128) (k : Fin 32) :
    (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwStage8Barrett
      (LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.ofFn v)).get k =
      LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.hwBarrett8h (v k) := by
  fin_cases k <;> rfl

private theorem hwFwdStages1To5Vecs_eq_lit (inVecs : Fin 32 → BitVec 128)
    (s0 s1 s2 s3 s3m s4 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32)
    (hs0 : s0 = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.ofFn inVecs)
    (hs1 : s1 = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage1 s0)
    (hs2 : s2 = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage2 s1)
    (hs3 : s3 = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 s2)
    (hs3m : s3m = s3Mix s2 s3)
    (hs4 : s4 = hwFwdStage4Lit s3m) :
    (hwFwdStage5Lit (s4Mix s2 s3m s4)).get = hwFwdStages1To5Vecs inVecs := by
  subst hs0; subst hs1; subst hs2; subst hs3; subst hs3m; subst hs4
  rw [s3Mix_eq_hwFwdStage3, ← hwFwdStage3Lit_eq, s4Mix_eq, hwFwdStage5Lit_eq, hwFwdStage4Lit_eq, hwFwdStage3Lit_eq]
  rfl

private theorem b248_loop_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base0 zetasPtr base2 inPtrVal dstP16Val x29Val iNextVal : BitVec 64}
    {dqZ : Dfrac} {sLo : List (BitVec 8)}
    (v5 : Fin 32 → BitVec 128)
    (hAb0 : ab 0 = base0) (hLoLen : sLo.length = 19296)
    (rem c : Nat) (hSum : c + rem = 15) :
    ∀ dst : List (BitVec 8),
      dst.length = 512 →
      (∀ (k : Nat) (hk : k < c),
        let pr := hwFwdLayer4Pair (v5 ⟨2 * k, by omega⟩) (v5 ⟨2 * k + 1, by omega⟩) (hwZetaTblFwd4 k)
        (dst.drop (32 * k)).take 16 = leBytes128 pr.1 ∧
        (dst.drop (32 * k + 16)).take 16 = leBytes128 pr.2) →
      (∀ (k : Nat) (hk : c ≤ k ∧ k < 16),
        (dst.drop (32 * k)).take 16 = leBytes128 (v5 ⟨2 * k, by omega⟩) ∧
        (dst.drop (32 * k + 16)).take 16 = leBytes128 (v5 ⟨2 * k + 1, by omega⟩)) →
      (∀ dst' : List (BitVec 8),
        dst'.length = 512 →
        (∀ (k : Nat) (hk : k < 16),
          let pr := hwFwdLayer4Pair (v5 ⟨2 * k, by omega⟩) (v5 ⟨2 * k + 1, by omega⟩) (hwZetaTblFwd4 k)
          (dst'.drop (32 * k)).take 16 = leBytes128 pr.1 ∧
          (dst'.drop (32 * k + 16)).take 16 = leBytes128 pr.2) →
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 249
          ((b249SArgs inPtrVal dstP16Val (.ptr 1 0) (.val (.int .w64 x29Val)) (.ptr 2 0)
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)
            (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
            iNextVal nttCActual).map
            (SymVal.eval (fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64)))
          rs [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst'] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 248
        ((b248SArgs c inPtrVal dstP16Val (.ptr 2 (16 + 32 * c)) (.ptr 1 0)
          (.val (.int .w64 x29Val)) (.ptr 2 0)
          (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
          iNextVal nttCActual).map
          (SymVal.eval (fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64)))
        rs [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst] arm64BufRawSem := by
  induction rem generalizing c with
  | zero =>
    intro dst hDstLen hDone hTodo hCont
    have hc : c = 15 := by omega
    subst hc
    let bases : Nat → BitVec 64 := fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64
    have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
    have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
    have hBlk248 : mlkemV5Decaps768_l1.blocks[248]? = some (d768Blk 248) := d768Blk_lookup (by decide)
    let f0 := fun k => AsmCore.word128OfBytesLE sLo (16 * k)
    let f2 := fun k => AsmCore.word128OfBytesLE dst (16 * k)
    let sb0 : SymBuf := { base := base0, len := 19296, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
    let sb2 : SymBuf := { base := base2, len := 512, dq := .full, chunk16 := some f2 }
    have hM : SymBufsMatch [sb0, sb1, sb2]
        [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst] :=
      symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hLoLen)
        (symBufsMatch_cons (symBuf_matches_const (by decide) (by decide))
          (symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hDstLen) symBufsMatch_nil))
    have hB : ∀ j sb, ([sb0, sb1, sb2] : List SymBuf)[j]? = some sb → sb.base = bases j := by
      intro j sb h; rcases j with _ | _ | _ | j; · cases h; rfl
      · cases h; rfl
      · cases h; rfl
      · cases h
    rcases b248_step ⟨15, by decide⟩ base0 zetasPtr base2 inPtrVal dstP16Val x29Val iNextVal f0 f2 dqZ with
      ⟨senv', sb2', hStep, hCond, _, hArgs249, hBase2', hLen2', hDq2', hChunk2', hWr2', hOutLo, hOutHi⟩
    refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases) (cond := false) hBlk248 rfl hB hSym hAlloca hStep
      (by rw [hCond]; rfl) hM fun m' hM' => ?_
    simp only [hArgs249]
    rcases symBufsMatch_cons_elim hM' with ⟨c0', m1', rfl, hC0', hM1'⟩
    rcases symBufsMatch_cons_elim hM1' with ⟨c1', m2', rfl, hC1', hM2'⟩
    rcases symBufsMatch_cons_elim hM2' with ⟨c2', m3', rfl, hC2', hM3'⟩
    have hm3 := symBufsMatch_nil_elim hM3'; subst hm3
    rcases hC0' with ⟨sLo', rfl, hC0'rest⟩
    have hLoEq : sLo' = sLo := symBuf_chunk16_eq_of_matches (by decide) hLoLen (fun _ h => by cases h) ⟨sLo', rfl, hC0'rest⟩
    subst sLo'
    rcases hC1' with ⟨zBytes', rfl, hC1'rest⟩
    have hZEq : zBytes' = zetasAtom.bytes := SymBuf.Matches.get_constBytes ⟨zBytes', rfl, hC1'rest⟩ rfl
    subst zBytes'
    rcases hC2' with ⟨dst', rfl, hC2'rest⟩
    have hDst'M : sb2'.Matches (.init base2 .full dst') := by
      rw [← hBase2', ← hDq2']; exact ⟨dst', rfl, hC2'rest⟩
    have hDst'Pres : dst'.length = 512 ∧
        ∀ idx < 512, ¬ (32 * 15 ≤ idx ∧ idx < 32 * 15 + 32) → dst'[idx]? = dst[idx]? :=
      symBuf_preserves_outside_pred (by decide) isPair32Written16_sound hDstLen hLen2' hChunk2' hDst'M hWr2'
    have hSl15 := hTodo 15 ⟨by omega, by omega⟩
    have hf2Lo : f2 (2 * 15) = v5 ⟨2 * 15, by omega⟩ := word128OfBytesLE_eq_of_slice16 (by omega) hSl15.1
    have hf2Hi : f2 (2 * 15 + 1) = v5 ⟨2 * 15 + 1, by omega⟩ := word128OfBytesLE_eq_of_slice16 (by omega) hSl15.2
    have hZ15 := hwZetaTblFwd4_eq_sym ⟨15, by decide⟩
    have hAllDone : ∀ (k : Nat) (hk : k < 16),
        let pr := hwFwdLayer4Pair (v5 ⟨2 * k, by omega⟩) (v5 ⟨2 * k + 1, by omega⟩) (hwZetaTblFwd4 k)
        (dst'.drop (32 * k)).take 16 = leBytes128 pr.1 ∧
        (dst'.drop (32 * k + 16)).take 16 = leBytes128 pr.2 := by
      intro k hk
      by_cases h15 : k < 15
      · have hEqLo : (dst'.drop (32 * k)).take 16 = (dst.drop (32 * k)).take 16 := by
          apply List.ext_getElem?; intro j; by_cases hj : j < 16
          · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
            exact hDst'Pres.2 (32 * k + j) (by omega) (by omega)
          · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
                List.getElem?_eq_none (by simp [hDstLen]; omega)]
        have hEqHi : (dst'.drop (32 * k + 16)).take 16 = (dst.drop (32 * k + 16)).take 16 := by
          apply List.ext_getElem?; intro j; by_cases hj : j < 16
          · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
            exact hDst'Pres.2 (32 * k + 16 + j) (by omega) (by omega)
          · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
                List.getElem?_eq_none (by simp [hDstLen]; omega)]
        rw [hEqLo, hEqHi]; exact hDone k h15
      · have hk15 : k = 15 := by omega
        subst hk15
        have hLo := (hDst'M.get_cache16 hOutLo).2.2
        have hHi := (hDst'M.get_cache16 hOutHi).2.2
        rw [leBytes128_eq_encodeLE, hf2Lo, hf2Hi, hZ15, hwFwdLayer4PairSym_eq] at hLo hHi
        exact ⟨hLo, hHi⟩
    rw [hBase2', hDq2']
    exact hCont dst' hDst'Pres.1 hAllDone
  | succ rem' ih =>
    intro dst hDstLen hDone hTodo hCont
    let bases : Nat → BitVec 64 := fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64
    have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
    have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
    have hBlk248 : mlkemV5Decaps768_l1.blocks[248]? = some (d768Blk 248) := d768Blk_lookup (by decide)
    let f0 := fun k => AsmCore.word128OfBytesLE sLo (16 * k)
    let f2 := fun k => AsmCore.word128OfBytesLE dst (16 * k)
    let sb0 : SymBuf := { base := base0, len := 19296, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
    let sb2 : SymBuf := { base := base2, len := 512, dq := .full, chunk16 := some f2 }
    have hM : SymBufsMatch [sb0, sb1, sb2]
        [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst] :=
      symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hLoLen)
        (symBufsMatch_cons (symBuf_matches_const (by decide) (by decide))
          (symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hDstLen) symBufsMatch_nil))
    have hB : ∀ j sb, ([sb0, sb1, sb2] : List SymBuf)[j]? = some sb → sb.base = bases j := by
      intro j sb h; rcases j with _ | _ | _ | j; · cases h; rfl
      · cases h; rfl
      · cases h; rfl
      · cases h
    have hcLt15 : c < 15 := by omega
    rcases b248_step ⟨c, by omega⟩ base0 zetasPtr base2 inPtrVal dstP16Val x29Val iNextVal f0 f2 dqZ with
      ⟨senv', sb2', hStep, hCond, hArgs248, _, hBase2', hLen2', hDq2', hChunk2', hWr2', hOutLo, hOutHi⟩
    refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases) (cond := true) hBlk248 rfl hB hSym hAlloca hStep
      (by rw [hCond]; simp [SymVal.eval, hcLt15]) hM fun m' hM' => ?_
    simp only [ite_true, hArgs248]
    rcases symBufsMatch_cons_elim hM' with ⟨c0', m1', rfl, hC0', hM1'⟩
    rcases symBufsMatch_cons_elim hM1' with ⟨c1', m2', rfl, hC1', hM2'⟩
    rcases symBufsMatch_cons_elim hM2' with ⟨c2', m3', rfl, hC2', hM3'⟩
    have hm3 := symBufsMatch_nil_elim hM3'; subst hm3
    rcases hC0' with ⟨sLo', rfl, hC0'rest⟩
    have hLoEq : sLo' = sLo := symBuf_chunk16_eq_of_matches (by decide) hLoLen (fun _ h => by cases h) ⟨sLo', rfl, hC0'rest⟩
    subst sLo'
    rcases hC1' with ⟨zBytes', rfl, hC1'rest⟩
    have hZEq : zBytes' = zetasAtom.bytes := SymBuf.Matches.get_constBytes ⟨zBytes', rfl, hC1'rest⟩ rfl
    subst zBytes'
    rcases hC2' with ⟨dst', rfl, hC2'rest⟩
    have hDst'M : sb2'.Matches (.init base2 .full dst') := by
      rw [← hBase2', ← hDq2']; exact ⟨dst', rfl, hC2'rest⟩
    have hDst'Pres : dst'.length = 512 ∧
        ∀ idx < 512, ¬ (32 * c ≤ idx ∧ idx < 32 * c + 32) → dst'[idx]? = dst[idx]? :=
      symBuf_preserves_outside_pred (by decide) isPair32Written16_sound hDstLen hLen2' hChunk2' hDst'M hWr2'
    have hSlC := hTodo c ⟨le_refl c, by omega⟩
    have hf2Lo : f2 (2 * c) = v5 ⟨2 * c, by omega⟩ :=
      word128OfBytesLE_eq_of_slice16 (by omega) (by rw [show 16 * (2 * c) = 32 * c by omega]; exact hSlC.1)
    have hf2Hi : f2 (2 * c + 1) = v5 ⟨2 * c + 1, by omega⟩ :=
      word128OfBytesLE_eq_of_slice16 (by omega) (by rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega]; exact hSlC.2)
    have hZC := hwZetaTblFwd4_eq_sym ⟨c, by omega⟩
    have hDone' : ∀ (k : Nat) (hk : k < c + 1),
        let pr := hwFwdLayer4Pair (v5 ⟨2 * k, by omega⟩) (v5 ⟨2 * k + 1, by omega⟩) (hwZetaTblFwd4 k)
        (dst'.drop (32 * k)).take 16 = leBytes128 pr.1 ∧
        (dst'.drop (32 * k + 16)).take 16 = leBytes128 pr.2 := by
      intro k hk
      by_cases hkc : k < c
      · have hEqLo : (dst'.drop (32 * k)).take 16 = (dst.drop (32 * k)).take 16 := by
          apply List.ext_getElem?; intro j; by_cases hj : j < 16
          · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
            exact hDst'Pres.2 (32 * k + j) (by omega) (by omega)
          · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
                List.getElem?_eq_none (by simp [hDstLen]; omega)]
        have hEqHi : (dst'.drop (32 * k + 16)).take 16 = (dst.drop (32 * k + 16)).take 16 := by
          apply List.ext_getElem?; intro j; by_cases hj : j < 16
          · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
            exact hDst'Pres.2 (32 * k + 16 + j) (by omega) (by omega)
          · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
                List.getElem?_eq_none (by simp [hDstLen]; omega)]
        rw [hEqLo, hEqHi]; exact hDone k hkc
      · have hkeq : k = c := by omega
        subst hkeq
        have hLo := (hDst'M.get_cache16 hOutLo).2.2
        have hHi := (hDst'M.get_cache16 hOutHi).2.2
        rw [leBytes128_eq_encodeLE, hf2Lo, hf2Hi, hZC, hwFwdLayer4PairSym_eq] at hLo hHi
        exact ⟨hLo, hHi⟩
    have hTodo' : ∀ (k : Nat) (hk : c + 1 ≤ k ∧ k < 16),
        (dst'.drop (32 * k)).take 16 = leBytes128 (v5 ⟨2 * k, by omega⟩) ∧
        (dst'.drop (32 * k + 16)).take 16 = leBytes128 (v5 ⟨2 * k + 1, by omega⟩) := by
      intro k hk
      have hEqLo : (dst'.drop (32 * k)).take 16 = (dst.drop (32 * k)).take 16 := by
        apply List.ext_getElem?; intro j; by_cases hj : j < 16
        · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
          exact hDst'Pres.2 (32 * k + j) (by omega) (by omega)
        · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
              List.getElem?_eq_none (by simp [hDstLen]; omega)]
      have hEqHi : (dst'.drop (32 * k + 16)).take 16 = (dst.drop (32 * k + 16)).take 16 := by
        apply List.ext_getElem?; intro j; by_cases hj : j < 16
        · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
          exact hDst'Pres.2 (32 * k + 16 + j) (by omega) (by omega)
        · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
              List.getElem?_eq_none (by simp [hDstLen]; omega)]
      rw [hEqLo, hEqHi]; exact hTodo k ⟨by omega, hk.2⟩
    rw [hBase2', hDq2']
    exact ih (c + 1) (by omega) dst' hDst'Pres.1 hDone' hTodo' hCont

private theorem b250_loop_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base0 zetasPtr base2 inPtrVal dstP16Val x29Val iNextVal : BitVec 64}
    {dqZ : Dfrac} {sLo : List (BitVec 8)}
    (v6 : Fin 32 → BitVec 128)
    (hAb0 : ab 0 = base0) (hLoLen : sLo.length = 19296)
    (rem c : Nat) (hSum : c + rem = 15) :
    ∀ dst : List (BitVec 8),
      dst.length = 512 →
      (∀ (k : Nat) (hk : k < c),
        let pr := hwFwdLayer2Pair (v6 ⟨2 * k, by omega⟩) (v6 ⟨2 * k + 1, by omega⟩) (hwZetaTblFwd2 k)
        (dst.drop (32 * k)).take 16 = leBytes128 pr.1 ∧
        (dst.drop (32 * k + 16)).take 16 = leBytes128 pr.2) →
      (∀ (k : Nat) (hk : c ≤ k ∧ k < 16),
        (dst.drop (32 * k)).take 16 = leBytes128 (v6 ⟨2 * k, by omega⟩) ∧
        (dst.drop (32 * k + 16)).take 16 = leBytes128 (v6 ⟨2 * k + 1, by omega⟩)) →
      (∀ dst' : List (BitVec 8),
        dst'.length = 512 →
        (∀ (k : Nat) (hk : k < 16),
          let pr := hwFwdLayer2Pair (v6 ⟨2 * k, by omega⟩) (v6 ⟨2 * k + 1, by omega⟩) (hwZetaTblFwd2 k)
          (dst'.drop (32 * k)).take 16 = leBytes128 pr.1 ∧
          (dst'.drop (32 * k + 16)).take 16 = leBytes128 pr.2) →
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 251
          ((b251SArgs inPtrVal dstP16Val (.ptr 1 0) (.val (.int .w64 x29Val)) (.ptr 2 0)
            iNextVal nttCActual).map
            (SymVal.eval (fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64)))
          rs [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst'] arm64BufRawSem) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 250
        ((b250SArgs c (.ptr 2 (16 + 32 * c)) inPtrVal dstP16Val (.ptr 1 0)
          (.val (.int .w64 x29Val)) (.ptr 2 0)
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)
          (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
          iNextVal nttCActual).map
          (SymVal.eval (fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64)))
        rs [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst] arm64BufRawSem := by
  induction rem generalizing c with
  | zero =>
    intro dst hDstLen hDone hTodo hCont
    have hc : c = 15 := by omega
    subst hc
    let bases : Nat → BitVec 64 := fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64
    have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
    have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
    have hBlk250 : mlkemV5Decaps768_l1.blocks[250]? = some (d768Blk 250) := d768Blk_lookup (by decide)
    let f0 := fun k => AsmCore.word128OfBytesLE sLo (16 * k)
    let f2 := fun k => AsmCore.word128OfBytesLE dst (16 * k)
    let sb0 : SymBuf := { base := base0, len := 19296, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
    let sb2 : SymBuf := { base := base2, len := 512, dq := .full, chunk16 := some f2 }
    have hM : SymBufsMatch [sb0, sb1, sb2]
        [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst] :=
      symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hLoLen)
        (symBufsMatch_cons (symBuf_matches_const (by decide) (by decide))
          (symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hDstLen) symBufsMatch_nil))
    have hB : ∀ j sb, ([sb0, sb1, sb2] : List SymBuf)[j]? = some sb → sb.base = bases j := by
      intro j sb h; rcases j with _ | _ | _ | j; · cases h; rfl
      · cases h; rfl
      · cases h; rfl
      · cases h
    rcases b250_step ⟨15, by decide⟩ base0 zetasPtr base2 inPtrVal dstP16Val x29Val iNextVal f0 f2 dqZ with
      ⟨senv', sb2', hStep, hCond, _, hArgs251, hBase2', hLen2', hDq2', hChunk2', hWr2', hOutLo, hOutHi⟩
    refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases) (cond := false) hBlk250 rfl hB hSym hAlloca hStep
      (by rw [hCond]; rfl) hM fun m' hM' => ?_
    simp only [hArgs251]
    rcases symBufsMatch_cons_elim hM' with ⟨c0', m1', rfl, hC0', hM1'⟩
    rcases symBufsMatch_cons_elim hM1' with ⟨c1', m2', rfl, hC1', hM2'⟩
    rcases symBufsMatch_cons_elim hM2' with ⟨c2', m3', rfl, hC2', hM3'⟩
    have hm3 := symBufsMatch_nil_elim hM3'; subst hm3
    rcases hC0' with ⟨sLo', rfl, hC0'rest⟩
    have hLoEq : sLo' = sLo := symBuf_chunk16_eq_of_matches (by decide) hLoLen (fun _ h => by cases h) ⟨sLo', rfl, hC0'rest⟩
    subst sLo'
    rcases hC1' with ⟨zBytes', rfl, hC1'rest⟩
    have hZEq : zBytes' = zetasAtom.bytes := SymBuf.Matches.get_constBytes ⟨zBytes', rfl, hC1'rest⟩ rfl
    subst zBytes'
    rcases hC2' with ⟨dst', rfl, hC2'rest⟩
    have hDst'M : sb2'.Matches (.init base2 .full dst') := by
      rw [← hBase2', ← hDq2']; exact ⟨dst', rfl, hC2'rest⟩
    have hDst'Pres : dst'.length = 512 ∧
        ∀ idx < 512, ¬ (32 * 15 ≤ idx ∧ idx < 32 * 15 + 32) → dst'[idx]? = dst[idx]? :=
      symBuf_preserves_outside_pred (by decide) isPair32Written16_sound hDstLen hLen2' hChunk2' hDst'M hWr2'
    have hSl15 := hTodo 15 ⟨by omega, by omega⟩
    have hf2Lo : f2 (2 * 15) = v6 ⟨2 * 15, by omega⟩ := word128OfBytesLE_eq_of_slice16 (by omega) hSl15.1
    have hf2Hi : f2 (2 * 15 + 1) = v6 ⟨2 * 15 + 1, by omega⟩ := word128OfBytesLE_eq_of_slice16 (by omega) hSl15.2
    have hZ15 := hwZetaTblFwd2_eq_sym ⟨15, by decide⟩
    have hAllDone : ∀ (k : Nat) (hk : k < 16),
        let pr := hwFwdLayer2Pair (v6 ⟨2 * k, by omega⟩) (v6 ⟨2 * k + 1, by omega⟩) (hwZetaTblFwd2 k)
        (dst'.drop (32 * k)).take 16 = leBytes128 pr.1 ∧
        (dst'.drop (32 * k + 16)).take 16 = leBytes128 pr.2 := by
      intro k hk
      by_cases h15 : k < 15
      · have hEqLo : (dst'.drop (32 * k)).take 16 = (dst.drop (32 * k)).take 16 := by
          apply List.ext_getElem?; intro j; by_cases hj : j < 16
          · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
            exact hDst'Pres.2 (32 * k + j) (by omega) (by omega)
          · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
                List.getElem?_eq_none (by simp [hDstLen]; omega)]
        have hEqHi : (dst'.drop (32 * k + 16)).take 16 = (dst.drop (32 * k + 16)).take 16 := by
          apply List.ext_getElem?; intro j; by_cases hj : j < 16
          · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
            exact hDst'Pres.2 (32 * k + 16 + j) (by omega) (by omega)
          · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
                List.getElem?_eq_none (by simp [hDstLen]; omega)]
        rw [hEqLo, hEqHi]; exact hDone k h15
      · have hk15 : k = 15 := by omega
        subst hk15
        have hLo := (hDst'M.get_cache16 hOutLo).2.2
        have hHi := (hDst'M.get_cache16 hOutHi).2.2
        rw [leBytes128_eq_encodeLE, hf2Lo, hf2Hi, hZ15] at hLo hHi
        exact ⟨hLo, hHi⟩
    rw [hBase2', hDq2']
    exact hCont dst' hDst'Pres.1 hAllDone
  | succ rem' ih =>
    intro dst hDstLen hDone hTodo hCont
    let bases : Nat → BitVec 64 := fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64
    have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
      intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
    have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
    have hBlk250 : mlkemV5Decaps768_l1.blocks[250]? = some (d768Blk 250) := d768Blk_lookup (by decide)
    let f0 := fun k => AsmCore.word128OfBytesLE sLo (16 * k)
    let f2 := fun k => AsmCore.word128OfBytesLE dst (16 * k)
    let sb0 : SymBuf := { base := base0, len := 19296, dq := .full, chunk16 := some f0 }
    let sb1 : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
    let sb2 : SymBuf := { base := base2, len := 512, dq := .full, chunk16 := some f2 }
    have hM : SymBufsMatch [sb0, sb1, sb2]
        [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst] :=
      symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hLoLen)
        (symBufsMatch_cons (symBuf_matches_const (by decide) (by decide))
          (symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hDstLen) symBufsMatch_nil))
    have hB : ∀ j sb, ([sb0, sb1, sb2] : List SymBuf)[j]? = some sb → sb.base = bases j := by
      intro j sb h; rcases j with _ | _ | _ | j; · cases h; rfl
      · cases h; rfl
      · cases h; rfl
      · cases h
    have hcLt15 : c < 15 := by omega
    rcases b250_step ⟨c, by omega⟩ base0 zetasPtr base2 inPtrVal dstP16Val x29Val iNextVal f0 f2 dqZ with
      ⟨senv', sb2', hStep, hCond, hArgs250, _, hBase2', hLen2', hDq2', hChunk2', hWr2', hOutLo, hOutHi⟩
    refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases) (cond := true) hBlk250 rfl hB hSym hAlloca hStep
      (by rw [hCond]; simp [SymVal.eval, hcLt15]) hM fun m' hM' => ?_
    simp only [ite_true, hArgs250]
    rcases symBufsMatch_cons_elim hM' with ⟨c0', m1', rfl, hC0', hM1'⟩
    rcases symBufsMatch_cons_elim hM1' with ⟨c1', m2', rfl, hC1', hM2'⟩
    rcases symBufsMatch_cons_elim hM2' with ⟨c2', m3', rfl, hC2', hM3'⟩
    have hm3 := symBufsMatch_nil_elim hM3'; subst hm3
    rcases hC0' with ⟨sLo', rfl, hC0'rest⟩
    have hLoEq : sLo' = sLo := symBuf_chunk16_eq_of_matches (by decide) hLoLen (fun _ h => by cases h) ⟨sLo', rfl, hC0'rest⟩
    subst sLo'
    rcases hC1' with ⟨zBytes', rfl, hC1'rest⟩
    have hZEq : zBytes' = zetasAtom.bytes := SymBuf.Matches.get_constBytes ⟨zBytes', rfl, hC1'rest⟩ rfl
    subst zBytes'
    rcases hC2' with ⟨dst', rfl, hC2'rest⟩
    have hDst'M : sb2'.Matches (.init base2 .full dst') := by
      rw [← hBase2', ← hDq2']; exact ⟨dst', rfl, hC2'rest⟩
    have hDst'Pres : dst'.length = 512 ∧
        ∀ idx < 512, ¬ (32 * c ≤ idx ∧ idx < 32 * c + 32) → dst'[idx]? = dst[idx]? :=
      symBuf_preserves_outside_pred (by decide) isPair32Written16_sound hDstLen hLen2' hChunk2' hDst'M hWr2'
    have hSlC := hTodo c ⟨le_refl c, by omega⟩
    have hf2Lo : f2 (2 * c) = v6 ⟨2 * c, by omega⟩ :=
      word128OfBytesLE_eq_of_slice16 (by omega) (by rw [show 16 * (2 * c) = 32 * c by omega]; exact hSlC.1)
    have hf2Hi : f2 (2 * c + 1) = v6 ⟨2 * c + 1, by omega⟩ :=
      word128OfBytesLE_eq_of_slice16 (by omega) (by rw [show 16 * (2 * c + 1) = 32 * c + 16 by omega]; exact hSlC.2)
    have hZC := hwZetaTblFwd2_eq_sym ⟨c, by omega⟩
    have hDone' : ∀ (k : Nat) (hk : k < c + 1),
        let pr := hwFwdLayer2Pair (v6 ⟨2 * k, by omega⟩) (v6 ⟨2 * k + 1, by omega⟩) (hwZetaTblFwd2 k)
        (dst'.drop (32 * k)).take 16 = leBytes128 pr.1 ∧
        (dst'.drop (32 * k + 16)).take 16 = leBytes128 pr.2 := by
      intro k hk
      by_cases hkc : k < c
      · have hEqLo : (dst'.drop (32 * k)).take 16 = (dst.drop (32 * k)).take 16 := by
          apply List.ext_getElem?; intro j; by_cases hj : j < 16
          · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
            exact hDst'Pres.2 (32 * k + j) (by omega) (by omega)
          · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
                List.getElem?_eq_none (by simp [hDstLen]; omega)]
        have hEqHi : (dst'.drop (32 * k + 16)).take 16 = (dst.drop (32 * k + 16)).take 16 := by
          apply List.ext_getElem?; intro j; by_cases hj : j < 16
          · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
            exact hDst'Pres.2 (32 * k + 16 + j) (by omega) (by omega)
          · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
                List.getElem?_eq_none (by simp [hDstLen]; omega)]
        rw [hEqLo, hEqHi]; exact hDone k hkc
      · have hkeq : k = c := by omega
        subst hkeq
        have hLo := (hDst'M.get_cache16 hOutLo).2.2
        have hHi := (hDst'M.get_cache16 hOutHi).2.2
        rw [leBytes128_eq_encodeLE, hf2Lo, hf2Hi, hZC] at hLo hHi
        exact ⟨hLo, hHi⟩
    have hTodo' : ∀ (k : Nat) (hk : c + 1 ≤ k ∧ k < 16),
        (dst'.drop (32 * k)).take 16 = leBytes128 (v6 ⟨2 * k, by omega⟩) ∧
        (dst'.drop (32 * k + 16)).take 16 = leBytes128 (v6 ⟨2 * k + 1, by omega⟩) := by
      intro k hk
      have hEqLo : (dst'.drop (32 * k)).take 16 = (dst.drop (32 * k)).take 16 := by
        apply List.ext_getElem?; intro j; by_cases hj : j < 16
        · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
          exact hDst'Pres.2 (32 * k + j) (by omega) (by omega)
        · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
              List.getElem?_eq_none (by simp [hDstLen]; omega)]
      have hEqHi : (dst'.drop (32 * k + 16)).take 16 = (dst.drop (32 * k + 16)).take 16 := by
        apply List.ext_getElem?; intro j; by_cases hj : j < 16
        · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
          exact hDst'Pres.2 (32 * k + 16 + j) (by omega) (by omega)
        · rw [List.getElem?_eq_none (by simp [hDst'Pres.1]; omega),
              List.getElem?_eq_none (by simp [hDstLen]; omega)]
      rw [hEqLo, hEqHi]; exact hTodo k ⟨by omega, hk.2⟩
    rw [hBase2', hDq2']
    exact ih (c + 1) (by omega) dst' hDst'Pres.1 hDone' hTodo' hCont

private theorem symBuf_matches_chunk16_cache {L : Nat} {base : BitVec 64} {s : List (BitVec 8)}
    {cache : List (Nat × BitVec 128)} (hBnd : L ≤ 2 ^ 64) (hLen : s.length = L)
    (hCache : ∀ p ∈ cache, p.1 % 16 = 0 ∧ p.1 + 16 ≤ L ∧ (s.drop p.1).take 16 = leBytes128 p.2) :
    ({ base := base, len := L, dq := .full,
       chunk16 := some (fun k => AsmCore.word128OfBytesLE s (16 * k)),
       cache16 := cache } : SymBuf).Matches (.init base .full s) := by
  refine ⟨s, rfl, hLen, by omega, ?_, ?_, ?_, ?_⟩
  · intro _ h; cases h
  · intro off v hLk
    have hMem : (off, v) ∈ cache := by
      have hAux : ∀ l : List (Nat × BitVec 128), lookupNat l off = some v → (off, v) ∈ l := by
        intro l; induction l with
        | nil => intro h; cases h
        | cons hd tl ih =>
          intro h; simp only [lookupNat] at h
          by_cases hEq : Nat.beq hd.1 off = true
          · simp only [hEq, ↓reduceIte, Option.some.injEq] at h
            have hK := Nat.beq_eq.mp hEq
            cases hd; simp only at hK; subst hK; subst h; exact List.mem_cons_self
          · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
            exact List.mem_cons_of_mem _ (ih h)
      exact hAux cache hLk
    rcases hCache _ hMem with ⟨hMod, hLe, hSl⟩
    exact ⟨hMod, by omega, by rw [leBytes128_eq_encodeLE]; exact hSl⟩
  · intro _ _ h; cases h
  · intro f k hf _ hk
    cases hf; dsimp only at hk
    rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)]

private theorem rHat_b235_240_bufReaches (i : Fin 3)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base0 inPtrVal dstP16Val zetasPtr x29Val : BitVec 64} {s0 : List (BitVec 8)} {p0 : Poly16}
    (hAb0 : ab 0 = base0) (hLen0 : s0.length = 22368) (hp0 : p0.size = 256)
    (hPoly0 : (s0.drop 11984).take 512 = poly16ToBytes p0)
    (hCont :
      let sv0 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.ofFn
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0)
      let sv1 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage1 sv0
      let sv2 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage2 sv1
      let sv3 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 sv2
      ∀ s3 : List (BitVec 8),
        s3.length = 22368 →
        (∀ idx < 22368, ¬ (1744 ≤ idx ∧ idx < 2032) →
          ¬ (19296 + 512 * i.val ≤ idx ∧ idx < 19296 + 512 * i.val + 512) →
          s3[idx]? = s0[idx]?) →
        (∀ p ∈ b241SpillCache sv2 sv3, (s3.drop p.1).take 16 = leBytes128 p.2) →
        (s3.drop (19296 + 512 * i.val + 256)).take 16 = leBytes128 sv3.v16 →
        (s3.drop (19296 + 512 * i.val + 272)).take 16 = leBytes128 sv3.v17 →
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 241
          ((b241SArgs inPtrVal dstP16Val zetasPtr x29Val (BitVec.ofNat 64 (i.val + 1))
            (.ptr 0 (19296 + 512 * i.val)) sv2 sv3 nttCActual).map
            (SymVal.eval (fun j => match j with | 0 => base0 | _ => 0#64)))
          rs [.init base0 .full s3] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 235
      ((b235SArgs (.val (.int .w64 inPtrVal)) (.val (.int .w64 dstP16Val))
        (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val))
        (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) nttCActual).map
        (SymVal.eval (fun j => match j with | 0 => base0 | _ => 0#64)))
      rs [.init base0 .full s0] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun j => match j with | 0 => base0 | _ => 0#64
  have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  let f0 := fun k => AsmCore.word128OfBytesLE s0 (16 * k)
  have hInVec : (fun j : Fin 32 => f0 (749 + j.val)) =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0 := by
    funext j
    have hOff : 16 * (749 + j.val) = 11984 + 16 * j.val := by omega
    dsimp only [f0]; rw [hOff]
    exact word128OfBytesLE_poly16ToBytes (by omega) hp0 hPoly0 j
  let sv0 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.ofFn
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0)
  let sv1 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage1 sv0
  let sv2 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage2 sv1
  let sv3 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 sv2
  -- Step 1: b235..b237 -> b238
  let sb0_0 : SymBuf := { base := base0, len := 22368, dq := .full, chunk16 := some f0 }
  have hM0 : SymBufsMatch [sb0_0] [.init base0 .full s0] :=
    symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hLen0) symBufsMatch_nil
  have hB0 : ∀ j sb, ([sb0_0] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h; rcases j with _ | j; · cases h; rfl
    · cases h
  rcases b235_237_step base0 inPtrVal dstP16Val zetasPtr x29Val (BitVec.ofNat 64 i.val)
      (BitVec.ofNat 64 (i.val + 1)) f0 with
    ⟨sb0_1, hCh1, hBase1, hLen1, hDq1, hChunk1, hWr1, hSp1⟩
  rw [hInVec] at hCh1 hSp1
  refine bufReaches_runBrChain (bases := bases) 3 hB0 hSym hAlloca hCh1 hM0 fun m1 hM1 => ?_
  rcases symBufsMatch_cons_elim hM1 with ⟨c1, m1t, rfl, hC1, hM1t⟩
  have hm1t := symBufsMatch_nil_elim hM1t; subst hm1t
  rcases hC1 with ⟨s1, rfl, hC1rest⟩
  have hS1M : sb0_1.Matches (.init base0 .full s1) := by
    rw [← hBase1, ← hDq1]; exact ⟨s1, rfl, hC1rest⟩
  have hPres1 : s1.length = 22368 ∧ ∀ idx < 22368, ¬ (1744 ≤ idx ∧ idx < 2032) → s1[idx]? = s0[idx]? :=
    symBuf_preserves_outside_pred (by decide) isNttSpillOnlyWritten16_sound hLen0 hLen1 hChunk1 hS1M hWr1
  have hCache1 : ∀ p ∈ b238SpillCache sv1 sv2, p.1 % 16 = 0 ∧ p.1 + 16 ≤ 22368 ∧ (s1.drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
    change ((b238SpillCache sv1 sv2).map fun p => lookupNat sb0_1.cache16 p.1) =
           ((b238SpillCache sv1 sv2).map fun p => some p.2) at hSp1
    have hGet := congrArg (fun l => l[k]?) hSp1
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at hGet
    have hLk := hS1M.get_cache16 hGet
    exact ⟨hLk.1, by omega, hLk.2.2⟩
  -- Step 2: b238..b239 -> b240
  let f1 := fun k => AsmCore.word128OfBytesLE s1 (16 * k)
  let sb0_2init : SymBuf :=
    { base := base0, len := 22368, dq := .full, chunk16 := some f1, cache16 := b238SpillCache sv1 sv2 }
  have hM1b : SymBufsMatch [sb0_2init] [.init base0 .full s1] :=
    symBufsMatch_cons (symBuf_matches_chunk16_cache (by decide) hPres1.1 hCache1) symBufsMatch_nil
  have hB1b : ∀ j sb, ([sb0_2init] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h; rcases j with _ | j; · cases h; rfl
    · cases h
  rcases b238_239_step base0 inPtrVal dstP16Val zetasPtr x29Val (BitVec.ofNat 64 i.val)
      (BitVec.ofNat 64 (i.val + 1)) f1 sv1 sv2 with
    ⟨sb0_2, hCh2, hBase2, hLen2, hDq2, hChunk2, hWr2, hSp2⟩
  have hS2mEq : s2Mix sv1 sv2 = sv2 := s2Mix_eq sv1
  rw [hS2mEq] at hCh2 hSp2
  rw [hBase1, hDq1]
  refine bufReaches_runBrChain (bases := bases) 2 hB1b hSym hAlloca hCh2 hM1b fun m2 hM2 => ?_
  rcases symBufsMatch_cons_elim hM2 with ⟨c2, m2t, rfl, hC2, hM2t⟩
  have hm2t := symBufsMatch_nil_elim hM2t; subst hm2t
  rcases hC2 with ⟨s2, rfl, hC2rest⟩
  have hS2M : sb0_2.Matches (.init base0 .full s2) := by
    rw [← hBase2, ← hDq2]; exact ⟨s2, rfl, hC2rest⟩
  have hPres2 : s2.length = 22368 ∧ ∀ idx < 22368, ¬ (1744 ≤ idx ∧ idx < 2032) → s2[idx]? = s1[idx]? :=
    symBuf_preserves_outside_pred (by decide) isNttSpillOnlyWritten16_sound hPres1.1 hLen2 hChunk2 hS2M hWr2
  have hCache2 : ∀ p ∈ b240SpillCache sv2, p.1 % 16 = 0 ∧ p.1 + 16 ≤ 22368 ∧ (s2.drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
    have hGet := congrArg (fun l => l[k]?) hSp2
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at hGet
    have hLk := hS2M.get_cache16 hGet
    exact ⟨hLk.1, by omega, hLk.2.2⟩
  -- Step 3: b240 -> b241
  let f2 := fun k => AsmCore.word128OfBytesLE s2 (16 * k)
  let sb0_3init : SymBuf :=
    { base := base0, len := 22368, dq := .full, chunk16 := some f2, cache16 := b240SpillCache sv2 }
  have hM2b : SymBufsMatch [sb0_3init] [.init base0 .full s2] :=
    symBufsMatch_cons (symBuf_matches_chunk16_cache (by decide) hPres2.1 hCache2) symBufsMatch_nil
  have hB2b : ∀ j sb, ([sb0_3init] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h; rcases j with _ | j; · cases h; rfl
    · cases h
  rcases b240_step i base0 inPtrVal dstP16Val zetasPtr x29Val f2 sv2 sv3 with
    ⟨sb0_3, hCh3, hBase3, hLen3, hDq3, hChunk3, hWr3, hSp3, hDst256, hDst272⟩
  have hS3mEq : s3Mix240 sv2 sv3 = sv3 := s3Mix240_eq sv2
  rw [hS3mEq] at hCh3 hSp3 hDst256 hDst272
  rw [hBase2, hDq2]
  refine bufReaches_runBrChain (bases := bases) 1 hB2b hSym hAlloca hCh3 hM2b fun m3 hM3 => ?_
  rcases symBufsMatch_cons_elim hM3 with ⟨c3, m3t, rfl, hC3, hM3t⟩
  have hm3t := symBufsMatch_nil_elim hM3t; subst hm3t
  rcases hC3 with ⟨s3, rfl, hC3rest⟩
  have hS3M : sb0_3.Matches (.init base0 .full s3) := by
    rw [← hBase3, ← hDq3]; exact ⟨s3, rfl, hC3rest⟩
  have hPres3 : s3.length = 22368 ∧
      ∀ idx < 22368,
        ¬ ((1744 ≤ idx ∧ idx < 2032) ∨ (19296 + 512 * i.val ≤ idx ∧ idx < 19296 + 512 * i.val + 512)) →
        s3[idx]? = s2[idx]? :=
    symBuf_preserves_outside_pred (by decide) (isNtt1To5Written16_sound (by omega)) hPres2.1 hLen3 hChunk3 hS3M hWr3
  have hSp3Out : ∀ p ∈ b241SpillCache sv2 sv3, (s3.drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp
    rcases List.getElem_of_mem hp with ⟨k, hk, rfl⟩
    have hGet := congrArg (fun l => l[k]?) hSp3
    simp only [List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.some.injEq] at hGet
    exact (hS3M.get_cache16 hGet).2.2
  have hV16 : (s3.drop (19296 + 512 * i.val + 256)).take 16 = leBytes128 sv3.v16 :=
    (hS3M.get_cache16 hDst256).2.2
  have hV17 : (s3.drop (19296 + 512 * i.val + 272)).take 16 = leBytes128 sv3.v17 :=
    (hS3M.get_cache16 hDst272).2.2
  have hPresAll : ∀ idx < 22368, ¬ (1744 ≤ idx ∧ idx < 2032) →
      ¬ (19296 + 512 * i.val ≤ idx ∧ idx < 19296 + 512 * i.val + 512) →
      s3[idx]? = s0[idx]? := by
    intro idx hIdx hNotSp hNotDst
    exact (hPres3.2 idx hIdx (fun h => h.elim hNotSp hNotDst)).trans
      ((hPres2.2 idx hIdx hNotSp).trans (hPres1.2 idx hIdx hNotSp))
  rw [hBase3, hDq3]
  exact hCont s3 hPres3.1 hPresAll hSp3Out hV16 hV17

private theorem rHat_b241_247_bufReaches
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base0 base2 inPtrVal dstP16Val zetasPtr x29Val iNextVal : BitVec 64}
    {sLo dst0 : List (BitVec 8)} {p0 : Poly16}
    {sv0 sv1 sv2 sv3 : LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32}
    (hsv0 : sv0 = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.ofFn
      (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0))
    (hsv1 : sv1 = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage1 sv0)
    (hsv2 : sv2 = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage2 sv1)
    (hsv3 : sv3 = LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 sv2)
    (hAb0 : ab 0 = base0) (hLoLen : sLo.length = 19296) (hDstLen : dst0.length = 512)
    (h592 : (sLo.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes)
    (hSpill : ∀ p ∈ b241SpillCache sv2 sv3, (sLo.drop p.1).take 16 = leBytes128 p.2)
    (hV16 : (dst0.drop 256).take 16 = leBytes128 sv3.v16)
    (hV17 : (dst0.drop 272).take 16 = leBytes128 sv3.v17)
    (hCont : ∀ dst2 : List (BitVec 8),
      dst2.length = 512 →
      (∀ k : Fin 32, (dst2.drop (16 * k.val)).take 16 =
        leBytes128 (hwFwdStages1To5Vecs
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0) k)) →
      BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 248
        ((b248SArgs 0 inPtrVal dstP16Val (.val (.int .w64 dstP16Val))
          (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val)) (.ptr 1 0)
          (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
          iNextVal nttCActual).map
          (SymVal.eval (fun j => match j with | 0 => base0 | 1 => base2 | _ => 0#64)))
        rs [.init base0 .full sLo, .init base2 .full dst2] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 241
      ((b241SArgs inPtrVal dstP16Val zetasPtr x29Val iNextVal (.ptr 1 0) sv2 sv3 nttCActual).map
        (SymVal.eval (fun j => match j with | 0 => base0 | 1 => base2 | _ => 0#64)))
      rs [.init base0 .full sLo, .init base2 .full dst0] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun j => match j with | 0 => base0 | 1 => base2 | _ => 0#64
  have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  let vOff3d0 := AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0
  have h592Eq : (sLo.drop 592).take 16 = leBytes128 vOff3d0 := by
    rw [h592, leBytes128_word128OfBytesLE (by decide), List.drop_zero, List.take_of_length_le (by decide)]
  have hCacheLo1 : ∀ p ∈ (592, vOff3d0) :: b241SpillCache sv2 sv3,
      p.1 % 16 = 0 ∧ p.1 + 16 ≤ 19296 ∧ (sLo.drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨by omega, by omega, h592Eq⟩
    · have hSl := hSpill p hp'
      have hOff : p.1 % 16 = 0 ∧ p.1 + 16 ≤ 19296 := by
        simp only [b241SpillCache, List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact ⟨hOff.1, hOff.2, hSl⟩
  have hCacheDst0 : ∀ p ∈ [(256, sv3.v16), (272, sv3.v17)],
      p.1 % 16 = 0 ∧ p.1 + 16 ≤ 512 ∧ (dst0.drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by omega, by omega, hV16⟩
    · exact ⟨by omega, by omega, hV17⟩
  let f0 := fun k => AsmCore.word128OfBytesLE sLo (16 * k)
  let f2_0 := fun k => AsmCore.word128OfBytesLE dst0 (16 * k)
  let sb0_1 : SymBuf :=
    { base := base0, len := 19296, dq := .full, chunk16 := some f0,
      cache16 := (592, vOff3d0) :: b241SpillCache sv2 sv3 }
  let sb2_0 : SymBuf :=
    { base := base2, len := 512, dq := .full, chunk16 := some f2_0,
      cache16 := [(256, sv3.v16), (272, sv3.v17)] }
  have hM0 : SymBufsMatch [sb0_1, sb2_0] [.init base0 .full sLo, .init base2 .full dst0] :=
    symBufsMatch_cons (symBuf_matches_chunk16_cache (by decide) hLoLen hCacheLo1)
      (symBufsMatch_cons (symBuf_matches_chunk16_cache (by decide) hDstLen hCacheDst0) symBufsMatch_nil)
  have hB0 : ∀ j sb, ([sb0_1, sb2_0] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h; rcases j with _ | _ | j; · cases h; rfl
    · cases h; rfl
    · cases h
  -- Step 1: b241..b243 -> b244
  rcases b241_243_step base0 base2 inPtrVal dstP16Val zetasPtr x29Val iNextVal f0 f2_0 vOff3d0 sv2 sv3 with
    ⟨sb2_1, hCh1, hBase1, hLen1, hDq1, hOut1⟩
  refine bufReaches_runBrChain (bases := bases) 3 hB0 hSym hAlloca hCh1 hM0 fun m1 hM1 => ?_
  rcases symBufsMatch_cons_elim hM1 with ⟨c0', m1t, rfl, hC0', hM1t⟩
  rcases symBufsMatch_cons_elim hM1t with ⟨c2', m2t, rfl, hC2', hM2t⟩
  have hm2t := symBufsMatch_nil_elim hM2t; subst hm2t
  rcases hC0' with ⟨sLo', rfl, hC0'rest⟩
  have hLoEq : sLo' = sLo := symBuf_chunk16_eq_of_matches (by decide) hLoLen hCacheLo1 ⟨sLo', rfl, hC0'rest⟩
  subst sLo'
  rcases hC2' with ⟨dst1, rfl, hC2'rest⟩
  have hDst1M : sb2_1.Matches (.init base2 .full dst1) := by
    rw [← hBase1, ← hDq1]; exact ⟨dst1, rfl, hC2'rest⟩
  have hDst1Len : dst1.length = 512 := by
    rcases hDst1M with ⟨bs, hEq, hL, _⟩; injection hEq with _ _ hBs; subst hBs; rw [← hLen1]; exact hL
  generalize hs3m : s3Mix sv2 sv3 = s3m at hOut1 ⊢
  generalize hs4 : hwFwdStage4Lit s3m = s4 at hOut1 ⊢
  have hCacheDst1 : ∀ p ∈ ((List.finRange 24).map fun k => (16 * k.val, s4.get ⟨k.val, by omega⟩)),
      p.1 % 16 = 0 ∧ p.1 + 16 ≤ 512 ∧ (dst1.drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨k, _, rfl⟩
    have hGet := congrArg (fun l => l[k.val]?) hOut1
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact k.isLt),
      List.getElem_finRange, Fin.cast_mk, Option.map_some, Option.some.injEq] at hGet
    have hLk := hDst1M.get_cache16 hGet
    exact ⟨hLk.1, by omega, hLk.2.2.trans (leBytes128_eq_encodeLE _)⟩
  -- Step 2: b244..b247 -> b248
  let f2_1 := fun k => AsmCore.word128OfBytesLE dst1 (16 * k)
  let sb0_2 : SymBuf := { base := base0, len := 19296, dq := .full, chunk16 := some f0, cache16 := [(592, vOff3d0)] }
  let sb2_1b : SymBuf :=
    { base := base2, len := 512, dq := .full, chunk16 := some f2_1,
      cache16 := (List.finRange 24).map fun k => (16 * k.val, s4.get ⟨k.val, by omega⟩) }
  have hCacheLo2 : ∀ p ∈ [(592, vOff3d0)],
      p.1 % 16 = 0 ∧ p.1 + 16 ≤ 19296 ∧ (sLo.drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact ⟨by omega, by omega, h592Eq⟩
  have hM1b : SymBufsMatch [sb0_2, sb2_1b] [.init base0 .full sLo, .init base2 .full dst1] :=
    symBufsMatch_cons (symBuf_matches_chunk16_cache (by decide) hLoLen hCacheLo2)
      (symBufsMatch_cons (symBuf_matches_chunk16_cache (by decide) hDst1Len hCacheDst1) symBufsMatch_nil)
  have hB1b : ∀ j sb, ([sb0_2, sb2_1b] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h; rcases j with _ | _ | j; · cases h; rfl
    · cases h; rfl
    · cases h
  rcases b244_247_step base0 base2 inPtrVal dstP16Val zetasPtr x29Val iNextVal f0 f2_1 vOff3d0 sv2 s3m s4 with
    ⟨sb2_2, hCh2, hBase2, hLen2, hDq2, hOut2⟩
  rw [hBase1, hDq1]
  refine bufReaches_runBrChain (bases := bases) 4 hB1b hSym hAlloca hCh2 hM1b fun m2 hM2 => ?_
  rcases symBufsMatch_cons_elim hM2 with ⟨c0'', m2a, rfl, hC0'', hM2a⟩
  rcases symBufsMatch_cons_elim hM2a with ⟨c2'', m2b, rfl, hC2'', hM2b⟩
  have hm2b := symBufsMatch_nil_elim hM2b; subst hm2b
  rcases hC0'' with ⟨sLo'', rfl, hC0''rest⟩
  have hLoEq2 : sLo'' = sLo := symBuf_chunk16_eq_of_matches (by decide) hLoLen hCacheLo2 ⟨sLo'', rfl, hC0''rest⟩
  subst sLo''
  rcases hC2'' with ⟨dst2, rfl, hC2''rest⟩
  have hDst2M : sb2_2.Matches (.init base2 .full dst2) := by
    rw [← hBase2, ← hDq2]; exact ⟨dst2, rfl, hC2''rest⟩
  have hDst2Len : dst2.length = 512 := by
    rcases hDst2M with ⟨bs, hEq, hL, _⟩; injection hEq with _ _ hBs; subst hBs; rw [← hLen2]; exact hL
  have hLitEq := hwFwdStages1To5Vecs_eq_lit
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0)
    sv0 sv1 sv2 sv3 s3m s4 hsv0 hsv1 hsv2 hsv3 hs3m.symm hs4.symm
  have hDst2Slices : ∀ k : Fin 32, (dst2.drop (16 * k.val)).take 16 =
      leBytes128 (hwFwdStages1To5Vecs
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0) k) := by
    intro k
    have hGet := congrArg (fun l => l[k.val]?) hOut2
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact k.isLt),
      List.getElem_finRange, Fin.cast_mk, Option.map_some, Option.some.injEq] at hGet
    have hLk := (hDst2M.get_cache16 hGet).2.2
    rw [leBytes128_eq_encodeLE, congrFun hLitEq k] at hLk
    exact hLk
  rw [hBase2, hDq2]
  have hZeroOr : (0#64 ||| dstP16Val) = dstP16Val := BitVec.zero_or
  rw [hZeroOr]; exact hCont dst2 hDst2Len hDst2Slices

private theorem rHat_b248_253_bufReaches (i : Fin 3)
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop} {rs : RegEnv}
    {base0 zetasPtr base2 inPtrVal dstP16Val x29Val : BitVec 64}
    {dqZ : Dfrac} {sLo dst0 : List (BitVec 8)} {p0 : Poly16}
    (hAb0 : ab 0 = base0) (hLoLen : sLo.length = 19296) (hDstLen : dst0.length = 512)
    (hp0 : p0.size = 256)
    (hDstP16 : dstP16Val = base2 + 16#64)
    (h576 : (sLo.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes)
    (hDst0 : ∀ k : Fin 32, (dst0.drop (16 * k.val)).take 16 =
      leBytes128 (hwFwdStages1To5Vecs
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0) k))
    (hCont : ∀ dst' : List (BitVec 8),
      dst'.length = 512 →
      dst' = poly16ToBytes (neonPolyNttBinomial16 p0) →
      if i.val < 2 then
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 228
          ((b228SArgs (.val (.int .w64 (inPtrVal + 128#64))) (.val (.int .w64 (dstP16Val + 512#64)))
            (.ptr 1 0) (.val (.int .w64 x29Val)) (BitVec.ofNat 64 (i.val + 1)) nttCActual).map
            (SymVal.eval (fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64)))
          rs [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst'] arm64BufRawSem
      else
        BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 254
          [.int .w64 zetasPtr, .int .w64 x29Val]
          rs [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst'] arm64BufRawSem) :
    BufReaches (promoteFn mlkemV5Decaps768_l1 Mem2RegPlan.empty) symAddr ab tls Stop 248
      ((b248SArgs 0 inPtrVal dstP16Val (.ptr 2 16) (.ptr 1 0)
        (.val (.int .w64 x29Val)) (.ptr 2 0)
        (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
        (BitVec.ofNat 64 (i.val + 1)) nttCActual).map
        (SymVal.eval (fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64)))
      rs [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst0] arm64BufRawSem := by
  let bases : Nat → BitVec 64 := fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => base2 | _ => 0#64
  have hAlloca : ∀ slot sv, allocaMap0 slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; cases slot with | zero => cases h; simp [SymVal.eval, bases, hAb0] | succ _ => cases h
  have hSym : ∀ s sv, emptySymMap s = some sv → sv.eval bases = .int .w64 (symAddr s) := fun _ _ h => nomatch h
  let v5 := hwFwdStages1To5Vecs (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0)
  -- Step 1: b248 loop (16 iters) -> b249
  refine b248_loop_bufReaches v5 hAb0 hLoLen 15 0 (by decide) dst0 hDstLen (fun _ h => by omega)
    (fun k hk => ⟨by simpa [show 32 * k = 16 * (2 * k) by omega] using hDst0 ⟨2 * k, by omega⟩,
                  by simpa [show 32 * k + 16 = 16 * (2 * k + 1) by omega] using hDst0 ⟨2 * k + 1, by omega⟩⟩)
    fun dst1 hDst1Len hV6Sl => ?_
  let v6 : Fin 32 → BitVec 128 := fun j =>
    let pr := hwFwdLayer4Pair (v5 ⟨2 * (j.val / 2), by omega⟩) (v5 ⟨2 * (j.val / 2) + 1, by omega⟩)
      (hwZetaTblFwd4 (j.val / 2))
    if j.val % 2 = 0 then pr.1 else pr.2
  have hv6 : ∀ (c : Nat) (hc : c < 16),
      (v6 ⟨2 * c, by omega⟩, v6 ⟨2 * c + 1, by omega⟩) =
        hwFwdLayer4Pair (v5 ⟨2 * c, by omega⟩) (v5 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd4 c) := by
    intro c hc
    have hEven : (2 * c) / 2 = c ∧ (2 * c) % 2 = 0 := by omega
    have hOdd : (2 * c + 1) / 2 = c ∧ (2 * c + 1) % 2 = 1 := by omega
    simp [v6, hEven.1, hEven.2, hOdd.1, hOdd.2]
  -- Step 2: b249 -> b250
  let f0 := fun k => AsmCore.word128OfBytesLE sLo (16 * k)
  let f2_1 := fun k => AsmCore.word128OfBytesLE dst1 (16 * k)
  let sb0 : SymBuf := { base := base0, len := 19296, dq := .full, chunk16 := some f0 }
  let sb1 : SymBuf := { base := zetasPtr, len := 256, dq := dqZ, constBytes := some zetasAtom.bytes }
  let sb2_1 : SymBuf := { base := base2, len := 512, dq := .full, chunk16 := some f2_1 }
  have hM1 : SymBufsMatch [sb0, sb1, sb2_1]
      [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst1] :=
    symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hLoLen)
      (symBufsMatch_cons (symBuf_matches_const (by decide) (by decide))
        (symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hDst1Len) symBufsMatch_nil))
  have hB1 : ∀ j sb, ([sb0, sb1, sb2_1] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h; rcases j with _ | _ | _ | j; · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h
  have hCh249 := b249_step base0 zetasPtr base2 inPtrVal dstP16Val x29Val (BitVec.ofNat 64 (i.val + 1)) f0 f2_1 dqZ
  refine bufReaches_runBrChain (bases := bases) 1 hB1 hSym hAlloca hCh249 hM1 fun m2 hM2 => ?_
  rcases symBufsMatch_cons_elim hM2 with ⟨c0', m2a, rfl, hC0', hM2a⟩
  rcases symBufsMatch_cons_elim hM2a with ⟨c1', m2b, rfl, hC1', hM2b⟩
  rcases symBufsMatch_cons_elim hM2b with ⟨c2', m2c, rfl, hC2', hM2c⟩
  have hm2c := symBufsMatch_nil_elim hM2c; subst hm2c
  rcases hC0' with ⟨sLo', rfl, hC0'rest⟩
  have hLoEq : sLo' = sLo := symBuf_chunk16_eq_of_matches (by decide) hLoLen (fun _ h => by cases h) ⟨sLo', rfl, hC0'rest⟩
  subst sLo'
  rcases hC1' with ⟨zBytes', rfl, hC1'rest⟩
  have hZEq : zBytes' = zetasAtom.bytes := SymBuf.Matches.get_constBytes ⟨zBytes', rfl, hC1'rest⟩ rfl
  subst zBytes'
  rcases hC2' with ⟨dst1', rfl, hC2'rest⟩
  have hDst1Eq : dst1' = dst1 := symBuf_chunk16_eq_of_matches (by decide) hDst1Len (fun _ h => by cases h) ⟨dst1', rfl, hC2'rest⟩
  subst dst1'
  have hf0_36 : f0 36 = AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0 := by
    apply word128OfBytesLE_eq_of_slice16 (by omega)
    rw [show 16 * 36 = 576 by decide, h576, leBytes128_word128OfBytesLE (by decide),
        List.drop_zero, List.take_of_length_le (by decide)]
  have hPtr2_16 : (0#64 ||| dstP16Val) = base2 + 16#64 := by rw [BitVec.zero_or, hDstP16]
  have hArgs250Eq :
      (b250SArgs 0 (.val (.int .w64 (0#64 ||| dstP16Val))) inPtrVal dstP16Val (.ptr 1 0)
        (.val (.int .w64 x29Val)) (.ptr 2 0)
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)
        (f0 36) (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
        (BitVec.ofNat 64 (i.val + 1)) nttCActual).map (SymVal.eval bases) =
      (b250SArgs 0 (.ptr 2 (16 + 32 * 0)) inPtrVal dstP16Val (.ptr 1 0)
        (.val (.int .w64 x29Val)) (.ptr 2 0)
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 62209#16)
        (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3e0Atom.bytes 0)
        (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
        (BitVec.ofNat 64 (i.val + 1)) nttCActual).map (SymVal.eval bases) := by
    rw [hf0_36, hPtr2_16]; rfl
  rw [hArgs250Eq]
  -- Step 3: b250 loop (16 iters) -> b251
  refine b250_loop_bufReaches v6 hAb0 hLoLen 15 0 (by decide) dst1 hDst1Len (fun _ h => by omega)
    (fun k hk => by
      have hPr := hV6Sl k hk.2
      have hv := hv6 k hk.2
      have h1 : v6 ⟨2 * k, by omega⟩ = (hwFwdLayer4Pair (v5 ⟨2 * k, by omega⟩) (v5 ⟨2 * k + 1, by omega⟩) (hwZetaTblFwd4 k)).1 :=
        congrArg Prod.fst hv
      have h2 : v6 ⟨2 * k + 1, by omega⟩ = (hwFwdLayer4Pair (v5 ⟨2 * k, by omega⟩) (v5 ⟨2 * k + 1, by omega⟩) (hwZetaTblFwd4 k)).2 :=
        congrArg Prod.snd hv
      rw [h1, h2]; exact hPr)
    fun dst2 hDst2Len hV7Sl => ?_
  let v7 : Fin 32 → BitVec 128 := fun j =>
    let pr := hwFwdLayer2Pair (v6 ⟨2 * (j.val / 2), by omega⟩) (v6 ⟨2 * (j.val / 2) + 1, by omega⟩)
      (hwZetaTblFwd2 (j.val / 2))
    if j.val % 2 = 0 then pr.1 else pr.2
  have hv7 : ∀ (c : Nat) (hc : c < 16),
      (v7 ⟨2 * c, by omega⟩, v7 ⟨2 * c + 1, by omega⟩) =
        hwFwdLayer2Pair (v6 ⟨2 * c, by omega⟩) (v6 ⟨2 * c + 1, by omega⟩) (hwZetaTblFwd2 c) := by
    intro c hc
    have hEven : (2 * c) / 2 = c ∧ (2 * c) % 2 = 0 := by omega
    have hOdd : (2 * c + 1) / 2 = c ∧ (2 * c + 1) % 2 = 1 := by omega
    simp [v7, hEven.1, hEven.2, hOdd.1, hOdd.2]
  -- Step 4: b251..b253 -> b228/b254
  let f2_2 := fun k => AsmCore.word128OfBytesLE dst2 (16 * k)
  let sb2_2 : SymBuf := { base := base2, len := 512, dq := .full, chunk16 := some f2_2 }
  have hM2b : SymBufsMatch [sb0, sb1, sb2_2]
      [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init base2 .full dst2] :=
    symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hLoLen)
      (symBufsMatch_cons (symBuf_matches_const (by decide) (by decide))
        (symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hDst2Len) symBufsMatch_nil))
  have hB2b : ∀ j sb, ([sb0, sb1, sb2_2] : List SymBuf)[j]? = some sb → sb.base = bases j := by
    intro j sb h; rcases j with _ | _ | _ | j; · cases h; rfl
    · cases h; rfl
    · cases h; rfl
    · cases h
  have hBlk253 : mlkemV5Decaps768_l1.blocks[253]? = some (d768Blk 253) := d768Blk_lookup (by decide)
  rcases b251_253_step base0 zetasPtr base2 inPtrVal dstP16Val x29Val (BitVec.ofNat 64 (i.val + 1)) f0 f2_2 dqZ with
    ⟨a253, b253, senv', sb2_3, hCh3, hSt3, hCond3, hArgs228, hArgs254, hBase3, hLen3, hDq3, hOut3⟩
  refine bufReaches_runBrChain (bases := bases) 2 hB2b hSym hAlloca hCh3 hM2b fun m3 hM3 => ?_
  have hB3 := runBrChain_preserves_bases 2 hCh3 hB2b
  have hCondEq : (symEnvGet senv' 0).eval bases = .bool (decide (i.val < 2)) := by
    rw [hCond3]
    exact fin3_ind (P := fun j : Fin 3 =>
      SymVal.eval bases (.val (.bool (!(BitVec.ofNat 64 (j.val + 1) - 3#64 == 0#64)))) = .bool (decide (j.val < 2)))
      rfl rfl rfl i
  refine bufReaches_condBr_of_stepMlKemOpsFast (bases := bases) (cond := decide (i.val < 2)) hBlk253 rfl hB3 hSym hAlloca hSt3
    hCondEq hM3 fun m4 hM4 => ?_
  rcases symBufsMatch_cons_elim hM4 with ⟨c0'', m4a, rfl, hC0'', hM4a⟩
  rcases symBufsMatch_cons_elim hM4a with ⟨c1'', m4b, rfl, hC1'', hM4b⟩
  rcases symBufsMatch_cons_elim hM4b with ⟨c2'', m4c, rfl, hC2'', hM4c⟩
  have hm4c := symBufsMatch_nil_elim hM4c; subst hm4c
  rcases hC0'' with ⟨sLo'', rfl, hC0''rest⟩
  have hLoEq2 : sLo'' = sLo := symBuf_chunk16_eq_of_matches (by decide) hLoLen (fun _ h => by cases h) ⟨sLo'', rfl, hC0''rest⟩
  subst sLo''
  rcases hC1'' with ⟨zBytes'', rfl, hC1''rest⟩
  have hZEq2 : zBytes'' = zetasAtom.bytes := SymBuf.Matches.get_constBytes ⟨zBytes'', rfl, hC1''rest⟩ rfl
  subst zBytes''
  rcases hC2'' with ⟨dst3, rfl, hC2''rest⟩
  have hDst3M : sb2_3.Matches (.init base2 .full dst3) := by
    rw [← hBase3, ← hDq3]; exact ⟨dst3, rfl, hC2''rest⟩
  have hDst3Len : dst3.length = 512 := by
    rcases hDst3M with ⟨bs, hEq, hL, _⟩; injection hEq with _ _ hBs; subst hBs; rw [← hLen3]; exact hL
  have hf2_2_eq : ∀ k : Fin 32, f2_2 k.val = v7 k := by
    intro k
    have hkLt : k.val < 32 := k.isLt
    apply word128OfBytesLE_eq_of_slice16 (by omega)
    have hPr := hV7Sl (k.val / 2) (by omega)
    have hv := hv7 (k.val / 2) (by omega)
    by_cases hEv : k.val % 2 = 0
    · have hV : v7 k = v7 ⟨2 * (k.val / 2), by omega⟩ := congrArg v7 (Fin.ext (by dsimp only; omega))
      have hOff : 16 * k.val = 32 * (k.val / 2) := by omega
      dsimp only at hPr; rw [hOff, hV]; rw [← congrArg Prod.fst hv] at hPr; exact hPr.1
    · have hV : v7 k = v7 ⟨2 * (k.val / 2) + 1, by omega⟩ := congrArg v7 (Fin.ext (by dsimp only; omega))
      have hOff : 16 * k.val = 32 * (k.val / 2) + 16 := by omega
      dsimp only at hPr; rw [hOff, hV]; rw [← congrArg Prod.snd hv] at hPr; exact hPr.2
  have hFull := hwFwdNttBinomialFull_polyVec128 hp0 hv6 hv7
  have hDst3Eq : dst3 = poly16ToBytes (neonPolyNttBinomial16 p0) := by
    have hDrop : (dst3.drop 0).take 512 = dst3 := by simp [hDst3Len]
    rw [← hDrop]
    apply poly16ToBytes_of_slices16 hDst3Len (by decide)
      (LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure.neonPolyNttBinomial16_size hp0)
    intro k
    have hGet := congrArg (fun l => l[k.val]?) hOut3
    simp only [List.getElem?_map,
      List.getElem?_eq_getElem (by rw [List.length_finRange]; exact k.isLt),
      List.getElem_finRange, Fin.cast_mk, Option.map_some, Option.some.injEq] at hGet
    have hLk := (hDst3M.get_cache16 hGet).2.2
    rw [leBytes128_eq_encodeLE, hwBarrett8hLit_eq, hf2_2_eq k, ← hwStage8Barrett_get v7 k, hFull] at hLk
    simpa using hLk
  have hNext := hCont dst3 hDst3Len hDst3Eq
  by_cases hi : i.val < 2
  · simp only [hi, decide_true, ite_true, hArgs228] at hNext ⊢
    rw [hBase3, hDq3, BitVec.zero_or]
    exact hNext
  · simp only [hi, decide_false, ite_false, hArgs254] at hNext ⊢
    rw [hBase3, hDq3]
    exact hNext

private theorem rHat_iter_wp (i : Fin 3)
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack bs : List (BitVec 8)} {zetasPtr x29Val : BitVec 64} {dqZ : Dfrac}
    {regs : RegEnv} {F : SepProp}
    (hX29 : x29Val = ab 0 + 25856#64)
    (hStackLen : stack.length = 25792) (hBsLen : bs.length = 128)
    (hBsSlice : (stack.drop (22528 + 128 * i.val)).take 128 = bs)
    (h576 : (stack.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes)
    (h592 : (stack.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes)
    (hCst : cbd2CstInStack stack)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25792 → cbd2CstInStack stack' →
      (stack'.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes →
      (stack'.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes →
      (∀ idx < 25792, ¬ cbd2LocalWritten idx →
        ¬ (19296 + 512 * i.val ≤ idx ∧ idx < 19296 + 512 * i.val + 512) →
        ¬ (25784 ≤ idx ∧ idx < 25792) → stack'[idx]? = stack[idx]?) →
      (stack'.drop (19296 + 512 * i.val)).take 512 =
        poly16ToBytes (neonPolyNttBinomial16 (neonCbd2Poly16 bs)) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) ⊢
        if i.val < 2 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 228
            ((b228SArgs (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 128 * (i.val + 1)))))
              (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (19312 + 512 * (i.val + 1)))))
              (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val))
              (BitVec.ofNat 64 (i.val + 1)) nttCActual).map (SymVal.eval (fun _ => ab 0))) regs
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 254 [.int .w64 zetasPtr, .int .w64 x29Val] regs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 228
        ((b228SArgs (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 128 * i.val))))
          (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (19312 + 512 * i.val))))
          (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val))
          (BitVec.ofNat 64 i.val) nttCActual).map (SymVal.eval (fun _ => ab 0))) regs := by
  let base0 := ab 0
  let inOff := 22528 + 128 * i.val
  let dstOff := 19296 + 512 * i.val
  let base1 := base0 + BitVec.ofNat 64 inOff
  let dstP16Val := base0 + BitVec.ofNat 64 (19312 + 512 * i.val)
  let base2 := base0 + 25784#64
  have hBase2X29 : base2 + 72#64 = x29Val := by
    rw [hX29]; exact bv64_add_ofNat_eq base0 (by decide)
  -- Phase 1: b228..b234 -> b235 using 3 buffers [stack[0..22368), bs, stack[25784..25792)]
  have hSpLo : ptsTo base0 .full stack =
      (ptsTo base0 .full (stack.take 22368) ∗ ptsTo (base0 + 22368#64) .full (stack.drop 22368)) :=
    AtomSep.ptsTo_split_prefix (addr := base0) (dq := .full) (bs := stack) (n := 22368) (by omega) (by omega)
  have hSpSlot8 : ptsTo (base0 + 22368#64) .full (stack.drop 22368) =
      (ptsTo (base0 + 22368#64) .full ((stack.drop 22368).take 3416) ∗
       ptsTo base2 .full (stack.drop 25784)) := by
    have h := AtomSep.ptsTo_split_prefix (addr := base0 + 22368#64) (dq := .full)
      (bs := stack.drop 22368) (n := 3416) (by simp [hStackLen]) (by simp [hStackLen])
    have hA : base0 + 22368#64 + 3416#64 = base2 := bv64_add_ofNat_eq base0 (by decide)
    rw [hA, List.drop_drop] at h; exact h
  have hSpMid := ptsTo_split_slice (base := base0 + 22368#64) (s := (stack.drop 22368).take 3416)
    (off := inOff - 22368) (len := 128) (by simp [hStackLen]; omega) (by simp [hStackLen])
  have hAddr1 : base0 + 22368#64 + BitVec.ofNat 64 (inOff - 22368) = base1 :=
    bv64_add_ofNat_eq base0 (by omega)
  have hSliceBs : (((stack.drop 22368).take 3416).drop (inOff - 22368)).take 128 = bs := by
    rw [List.drop_take, List.drop_drop, List.take_take,
        show 22368 + (inOff - 22368) = inOff by omega, Nat.min_eq_left (by omega)]
    exact hBsSlice
  rw [hAddr1, hSliceBs] at hSpMid
  let midBs := (stack.drop 22368).take 3416
  let F1 :=
    ptsTo (base0 + 22368#64) .full (midBs.take (inOff - 22368)) ∗
    ptsTo (base0 + 22368#64 + BitVec.ofNat 64 (inOff - 22368 + 128)) .full (midBs.drop (inOff - 22368 + 128)) ∗
    ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F
  have hEnter1 : (ptsTo base0 .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init base0 .full (stack.take 22368), .init base1 .full bs, .init base2 .full (stack.drop 25784)] ∗ F1) := by
    dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F1, midBs]
    rw [hSpLo, hSpSlot8, hSpMid]; sep_perm
  have hCstLo : cbd2CstInStack (stack.take 22368) := by
    intro p hp
    have hR : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
      simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]; exact hCst p hp
  let p0 := neonCbd2Poly16 bs
  have hp0 : p0.size = 256 := (neonCbd2Poly16_spec (bs := bs) hBsLen).1.1
  let Stop1 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ s1 slot8' : List (BitVec 8),
      out = .jump 235
        ((b235SArgs (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val))
          (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val))
          (BitVec.ofNat 64 i.val) (BitVec.ofNat 64 (i.val + 1)) nttCActual).map
          (SymVal.eval (fun j => match j with | 0 => base0 | _ => 0#64))) regs ∧
      m' = [.init base0 .full s1, .init base1 .full bs, .init base2 .full slot8'] ∧
      s1.length = 22368 ∧ slot8'.length = 8 ∧ cbd2CstInStack s1 ∧
      (∀ idx < 22368, ¬ cbd2LocalWritten idx → s1[idx]? = (stack.take 22368)[idx]?) ∧
      (s1.drop 11984).take 512 = poly16ToBytes p0
  have hArgs228Eq :
      (b228SArgs (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val))
        (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val))
        (BitVec.ofNat 64 i.val) nttCActual).map (SymVal.eval (fun _ => base0)) =
      (b228SArgs (.val (.int .w64 base1)) (.val (.int .w64 dstP16Val))
        (.val (.int .w64 zetasPtr)) (.ptr 2 72)
        (BitVec.ofNat 64 i.val) nttCActual).map
        (SymVal.eval (fun j => match j with | 0 => base0 | 1 => base1 | 2 => base2 | _ => 0#64)) := by
    rw [← hBase2X29]; rfl
  refine AtomSep.Entails.trans hEnter1 ?_
  rw [hArgs228Eq]
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768_local
    (bufReaches_keptAllocaPlan (sz := 25792) (rHat_cbd2_bufReaches i (Stop := Stop1) rfl
      (by simp [hStackLen]) hBsLen (by simp [hStackLen]) hCstLo fun s1 slot8' hL1 hSl1 hC1 hP1 hPoly1 =>
        BufReaches.done _ _ _ _ ⟨s1, slot8', by
          rw [← hBase2X29]; rfl,
          rfl, hL1, hSl1, hC1, hP1, hPoly1⟩))
    ?_ (fun _ _ _ hS => by rcases hS with ⟨_, _, hOut, _⟩; cases hOut)
  intro nb1 nvs1 nrs1 m1' hStop1
  rcases hStop1 with ⟨s1, slot8', hOut1, rfl, hL1, hSl1, hC1, hP1, hPoly1⟩
  cases hOut1
  -- Phase 2: b235..b240 -> b241 on [s1]
  let F2 := ptsTo base1 .full bs ∗ ptsTo base2 .full slot8' ∗ F1
  have hEnter2 : (interpBufMem arm64V4Arch.logic [.init base0 .full s1, .init base1 .full bs, .init base2 .full slot8'] ∗ F1) ⊢
      (interpBufMem arm64V4Arch.logic [.init base0 .full s1] ∗ F2) := by
    dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F2]; sep_perm
  let sv0 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure.Vec32.ofFn
    (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0)
  let sv1 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage1 sv0
  let sv2 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage2 sv1
  let sv3 := LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseNttPure.hwFwdStage3 sv2
  let Stop2 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ s2 : List (BitVec 8),
      out = .jump 241
        ((b241SArgs base1 dstP16Val zetasPtr x29Val (BitVec.ofNat 64 (i.val + 1))
          (.ptr 0 dstOff) sv2 sv3 nttCActual).map
          (SymVal.eval (fun j => match j with | 0 => base0 | _ => 0#64))) regs ∧
      m' = [.init base0 .full s2] ∧ s2.length = 22368 ∧
      (∀ idx < 22368, ¬ (1744 ≤ idx ∧ idx < 2032) → ¬ (dstOff ≤ idx ∧ idx < dstOff + 512) → s2[idx]? = s1[idx]?) ∧
      (∀ p ∈ b241SpillCache sv2 sv3, (s2.drop p.1).take 16 = leBytes128 p.2) ∧
      (s2.drop (dstOff + 256)).take 16 = leBytes128 sv3.v16 ∧
      (s2.drop (dstOff + 272)).take 16 = leBytes128 sv3.v17
  refine AtomSep.Entails.trans hEnter2 ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768_local
    (bufReaches_keptAllocaPlan (sz := 25792) (rHat_b235_240_bufReaches i (Stop := Stop2) rfl hL1 hp0 hPoly1
      fun s2 hL2 hP2 hSp2 hV16 hV17 =>
        BufReaches.done _ _ _ _ ⟨s2, rfl, rfl, hL2, hP2, hSp2, hV16, hV17⟩))
    ?_ (fun _ _ _ hS => by rcases hS with ⟨_, hOut, _⟩; cases hOut)
  intro nb2 nvs2 nrs2 m2' hStop2
  rcases hStop2 with ⟨s2, hOut2, rfl, hL2, hP2, hSp2, hV16, hV17⟩
  cases hOut2
  -- Phase 3: Split s2 into sLo = s2[0..19296) and dst0 = s2[dstOff..dstOff+512), run b241..b247 -> b248
  let sLo := s2.take 19296
  let sMid := s2.drop 19296
  let dst0 := (s2.drop dstOff).take 512
  let dstAddr := base0 + BitVec.ofNat 64 dstOff
  have hS2Split : ptsTo base0 .full s2 = (ptsTo base0 .full sLo ∗ ptsTo (base0 + 19296#64) .full sMid) :=
    AtomSep.ptsTo_split_prefix (addr := base0) (dq := .full) (bs := s2) (n := 19296) (by omega) (by omega)
  have hMidSplit := ptsTo_split_slice (base := base0 + 19296#64) (s := sMid)
    (off := 512 * i.val) (len := 512) (by simp [sMid, hL2]; omega) (by simp [sMid, hL2])
  have hDstAddrEq : base0 + 19296#64 + BitVec.ofNat 64 (512 * i.val) = dstAddr :=
    bv64_add_ofNat_eq base0 (by omega)
  have hDstSliceEq : (sMid.drop (512 * i.val)).take 512 = dst0 := by
    simp only [sMid, dst0, List.drop_drop, dstOff]
  rw [hDstAddrEq, hDstSliceEq] at hMidSplit
  let F3 :=
    ptsTo (base0 + 19296#64) .full (sMid.take (512 * i.val)) ∗
    ptsTo (base0 + 19296#64 + BitVec.ofNat 64 (512 * i.val + 512)) .full (sMid.drop (512 * i.val + 512)) ∗
    F2
  have hEnter3 : (interpBufMem arm64V4Arch.logic [.init base0 .full s2] ∗ F2) ⊢
      (interpBufMem arm64V4Arch.logic [.init base0 .full sLo, .init dstAddr .full dst0] ∗ F3) := by
    dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F3]
    rw [hS2Split, hMidSplit]; sep_perm
  have hS2Eq576 : (sLo.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes := by
    have hEq : (sLo.drop 576).take 16 = (stack.drop 576).take 16 := by
      apply List.ext_getElem?; intro j; by_cases hj : j < 16
      · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
        dsimp only [sLo]
        rw [List.getElem?_take_of_lt (by omega), hP2 (576 + j) (by omega) (by omega) (by omega),
            hP1 (576 + j) (by omega) (by unfold cbd2LocalWritten; omega), List.getElem?_take_of_lt (by omega)]
      · rw [List.getElem?_eq_none (by simp [sLo, hL2]; omega),
            List.getElem?_eq_none (by simp [hStackLen]; omega)]
    rw [hEq, h576]
  have hS2Eq592 : (sLo.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes := by
    have hEq : (sLo.drop 592).take 16 = (stack.drop 592).take 16 := by
      apply List.ext_getElem?; intro j; by_cases hj : j < 16
      · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
        dsimp only [sLo]
        rw [List.getElem?_take_of_lt (by omega), hP2 (592 + j) (by omega) (by omega) (by omega),
            hP1 (592 + j) (by omega) (by unfold cbd2LocalWritten; omega), List.getElem?_take_of_lt (by omega)]
      · rw [List.getElem?_eq_none (by simp [sLo, hL2]; omega),
            List.getElem?_eq_none (by simp [hStackLen]; omega)]
    rw [hEq, h592]
  have hSpLo : ∀ p ∈ b241SpillCache sv2 sv3, (sLo.drop p.1).take 16 = leBytes128 p.2 := by
    intro p hp
    have hR : p.1 + 16 ≤ 19296 := by
      simp only [b241SpillCache, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    dsimp only [sLo]; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
    exact hSp2 p hp
  have hDst0V16 : (dst0.drop 256).take 16 = leBytes128 sv3.v16 := by
    dsimp only [dst0]; rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
    exact hV16
  have hDst0V17 : (dst0.drop 272).take 16 = leBytes128 sv3.v17 := by
    dsimp only [dst0]; rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]
    exact hV17
  have hArgs241Eq :
      (b241SArgs base1 dstP16Val zetasPtr x29Val (BitVec.ofNat 64 (i.val + 1)) (.ptr 0 dstOff) sv2 sv3 nttCActual).map
        (SymVal.eval (fun j => match j with | 0 => base0 | _ => 0#64)) =
      (b241SArgs base1 dstP16Val zetasPtr x29Val (BitVec.ofNat 64 (i.val + 1)) (.ptr 1 0) sv2 sv3 nttCActual).map
        (SymVal.eval (fun j => match j with | 0 => base0 | 1 => dstAddr | _ => 0#64)) := by
    dsimp only [dstAddr]
    cases h : dstOff with
    | zero => omega
    | succ n => rfl
  let Stop3 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ dst1 : List (BitVec 8),
      out = .jump 248
        ((b248SArgs 0 base1 dstP16Val (.ptr 2 16) (.ptr 1 0)
          (.val (.int .w64 x29Val)) (.ptr 2 0)
          (AsmCore.word128OfBytesLE libcrux_ml_kem_cst16_off3d0Atom.bytes 0)
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.dup8x16 3329#16)
          (BitVec.ofNat 64 (i.val + 1)) nttCActual).map
          (SymVal.eval (fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => dstAddr | _ => 0#64))) regs ∧
      m' = [.init base0 .full sLo, .init dstAddr .full dst1] ∧
      dst1.length = 512 ∧
      (∀ k : Fin 32, (dst1.drop (16 * k.val)).take 16 =
        leBytes128 (hwFwdStages1To5Vecs
          (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.PolyVec128 p0) k))
  have hDstP16Eq : dstP16Val = dstAddr + 16#64 := (bv64_add_ofNat_eq base0 (by omega)).symm
  refine AtomSep.Entails.trans hEnter3 ?_
  rw [hArgs241Eq]
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768_local
    (bufReaches_keptAllocaPlan (sz := 25792) (rHat_b241_247_bufReaches (Stop := Stop3) rfl rfl rfl rfl rfl
      (by simp [sLo, hL2]) (by simp [dst0, hL2]; omega) hS2Eq592 hSpLo hDst0V16 hDst0V17
      fun dst1 hDst1Len hDst1Sl =>
        BufReaches.done _ _ _ _ ⟨dst1, by
          rw [hDstP16Eq]; rfl,
          rfl, hDst1Len, hDst1Sl⟩))
    ?_ (fun _ _ _ hS => by rcases hS with ⟨_, hOut, _⟩; cases hOut)
  intro nb3 nvs3 nrs3 m3' hStop3
  rcases hStop3 with ⟨dst1, hOut3, rfl, hDst1Len, hDst1Sl⟩
  cases hOut3
  -- Phase 4: Bring zetasPtr into BufMem and run b248..b253 -> b228/b254
  let F4 :=
    ptsTo (base0 + 19296#64) .full (sMid.take (512 * i.val)) ∗
    ptsTo (base0 + 19296#64 + BitVec.ofNat 64 (512 * i.val + 512)) .full (sMid.drop (512 * i.val + 512)) ∗
    ptsTo base1 .full bs ∗ ptsTo base2 .full slot8' ∗
    ptsTo (base0 + 22368#64) .full (midBs.take (inOff - 22368)) ∗
    ptsTo (base0 + 22368#64 + BitVec.ofNat 64 (inOff - 22368 + 128)) .full (midBs.drop (inOff - 22368 + 128)) ∗ F
  have hEnter4 : (interpBufMem arm64V4Arch.logic [.init base0 .full sLo, .init dstAddr .full dst1] ∗ F3) ⊢
      (interpBufMem arm64V4Arch.logic
        [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init dstAddr .full dst1] ∗ F4) := by
    dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F4, F3, F2, F1]
    sep_perm
  let Stop4 : StepOutcome → BufMem → Prop := fun out m' =>
    ∃ dst2 : List (BitVec 8),
      (if i.val < 2 then
        out = .jump 228
          ((b228SArgs (.val (.int .w64 (base1 + 128#64))) (.val (.int .w64 (dstP16Val + 512#64)))
            (.ptr 1 0) (.val (.int .w64 x29Val)) (BitVec.ofNat 64 (i.val + 1)) nttCActual).map
            (SymVal.eval (fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => dstAddr | _ => 0#64))) regs
       else
        out = .jump 254 [.int .w64 zetasPtr, .int .w64 x29Val] regs) ∧
      m' = [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init dstAddr .full dst2] ∧
      dst2.length = 512 ∧ dst2 = poly16ToBytes (neonPolyNttBinomial16 p0)
  refine AtomSep.Entails.trans hEnter4 ?_
  refine arm64WpPromotedBlock_of_bufReaches checkMem2Reg_decaps768_local
    (bufReaches_keptAllocaPlan (sz := 25792) (rHat_b248_253_bufReaches i (Stop := Stop4) rfl
      (by simp [sLo, hL2]) hDst1Len hp0 hDstP16Eq hS2Eq576 hDst1Sl fun dst2 hDst2Len hDst2Eq => by
        by_cases hi : i.val < 2
        · simp only [hi, ↓reduceIte]
          exact BufReaches.done _ _ _ _ ⟨dst2, by rw [ite_eq_left hi], rfl, hDst2Len, hDst2Eq⟩
        · simp only [hi, ↓reduceIte]
          exact BufReaches.done _ _ _ _ ⟨dst2, by rw [ite_eq_right hi], rfl, hDst2Len, hDst2Eq⟩))
    ?_ (fun _ _ _ hS => by rcases hS with ⟨_, hOut, _⟩; split at hOut <;> cases hOut)
  intro nb4 nvs4 nrs4 m4' hStop4
  rcases hStop4 with ⟨dst2, hOut4, rfl, hDst2Len, hDst2Eq⟩
  -- Rejoin stack' = sLo ++ sliceReplace sMid dst2 (512*i) ++ midBs ++ slot8'
  let sMid' := sliceReplace sMid dst2 (512 * i.val)
  let s2' := sLo ++ sMid'
  let stack' := s2' ++ midBs ++ slot8'
  have hMid'Len : sMid'.length = 3072 := by
    rw [sliceReplace_length (by simp [sMid, hL2, hDst2Len]; omega)]; simp [sMid, hL2]
  have hS2'Len : s2'.length = 22368 := by simp [s2', sLo, hL2, hMid'Len]
  have hStack'Len : stack'.length = 25792 := by simp [stack', hS2'Len, midBs, hStackLen, hSl1]
  have hRej : (interpBufMem arm64V4Arch.logic
      [.init base0 .full sLo, .init zetasPtr dqZ zetasAtom.bytes, .init dstAddr .full dst2] ∗ F4) ⊢
      (ptsTo base0 .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F) := by
    dsimp only [interpBufMem, interpBufCell, arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep, F4]
    have hRejMid := ptsTo_rejoin_slice (base := base0 + 19296#64) (s := sMid) (u := dst2) (off := 512 * i.val)
      (len := 512) (by simp [sMid, hL2]; omega) (by simp [sMid, hL2]) hDst2Len
    rw [hDstAddrEq] at hRejMid
    have hRejS2 : ptsTo base0 .full s2' =
        (ptsTo base0 .full sLo ∗ ptsTo (base0 + 19296#64) .full sMid') := by
      simpa [s2', sLo, hL2] using ptsTo_append_eq (base := base0) (dq := .full) (a := sLo) (b := sMid')
        (by simp [sLo, hL2, hMid'Len])
    have hRejHi : ptsTo (base0 + 22368#64) .full (midBs ++ slot8') =
        (ptsTo (base0 + 22368#64) .full midBs ∗ ptsTo base2 .full slot8') := by
      have hA : base0 + 22368#64 + 3416#64 = base2 := bv64_add_ofNat_eq base0 (by decide)
      simpa [midBs, hStackLen, hA] using ptsTo_append_eq (base := base0 + 22368#64) (dq := .full)
        (a := midBs) (b := slot8') (by simp [midBs, hStackLen, hSl1])
    have hRejAll : ptsTo base0 .full stack' =
        (ptsTo base0 .full s2' ∗ ptsTo (base0 + 22368#64) .full (midBs ++ slot8')) := by
      have hApp : stack' = s2' ++ (midBs ++ slot8') := by simp [stack', List.append_assoc]
      rw [hApp]
      simpa [hS2'Len] using ptsTo_append_eq (base := base0) (dq := .full) (a := s2') (b := midBs ++ slot8')
        (by simp [hS2'Len, midBs, hStackLen, hSl1])
    rw [hRejAll, hRejS2, ← hRejMid, hRejHi, hSpMid]; sep_perm
  refine AtomSep.Entails.trans hRej ?_
  have hCst' : cbd2CstInStack stack' := by
    intro p hp
    have hR : 2032 ≤ p.1 ∧ p.1 + 16 ≤ 2384 := by
      simp only [cbd2SpillCache, cbd2SpillCacheVars, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hEq : (stack'.drop p.1).take 16 = (s1.drop p.1).take 16 := by
      apply List.ext_getElem?; intro j; by_cases hj : j < 16
      · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
        dsimp only [stack', s2', sLo]
        rw [List.getElem?_append_left (by simp [hL2, hMid'Len]; omega),
            List.getElem?_append_left (by simp [hL2, hMid'Len]; omega),
            List.getElem?_append_left (by simp [hL2]; omega),
            List.getElem?_take_of_lt (by omega), hP2 (p.1 + j) (by omega) (by omega) (by omega)]
      · rw [List.getElem?_eq_none (by simp [hStack'Len]; omega),
            List.getElem?_eq_none (by simp [hL1]; omega)]
    rw [hEq]; exact hC1 p hp
  have h576' : (stack'.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes := by
    have hApp : stack' = sLo ++ (sMid' ++ midBs ++ slot8') := by simp [stack', s2', List.append_assoc]
    rw [hApp, List.drop_append_of_le_length (by simp [sLo, hL2]),
        List.take_append_of_le_length (by simp [sLo, hL2]), hS2Eq576]
  have h592' : (stack'.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes := by
    have hApp : stack' = sLo ++ (sMid' ++ midBs ++ slot8') := by simp [stack', s2', List.append_assoc]
    rw [hApp, List.drop_append_of_le_length (by simp [sLo, hL2]),
        List.take_append_of_le_length (by simp [sLo, hL2]), hS2Eq592]
  have hPres' : ∀ idx < 25792, ¬ cbd2LocalWritten idx →
      ¬ (dstOff ≤ idx ∧ idx < dstOff + 512) → ¬ (25784 ≤ idx ∧ idx < 25792) →
      stack'[idx]? = stack[idx]? := by
    intro idx hIdx hNotCbd hNotDst hNotSl8
    have hNotSp : ¬ (1744 ≤ idx ∧ idx < 2032) := by unfold cbd2LocalWritten at hNotCbd; omega
    by_cases h1 : idx < 19296
    · have hApp : stack' = sLo ++ (sMid' ++ midBs ++ slot8') := by simp [stack', s2', List.append_assoc]
      rw [hApp, List.getElem?_append_left (by simp [sLo, hL2]; omega)]
      dsimp only [sLo]
      rw [List.getElem?_take_of_lt h1, hP2 idx (by omega) hNotSp hNotDst,
          hP1 idx (by omega) hNotCbd, List.getElem?_take_of_lt (by omega)]
    · by_cases h2 : idx < 22368
      · have hApp : stack' = s2' ++ (midBs ++ slot8') := by simp [stack', List.append_assoc]
        rw [hApp, List.getElem?_append_left (by omega)]
        dsimp only [s2', sMid']
        rw [List.getElem?_append_right (by simp [sLo, hL2]; omega)]
        have hLoL : sLo.length = 19296 := by simp [sLo, hL2]
        rw [hLoL, sliceReplace_getElem?_outside (by simp [sMid, hL2, hDst2Len]; omega)
            (by rw [hDst2Len]; omega)]
        simp only [sMid, List.getElem?_drop, show 19296 + (idx - 19296) = idx by omega]
        rw [hP2 idx h2 hNotSp hNotDst, hP1 idx h2 hNotCbd, List.getElem?_take_of_lt h2]
      · dsimp only [stack']
        rw [List.getElem?_append_left (by simp [hS2'Len, midBs, hStackLen]; omega),
            List.getElem?_append_right (by omega), hS2'Len]
        simp only [midBs, List.getElem?_take, show idx - 22368 < 3416 by omega, ↓reduceIte,
          List.getElem?_drop, show 22368 + (idx - 22368) = idx by omega]
  have hSlot' : (stack'.drop dstOff).take 512 = poly16ToBytes (neonPolyNttBinomial16 p0) := by
    have hApp : stack' = (sLo ++ sMid') ++ (midBs ++ slot8') := by simp [stack', s2', List.append_assoc]
    have h1 : (stack'.drop dstOff).take 512 = (sMid'.drop (512 * i.val)).take 512 := by
      rw [hApp, List.drop_append_of_le_length (by simp [sLo, hL2, hMid'Len]; omega),
          List.take_append_of_le_length (by simp [sLo, hL2, hMid'Len]; omega),
          List.drop_append]
      have hLoL : sLo.length = 19296 := by simp [sLo, hL2]
      rw [List.drop_eq_nil_of_le (by omega), List.nil_append, hLoL]
      simp only [dstOff, show 19296 + 512 * i.val - 19296 = 512 * i.val by omega]
    have h2 : (sMid'.drop (512 * i.val)).take 512 = dst2 := by
      simpa [sMid', hDst2Len] using sliceReplace_self (s := sMid) (u := dst2) (off := 512 * i.val)
        (by simp [sMid, hL2, hDst2Len]; omega)
    rw [h1, h2, hDst2Eq]
  have hNext := hCont stack' hStack'Len hCst' h576' h592' hPres' hSlot'
  by_cases hi : i.val < 2
  · simp only [hi, ↓reduceIte] at hOut4 hNext
    cases hOut4
    have hInN : base1 + 128#64 = base0 + BitVec.ofNat 64 (22528 + 128 * (i.val + 1)) :=
      bv64_add_ofNat_eq base0 (by omega)
    have hDstN : dstP16Val + 512#64 = base0 + BitVec.ofNat 64 (19312 + 512 * (i.val + 1)) :=
      bv64_add_ofNat_eq base0 (by omega)
    have hArgsEq :
        (b228SArgs (.val (.int .w64 (base1 + 128#64))) (.val (.int .w64 (dstP16Val + 512#64)))
          (.ptr 1 0) (.val (.int .w64 x29Val)) (BitVec.ofNat 64 (i.val + 1)) nttCActual).map
          (SymVal.eval (fun j => match j with | 0 => base0 | 1 => zetasPtr | 2 => dstAddr | _ => 0#64)) =
        (b228SArgs (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (22528 + 128 * (i.val + 1)))))
          (.val (.int .w64 (ab 0 + BitVec.ofNat 64 (19312 + 512 * (i.val + 1)))))
          (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val))
          (BitVec.ofNat 64 (i.val + 1)) nttCActual).map (SymVal.eval (fun _ => ab 0)) := by
      rw [hInN, hDstN]; rfl
    rw [hArgsEq]; exact hNext
  · simp only [hi, ↓reduceIte] at hOut4 hNext
    cases hOut4
    exact hNext

/-! ### 4D. Prologue (`b224..b227 -> b228`) & Part A (`b224..b253 -> b254`) -/

private theorem elim_pure_2 {F A B R : SepProp} {φ : Prop}
    (h : φ → (F ∗ A ∗ B) ⊢ R) : (F ∗ (A ∗ B ∗ ⌜φ⌝)) ⊢ R :=
  AtomSep.Entails.trans (by sep_perm : (F ∗ (A ∗ B ∗ ⌜φ⌝)) ⊢ (⌜φ⌝ ∗ (F ∗ A ∗ B)))
    (AtomSep.pure_sepConj_elim_left h)

private def b224Ops0 : List Op := (d768Blk 224).ops.take 11
private def b224Ops1 : List Op := ((d768Blk 224).ops.drop 12).take 9
private def b224Ops2 : List Op := ((d768Blk 224).ops.drop 22).take 33
private def b224Ops3 : List Op := (d768Blk 224).ops.drop 56

private theorem b224_ops_split :
    (d768Blk 224).ops =
      b224Ops0 ++ [Op.call 0 1 [5, 3, 7]] ++ b224Ops1 ++ [Op.call 1 1 [0, 4, 2]] ++
      b224Ops2 ++ [Op.call 1 1 [20, 24, 18]] ++ b224Ops3 := by
  rfl

private def b225SArgs (zetasPtr x29Val : BitVec 64) : List SymVal :=
  [.ptr 0 11984, .ptr 0 25424, .val (.int .w64 128#64), .ptr 0 24576,
   .ptr 0 25104, .ptr 0 25137, .ptr 0 11984, .val (.int .w64 zetasPtr),
   .ptr 0 19296, .val (.int .w64 x29Val), .val (.v128 0#128), .val (.int .w64 33#64),
   .ptr 0 25170, .val (.int .w64 128#64)]

private theorem b224_pre_steps (zetasPtr x29Val : BitVec 64)
    (retCpy retM1 : Val) (cLo cHi : BitVec 128) :
    let loads2 := [(4656, (MemW.w128, Val.v128 cLo)), (4672, (MemW.w128, Val.v128 cHi))]
    ∃ senv0 senv1 senv2 w2,
      stepStackOps 25792 [] b224Ops0 [.val (.int .w64 x29Val), .val (.int .w64 zetasPtr)] [] =
        some (senv0, []) ∧
      [5, 3, 7].map (symEnvGet senv0) =
        [.ptr 0 5808, .ptr 0 11984, .val (.int .w64 6176#64)] ∧
      stepStackOps 25792 [] b224Ops1 (.val retCpy :: senv0) [] = some (senv1, []) ∧
      [0, 4, 2].map (symEnvGet senv1) =
        [.ptr 0 18160, .val (.int .w64 0#64), .val (.int .w64 1088#64)] ∧
      stepStackOps 25792 loads2 b224Ops2 (.val retM1 :: senv1) [] = some (senv2, w2) ∧
      [20, 24, 18].map (symEnvGet senv2) =
        [.ptr 0 19296, .val (.int .w64 0#64), .val (.int .w64 1536#64)] ∧
      (w2.all fun wr => Nat.ble 19248 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 19281) = true ∧
      lookupLastWrite w2 19248 .w128 = some (.val (.v128 cLo)) ∧
      lookupLastWrite w2 19264 .w128 = some (.val (.v128 cHi)) := by
  intro loads2
  refine ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem b224_post_step (zetasPtr x29Val : BitVec 64)
    (retCpy retM1 retM2 : Val) (cLo cHi : BitVec 128)
    {senv0 senv1 senv2 : List SymVal} {w2 : List (Nat × MemW × SymVal)}
    (h0 : stepStackOps 25792 [] b224Ops0 [.val (.int .w64 x29Val), .val (.int .w64 zetasPtr)] [] =
      some (senv0, []))
    (h1 : stepStackOps 25792 [] b224Ops1 (.val retCpy :: senv0) [] = some (senv1, []))
    (h2 : stepStackOps 25792 [(4656, (MemW.w128, Val.v128 cLo)), (4672, (MemW.w128, Val.v128 cHi))]
      b224Ops2 (.val retM1 :: senv1) [] = some (senv2, w2)) :
    let loads3 := [(19248, (MemW.w128, Val.v128 cLo)), (19264, (MemW.w128, Val.v128 cHi))]
    ∃ senv3 w3,
      stepStackOps 25792 loads3 b224Ops3 (.val retM2 :: senv2) [] = some (senv3, w3) ∧
      [42, 40, 29, 36, 21, 9, 102, 114, 63, 113, 37, 46, 15, 23].map (symEnvGet senv3) =
        b225SArgs zetasPtr x29Val ∧
      (w3.all fun wr =>
        Nat.ble (wr.1 + wr.2.1.bytes) 25792 &&
        ((Nat.ble 25104 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 25203) ||
         (Nat.ble 25424 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 25552))) = true ∧
      lookupLastWrite w3 25104 .w128 = some (.val (.v128 cLo)) ∧
      lookupLastWrite w3 25120 .w128 = some (.val (.v128 cHi)) ∧
      lookupLastWrite w3 25136 .w8 = some (.val (.int .w8 0#8)) ∧
      lookupLastWrite w3 25137 .w128 = some (.val (.v128 cLo)) ∧
      lookupLastWrite w3 25153 .w128 = some (.val (.v128 cHi)) ∧
      lookupLastWrite w3 25169 .w8 = some (.val (.int .w8 1#8)) ∧
      lookupLastWrite w3 25170 .w128 = some (.val (.v128 cLo)) ∧
      lookupLastWrite w3 25186 .w128 = some (.val (.v128 cHi)) ∧
      lookupLastWrite w3 25202 .w8 = some (.val (.int .w8 2#8)) := by
  injection h0 with hp0; injection hp0 with hs0 _; subst hs0
  injection h1 with hp1; injection hp1 with hs1 _; subst hs1
  injection h2 with hp2; injection hp2 with hs2 _; subst hs2
  intro loads3
  refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem decaps768V5_b224_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack coins : List (BitVec 8)} {zetasPtr x29Val : BitVec 64}
    {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768ReencNoiseCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25792)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 4656).take 32 = coins)
    (hCont : ∀ stack1 : List (BitVec 8),
      stack1.length = 25792 →
      (stack1.drop 5808).take 6176 = (stack.drop 11984).take 6176 →
      (stack1.drop 18160).take 1088 = List.replicate 1088 0#8 →
      (stack1.drop 19248).take 32 = coins →
      (stack1.drop 25104).take 33 = coins ++ [0#8] →
      (stack1.drop 25137).take 33 = coins ++ [1#8] →
      (stack1.drop 25170).take 33 = coins ++ [2#8] →
      (∀ idx < 25792, ¬ reencNoiseWritten idx → stack1[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack1 ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 225
          ((b225SArgs zetasPtr x29Val).map
            (SymVal.eval (fun j => match j with | 0 => ab 0 | _ => 0#64))) regs) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 224 [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  let base0 := ab 0
  let bases : Nat → BitVec 64 := fun j => match j with | 0 => base0 | _ => 0#64
  have hBlk224 : mlkemV5Decaps768_l1.blocks[224]? = some (d768Blk 224) := d768Blk_lookup (by decide)
  let cLo := AsmCore.word128OfBytesLE coins 0
  let cHi := AsmCore.word128OfBytesLE coins 16
  have hCoinsApp : leBytes128 cLo ++ leBytes128 cHi = coins := by
    rw [leBytes128_word128OfBytesLE (by omega), leBytes128_word128OfBytesLE (by omega),
        ← slice_append_eq (s := coins) (off := 0) (a := 16) (b := 16),
        List.drop_zero, List.take_of_length_le (by omega)]
  -- Enter b224, run b224Ops0, call memcpy(5808, 11984, 6176)
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768_local)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 224 hBlk224, promoteBlock_keptAllocaPlan_ops,
      b224_ops_split]
  simp only [List.map_append, List.map_singleton, List.append_assoc]
  rcases b224_pre_steps zetasPtr x29Val (.int .w64 (base0 + 5808#64)) (.int .w64 (base0 + 18160#64)) cLo cHi with
    ⟨senv0, senv1, senv2, w2, hSt0, hCpyArgs, hSt1, hM1Args, hSt2, hM2Args, hW2, hW2Lo, hW2Hi⟩
  have hStartEnv : ([Val.int .w64 zetasPtr, Val.int .w64 x29Val]).reverse =
      ([SymVal.val (.int .w64 x29Val), SymVal.val (.int .w64 zetasPtr)]).map (SymVal.eval bases) := rfl
  rw [hStartEnv]
  refine arm64WpFuncM_of_stepStackOps (bases := bases) (base0 := base0) (len := 25792)
    rfl rfl hStackLen (by decide) (fun _ _ _ h => by cases h) hSt0 ?_
  dsimp only [applyStackWrites, List.singleton_append, evalPromotedOps]
  have hCpyEval : envGetList (senv0.map (SymVal.eval bases)) [5, 3, 7] =
      [.int .w64 (base0 + 5808#64), .int .w64 (base0 + 11984#64), .int .w64 6176#64] := by
    rw [envGetList_map_symVal, hCpyArgs]; rfl
  rw [hCpyEval]
  let dstCpy := (stack.drop 5808).take 6176
  let srcCpy := (stack.drop 11984).take 6176
  have hSpA := ptsTo_split_slice (base := base0) (s := stack) (off := 5808) (len := 6176)
    (by omega) (by omega)
  have hSpB := AtomSep.ptsTo_split_prefix (addr := base0 + 11984#64) (dq := .full)
    (bs := stack.drop 11984) (n := 6176) (by simp [hStackLen]) (by simp [hStackLen])
  have hAdd18160 : base0 + 11984#64 + 6176#64 = base0 + 18160#64 := bv64_add_ofNat_eq base0 (by decide)
  rw [hAdd18160, List.drop_drop] at hSpB
  let specCpy := memcpyFullV4Spec 1 .full dstCpy srcCpy
  refine arm64WpFuncM_call specCpy (hCalls.memcpy_ok dstCpy srcCpy)
    (F := ptsTo base0 .full (stack.take 5808) ∗ ptsTo (base0 + 18160#64) .full (stack.drop 18160) ∗ F) ?_ ?_
  · rw [hSpA, hSpB]
    simp only [specCpy, memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64, dstCpy, srcCpy]
    refine AtomSep.Entails.trans ?_
      (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)))
    · sep_perm
    · refine ⟨slice_length_eq (by omega), slice_length_eq (by omega),
        bv64_add_off_le hAb (by decide) (by decide),
        bv64_add_off_le hAb (by decide) (by decide)⟩
  · intro retsCpy
    simp only [specCpy, memcpyFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine elim_pure_2 fun hRetCpy => ?_
    subst hRetCpy
    let s1 := sliceReplace stack srcCpy 5808
    have hSrcLen : srcCpy.length = 6176 := slice_length_eq (by omega)
    have hS1Len : s1.length = 25792 := by rw [sliceReplace_length (by omega), hStackLen]
    have hRejCpy := ptsTo_rejoin_slice (base := base0) (s := stack) (u := srcCpy) (off := 5808) (len := 6176)
      (by omega) (by omega) hSrcLen
    refine AtomSep.Entails.trans (Q := ptsTo base0 .full s1 ∗ F)
      (by rw [← hRejCpy, hSpB]; dsimp only [srcCpy]; sep_perm) ?_
    -- Run b224Ops1, call memset(18160, 0, 1088)
    have hCons0 : [Val.int .w64 (base0 + 5808#64)].reverse ++ senv0.map (SymVal.eval bases) =
        (.val (.int .w64 (base0 + 5808#64)) :: senv0).map (SymVal.eval bases) := rfl
    rw [hCons0]
    refine arm64WpFuncM_of_stepStackOps (bases := bases) (base0 := base0) (len := 25792)
      rfl rfl hS1Len (by decide) (fun _ _ _ h => by cases h) hSt1 ?_
    dsimp only [applyStackWrites, List.singleton_append, evalPromotedOps]
    have hM1Eval : envGetList (senv1.map (SymVal.eval bases)) [0, 4, 2] =
        [.int .w64 (base0 + 18160#64), .int .w64 0#64, .int .w64 1088#64] := by
      rw [envGetList_map_symVal, hM1Args]; rfl
    rw [hM1Eval]
    have hSpM1 := ptsTo_split_slice (base := base0) (s := s1) (off := 18160) (len := 1088)
      (by omega) (by omega)
    let specM1 := reencNoiseMemsetFullV4Spec 1 ((s1.drop 18160).take 1088)
    refine arm64WpFuncM_call specM1 (hCalls.memset_ok ((s1.drop 18160).take 1088))
      (F := ptsTo base0 .full (s1.take 18160) ∗ ptsTo (base0 + 19248#64) .full (s1.drop 19248) ∗ F) ?_ ?_
    · rw [hSpM1]
      simp only [specM1, reencNoiseMemsetFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
      refine AtomSep.Entails.trans ?_
        (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)))
      · sep_perm
      · refine ⟨slice_length_eq (by omega), bv64_add_off_le hAb (by decide) (by decide)⟩
    · intro retsM1
      simp only [specM1, reencNoiseMemsetFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
      refine elim_pure_1 fun hRetM1 => ?_
      subst hRetM1
      let z1088 := List.replicate 1088 (0#8)
      have hZ1088L : z1088.length = 1088 := List.length_replicate
      let s2 := sliceReplace s1 z1088 18160
      have hS2Len : s2.length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
      have hRejM1 := ptsTo_rejoin_slice (base := base0) (s := s1) (u := z1088) (off := 18160) (len := 1088)
        (by omega) (by omega) hZ1088L
      refine AtomSep.Entails.trans (Q := ptsTo base0 .full s2 ∗ F)
        (by
          have hZ : List.replicate (1088#64).toNat ((0#64).truncate 8) = z1088 := rfl
          rw [hZ, ← hRejM1]; sep_perm) ?_
      have hS2Coins : (s2.drop 4656).take 32 = coins := by
        rw [sliceReplace_drop_take_disjoint (by omega) (Or.inl (by omega)),
            sliceReplace_drop_take_disjoint (by omega) (Or.inl (by omega)), hCoins]
      -- Run b224Ops2 (reads coins at 4656..4688, stores coins at 19248..19280 + 0 at 19280), call memset(19296, 0, 1536)
      have hCons1 : [Val.int .w64 (base0 + 18160#64)].reverse ++ senv1.map (SymVal.eval bases) =
          (.val (.int .w64 (base0 + 18160#64)) :: senv1).map (SymVal.eval bases) := rfl
      rw [hCons1]
      have hLoads2 : ∀ off w v,
          lookupNat [(4656, (MemW.w128, Val.v128 cLo)), (4672, (MemW.w128, Val.v128 cHi))] off = some (w, v) →
          ([] : List (Nat × Nat)).all (fun r => disjointRange r.1 r.2 off w.bytes) = true →
          off + w.bytes ≤ 25792 →
          Val.decodeLE w ((s2.drop off).take w.bytes) = v := by
        intro off w v hLk _ _
        simp only [lookupNat] at hLk
        by_cases h4656 : Nat.beq 4656 off = true
        · simp only [h4656, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLk
          have hO := Nat.beq_eq.mp h4656; subst hO; rcases hLk with ⟨rfl, rfl⟩
          have hSl : (s2.drop 4656).take 16 = leBytes128 cLo := by
            rw [leBytes128_word128OfBytesLE (by omega), ← hS2Coins, List.drop_zero,
                List.take_take, Nat.min_eq_left (by omega)]
          rw [show (MemW.w128).bytes = 16 from rfl, hSl, ← leBytes128_eq_encodeLE, Val.decodeLE_encodeLE .w128 rfl]
        · simp only [h4656, Bool.false_eq_true, ↓reduceIte] at hLk
          by_cases h4672 : Nat.beq 4672 off = true
          · simp only [h4672, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLk
            have hO := Nat.beq_eq.mp h4672; subst hO; rcases hLk with ⟨rfl, rfl⟩
            have hSl : (s2.drop 4672).take 16 = leBytes128 cHi := by
              rw [leBytes128_word128OfBytesLE (by omega), ← hS2Coins, List.drop_take, List.drop_drop,
                  List.take_take, Nat.min_eq_left (by omega)]
            rw [show (MemW.w128).bytes = 16 from rfl, hSl, ← leBytes128_eq_encodeLE, Val.decodeLE_encodeLE .w128 rfl]
          · simp only [h4672, Bool.false_eq_true, ↓reduceIte] at hLk; cases hLk
      refine arm64WpFuncM_of_stepStackOps (bases := bases) (base0 := base0) (len := 25792)
        rfl rfl hS2Len (by decide) hLoads2 hSt2 ?_
      let s3 := applyStackWrites bases w2 s2
      have hBnd2 : ∀ wr ∈ w2, wr.1 + wr.2.1.bytes ≤ s2.length := by
        intro wr hM; have h := List.all_eq_true.mp hW2 wr hM
        simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega
      have hS3Len : s3.length = 25792 := by rw [applyStackWrites_length bases hBnd2, hS2Len]
      have hS3Coins : (s3.drop 19248).take 32 = coins := by
        have hLo := applyStackWrites_lookupLastWrite bases hBnd2 hW2Lo
        have hHi := applyStackWrites_lookupLastWrite bases hBnd2 hW2Hi
        rw [show (MemW.w128).bytes = 16 from rfl, SymVal.eval, leBytes128_eq_encodeLE] at hLo hHi
        rw [slice_append_eq (s := s3) (off := 19248) (a := 16) (b := 16), hLo, hHi, hCoinsApp]
      dsimp only [List.singleton_append, evalPromotedOps]
      have hM2Eval : envGetList (senv2.map (SymVal.eval bases)) [20, 24, 18] =
          [.int .w64 (base0 + 19296#64), .int .w64 0#64, .int .w64 1536#64] := by
        rw [envGetList_map_symVal, hM2Args]; rfl
      rw [hM2Eval]
      have hSpM2 := ptsTo_split_slice (base := base0) (s := s3) (off := 19296) (len := 1536)
        (by omega) (by omega)
      let specM2 := reencNoiseMemsetFullV4Spec 1 ((s3.drop 19296).take 1536)
      refine arm64WpFuncM_call specM2 (hCalls.memset_ok ((s3.drop 19296).take 1536))
        (F := ptsTo base0 .full (s3.take 19296) ∗ ptsTo (base0 + 20832#64) .full (s3.drop 20832) ∗ F) ?_ ?_
      · rw [hSpM2]
        simp only [specM2, reencNoiseMemsetFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
        refine AtomSep.Entails.trans ?_
          (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)))
        · sep_perm
        · refine ⟨slice_length_eq (by omega), bv64_add_off_le hAb (by decide) (by decide)⟩
      · intro retsM2
        simp only [specM2, reencNoiseMemsetFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
        refine elim_pure_1 fun hRetM2 => ?_
        subst hRetM2
        let z1536 := List.replicate 1536 (0#8)
        have hZ1536L : z1536.length = 1536 := List.length_replicate
        let s4 := sliceReplace s3 z1536 19296
        have hS4Len : s4.length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
        have hRejM2 := ptsTo_rejoin_slice (base := base0) (s := s3) (u := z1536) (off := 19296) (len := 1536)
          (by omega) (by omega) hZ1536L
        refine AtomSep.Entails.trans (Q := ptsTo base0 .full s4 ∗ F)
          (by
            have hZ : List.replicate (1536#64).toNat ((0#64).truncate 8) = z1536 := rfl
            rw [hZ, ← hRejM2]; sep_perm) ?_
        have hS4Coins : (s4.drop 19248).take 32 = coins := by
          rw [sliceReplace_drop_take_disjoint (by omega) (Or.inl (by omega)), hS3Coins]
        -- Run b224Ops3 (writes coins‖0,1,2 and zeroes 25424..25552) -> Term.br 225
        rcases b224_post_step zetasPtr x29Val (.int .w64 (base0 + 5808#64))
            (.int .w64 (base0 + 18160#64)) (.int .w64 (base0 + 19296#64)) cLo cHi hSt0 hSt1 hSt2 with
          ⟨senv3, w3, hSt3, hArgs225, hW3, hM0Lo, hM0Hi, hM0B, hM1Lo, hM1Hi, hM1B, hM2Lo, hM2Hi, hM2B⟩
        have hAppNil : b224Ops3.map PromotedOp.orig = b224Ops3.map PromotedOp.orig ++ [] := by simp
        have hCons2 : [Val.int .w64 (base0 + 19296#64)].reverse ++ senv2.map (SymVal.eval bases) =
            (.val (.int .w64 (base0 + 19296#64)) :: senv2).map (SymVal.eval bases) := rfl
        rw [hAppNil, hCons2]
        have hLoads3 : ∀ off w v,
            lookupNat [(19248, (MemW.w128, Val.v128 cLo)), (19264, (MemW.w128, Val.v128 cHi))] off = some (w, v) →
            ([] : List (Nat × Nat)).all (fun r => disjointRange r.1 r.2 off w.bytes) = true →
            off + w.bytes ≤ 25792 →
            Val.decodeLE w ((s4.drop off).take w.bytes) = v := by
          intro off w v hLk _ _
          simp only [lookupNat] at hLk
          by_cases h19248 : Nat.beq 19248 off = true
          · simp only [h19248, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLk
            have hO := Nat.beq_eq.mp h19248; subst hO; rcases hLk with ⟨rfl, rfl⟩
            have hSl : (s4.drop 19248).take 16 = leBytes128 cLo := by
              rw [leBytes128_word128OfBytesLE (by omega), ← hS4Coins, List.drop_zero,
                  List.take_take, Nat.min_eq_left (by omega)]
            rw [show (MemW.w128).bytes = 16 from rfl, hSl, ← leBytes128_eq_encodeLE, Val.decodeLE_encodeLE .w128 rfl]
          · simp only [h19248, Bool.false_eq_true, ↓reduceIte] at hLk
            by_cases h19264 : Nat.beq 19264 off = true
            · simp only [h19264, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hLk
              have hO := Nat.beq_eq.mp h19264; subst hO; rcases hLk with ⟨rfl, rfl⟩
              have hSl : (s4.drop 19264).take 16 = leBytes128 cHi := by
                rw [leBytes128_word128OfBytesLE (by omega), ← hS4Coins, List.drop_take, List.drop_drop,
                    List.take_take, Nat.min_eq_left (by omega)]
              rw [show (MemW.w128).bytes = 16 from rfl, hSl, ← leBytes128_eq_encodeLE, Val.decodeLE_encodeLE .w128 rfl]
            · simp only [h19264, Bool.false_eq_true, ↓reduceIte] at hLk; cases hLk
        refine arm64WpFuncM_of_stepStackOps (bases := bases) (base0 := base0) (len := 25792)
          rfl rfl hS4Len (by decide) hLoads3 hSt3 ?_
        dsimp only [evalPromotedOps]
        have hTerm224 : (d768Blk 224).term =
            Term.br 225 [42, 40, 29, 36, 21, 9, 102, 114, 63, 113, 37, 46, 15, 23] := rfl
        rw [hTerm224]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
        rw [envGetList_map_symVal, hArgs225]
        let s5 := applyStackWrites bases w3 s4
        have hBnd3 : ∀ wr ∈ w3, wr.1 + wr.2.1.bytes ≤ s4.length := by
          intro wr hM; have h := List.all_eq_true.mp hW3 wr hM
          simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega
        have hS5Len : s5.length = 25792 := by rw [applyStackWrites_length bases hBnd3, hS4Len]
        have hD3_lo : ∀ off len, off + len ≤ 25104 → ∀ wr ∈ w3, disjointRange wr.1 wr.2.1.bytes off len = true := by
          intro off len hLe wr hM; have h := List.all_eq_true.mp hW3 wr hM
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
        have hD2_lo : ∀ off len, off + len ≤ 19248 → ∀ wr ∈ w2, disjointRange wr.1 wr.2.1.bytes off len = true := by
          intro off len hLe wr hM; have h := List.all_eq_true.mp hW2 wr hM
          simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
        have hS5Copy : (s5.drop 5808).take 6176 = srcCpy := by
          rw [applyStackWrites_disjoint bases hBnd3 (hD3_lo 5808 6176 (by omega)),
              sliceReplace_drop_take_disjoint (by omega) (Or.inl (by omega)),
              applyStackWrites_disjoint bases hBnd2 (hD2_lo 5808 6176 (by omega)),
              sliceReplace_drop_take_disjoint (by omega) (Or.inl (by omega))]
          have h := sliceReplace_self (s := stack) (u := srcCpy) (off := 5808) (by omega)
          rw [hSrcLen] at h; exact h
        have hS5Zero : (s5.drop 18160).take 1088 = z1088 := by
          rw [applyStackWrites_disjoint bases hBnd3 (hD3_lo 18160 1088 (by omega)),
              sliceReplace_drop_take_disjoint (by omega) (Or.inl (by omega)),
              applyStackWrites_disjoint bases hBnd2 (hD2_lo 18160 1088 (by omega))]
          have h := sliceReplace_self (s := s1) (u := z1088) (off := 18160) (by omega)
          rw [hZ1088L] at h; exact h
        have hS5Coins : (s5.drop 19248).take 32 = coins := by
          rw [applyStackWrites_disjoint bases hBnd3 (hD3_lo 19248 32 (by omega)), hS4Coins]
        have hS5M0 : (s5.drop 25104).take 33 = coins ++ [0#8] := by
          have hL := applyStackWrites_lookupLastWrite bases hBnd3 hM0Lo
          have hH := applyStackWrites_lookupLastWrite bases hBnd3 hM0Hi
          have hB := applyStackWrites_lookupLastWrite bases hBnd3 hM0B
          rw [show (MemW.w128).bytes = 16 from rfl, SymVal.eval, leBytes128_eq_encodeLE] at hL hH
          rw [show (MemW.w8).bytes = 1 from rfl, SymVal.eval] at hB
          rw [slice_append_eq (s := s5) (off := 25104) (a := 16) (b := 17),
              slice_append_eq (s := s5) (off := 25120) (a := 16) (b := 1), hL, hH, hB,
              ← List.append_assoc, hCoinsApp]; rfl
        have hS5M1 : (s5.drop 25137).take 33 = coins ++ [1#8] := by
          have hL := applyStackWrites_lookupLastWrite bases hBnd3 hM1Lo
          have hH := applyStackWrites_lookupLastWrite bases hBnd3 hM1Hi
          have hB := applyStackWrites_lookupLastWrite bases hBnd3 hM1B
          rw [show (MemW.w128).bytes = 16 from rfl, SymVal.eval, leBytes128_eq_encodeLE] at hL hH
          rw [show (MemW.w8).bytes = 1 from rfl, SymVal.eval] at hB
          rw [slice_append_eq (s := s5) (off := 25137) (a := 16) (b := 17),
              slice_append_eq (s := s5) (off := 25153) (a := 16) (b := 1), hL, hH, hB,
              ← List.append_assoc, hCoinsApp]; rfl
        have hS5M2 : (s5.drop 25170).take 33 = coins ++ [2#8] := by
          have hL := applyStackWrites_lookupLastWrite bases hBnd3 hM2Lo
          have hH := applyStackWrites_lookupLastWrite bases hBnd3 hM2Hi
          have hB := applyStackWrites_lookupLastWrite bases hBnd3 hM2B
          rw [show (MemW.w128).bytes = 16 from rfl, SymVal.eval, leBytes128_eq_encodeLE] at hL hH
          rw [show (MemW.w8).bytes = 1 from rfl, SymVal.eval] at hB
          rw [slice_append_eq (s := s5) (off := 25170) (a := 16) (b := 17),
              slice_append_eq (s := s5) (off := 25186) (a := 16) (b := 1), hL, hH, hB,
              ← List.append_assoc, hCoinsApp]; rfl
        have hS5Pres : ∀ idx < 25792, ¬ reencNoiseWritten idx → s5[idx]? = stack[idx]? := by
          intro idx hIdx hNW
          have hNW2 : ¬ (5808 ≤ idx ∧ idx < 12496) := fun h => hNW (Or.inr (Or.inl h))
          have hNW3 : ¬ (18160 ≤ idx ∧ idx < 19281) := fun h => hNW (Or.inr (Or.inr (Or.inl h)))
          have hNW4 : ¬ (19296 ≤ idx ∧ idx < 22496) := fun h => hNW (Or.inr (Or.inr (Or.inr (Or.inl h))))
          have hNW7 : ¬ (25104 ≤ idx ∧ idx < 25232) := fun h =>
            hNW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
          have hNW8 : ¬ (25424 ≤ idx ∧ idx < 25552) := fun h =>
            hNW (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))
          have hD3 : ∀ wr ∈ w3, disjointRange wr.1 wr.2.1.bytes idx 1 = true := by
            intro wr hM; have h := List.all_eq_true.mp hW3 wr hM
            simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h
            rw [disjointRange_iff]; omega
          have hD2 : ∀ wr ∈ w2, disjointRange wr.1 wr.2.1.bytes idx 1 = true := by
            intro wr hM; have h := List.all_eq_true.mp hW2 wr hM
            simp only [Bool.and_eq_true, Nat.ble_eq] at h
            rw [disjointRange_iff]; omega
          have h54 : s5[idx]? = s4[idx]? := by
            have hSl := applyStackWrites_disjoint bases hBnd3 hD3
            have hG := congrArg (fun l : List (BitVec 8) => l[0]?) hSl
            simpa only [List.getElem?_take_of_lt (show 0 < 1 by decide), List.getElem?_drop, Nat.add_zero] using hG
          have h32 : s3[idx]? = s2[idx]? := by
            have hSl := applyStackWrites_disjoint bases hBnd2 hD2
            have hG := congrArg (fun l : List (BitVec 8) => l[0]?) hSl
            simpa only [List.getElem?_take_of_lt (show 0 < 1 by decide), List.getElem?_drop, Nat.add_zero] using hG
          rw [h54, sliceReplace_getElem?_outside (by omega) (by omega),
              h32, sliceReplace_getElem?_outside (by omega) (by omega),
              sliceReplace_getElem?_outside (by omega) (by omega)]
        exact hCont s5 hS5Len hS5Copy hS5Zero hS5Coins hS5M0 hS5M1 hS5M2 hS5Pres

private def b225Ops0 : List Op := (d768Blk 225).ops.take 40
private def b225Ops1 : List Op := ((d768Blk 225).ops.drop 41).take 21
private def b225OpsPost : List Op := (d768Blk 225).ops.drop 63
private def b226Ops : List Op := (d768Blk 226).ops
private def b227Ops : List Op := (d768Blk 227).ops

private theorem b225_ops_split :
    (d768Blk 225).ops =
      b225Ops0 ++ [Op.call 19 3 [33, 32, 31, 30, 20]] ++
      b225Ops1 ++ [Op.call 19 3 [12, 10, 6, 8, 4]] ++ b225OpsPost := by
  rfl

private theorem b225_pre_steps (zetasPtr x29Val : BitVec 64) (retK1 : Val) :
    ∃ senv1 w1 senv2 w2,
      stepStackOps 25792 [] b225Ops0 (b225SArgs zetasPtr x29Val).reverse [] = some (senv1, w1) ∧
      [33, 32, 31, 30, 20].map (symEnvGet senv1) =
        [.ptr 0 11984, .ptr 0 25424, .val (.int .w64 128#64), .ptr 0 24576, .val (.int .w64 128#64)] ∧
      (w1.all fun wr =>
        Nat.ble (wr.1 + wr.2.1.bytes) 25792 &&
        ((Nat.ble 11984 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 12016) ||
         (Nat.ble 20832 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 20960) ||
         (Nat.ble 24576 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 24704))) = true ∧
      lookupLastWrite w1 11984 .w64 = some (.ptr 0 25104) ∧
      lookupLastWrite w1 11992 .w64 = some (.val (.int .w64 33#64)) ∧
      lookupLastWrite w1 12000 .w64 = some (.ptr 0 25137) ∧
      lookupLastWrite w1 12008 .w64 = some (.val (.int .w64 33#64)) ∧
      stepStackOps 25792 [] b225Ops1 (.val retK1 :: senv1) [] = some (senv2, w2) ∧
      [12, 10, 6, 8, 4].map (symEnvGet senv2) =
        [.ptr 0 22528, .ptr 0 20832, .val (.int .w64 128#64), .ptr 0 11984, .val (.int .w64 128#64)] ∧
      (w2.all fun wr => Nat.ble 22528 wr.1 && Nat.ble (wr.1 + wr.2.1.bytes) 22560) = true ∧
      lookupLastWrite w2 22528 .w64 = some (.ptr 0 25170) ∧
      lookupLastWrite w2 22536 .w64 = some (.val (.int .w64 33#64)) ∧
      lookupLastWrite w2 22544 .w64 = some (.ptr 0 25170) ∧
      lookupLastWrite w2 22552 .w64 = some (.val (.int .w64 33#64)) := by
  refine ⟨_, _, _, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl
  · simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private def rodataSymMap (s : SymId) : Option SymVal :=
  if Nat.ble 24 s && Nat.ble s 45 then some (.ptr (s - 23) 0) else none

private def rodataSBuf (addr : BitVec 64) (v : BitVec 128) : SymBuf :=
  { base := addr, len := 16, dq := .discarded, cache16 := [(0, v)] }

private def rodataSBufs (symAddr : SymId → BitVec 64) (k : Cbd2K) : List SymBuf :=
  [rodataSBuf (symAddr 24) k.k4a0, rodataSBuf (symAddr 25) k.k4e0, rodataSBuf (symAddr 26) k.k4f0,
   rodataSBuf (symAddr 27) k.k500, rodataSBuf (symAddr 28) k.k510, rodataSBuf (symAddr 29) k.k520,
   rodataSBuf (symAddr 30) k.k530, rodataSBuf (symAddr 31) k.k540, rodataSBuf (symAddr 32) k.k550,
   rodataSBuf (symAddr 33) k.k560, rodataSBuf (symAddr 34) k.k570, rodataSBuf (symAddr 35) k.k580,
   rodataSBuf (symAddr 36) k.k460, rodataSBuf (symAddr 37) k.k590, rodataSBuf (symAddr 38) k.k470,
   rodataSBuf (symAddr 39) k.k5a0, rodataSBuf (symAddr 40) k.k480, rodataSBuf (symAddr 41) k.k490,
   rodataSBuf (symAddr 42) k.k4b0, rodataSBuf (symAddr 43) k.k4c0, rodataSBuf (symAddr 44) k.k4d0,
   rodataSBuf (symAddr 45) k.k5b0]

private theorem rodataSBufs_base (symAddr : SymId → BitVec 64) (k : Cbd2K) (j : Nat) (sb : SymBuf)
    (h : (rodataSBufs symAddr k)[j]? = some sb) :
    sb.base = if j < 22 then symAddr (24 + j) else 0#64 := by
  match j, h with
  | 0, h | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h | 8, h | 9, h | 10, h
  | 11, h | 12, h | 13, h | 14, h | 15, h | 16, h | 17, h | 18, h | 19, h | 20, h | 21, h =>
    cases h; rfl
  | _ + 22, h => cases h

private def rodataBufCells (envCtx : Arm64EnvCtx) : List BufCell :=
  [.init (envCtx.symAddr 24) .discarded libcrux_ml_kem_cst16_off4a0Atom.bytes,
   .init (envCtx.symAddr 25) .discarded libcrux_ml_kem_cst16_off4e0Atom.bytes,
   .init (envCtx.symAddr 26) .discarded libcrux_ml_kem_cst16_off4f0Atom.bytes,
   .init (envCtx.symAddr 27) .discarded libcrux_ml_kem_cst16_off500Atom.bytes,
   .init (envCtx.symAddr 28) .discarded libcrux_ml_kem_cst16_off510Atom.bytes,
   .init (envCtx.symAddr 29) .discarded libcrux_ml_kem_cst16_off520Atom.bytes,
   .init (envCtx.symAddr 30) .discarded libcrux_ml_kem_cst16_off530Atom.bytes,
   .init (envCtx.symAddr 31) .discarded libcrux_ml_kem_cst16_off540Atom.bytes,
   .init (envCtx.symAddr 32) .discarded libcrux_ml_kem_cst16_off550Atom.bytes,
   .init (envCtx.symAddr 33) .discarded libcrux_ml_kem_cst16_off560Atom.bytes,
   .init (envCtx.symAddr 34) .discarded libcrux_ml_kem_cst16_off570Atom.bytes,
   .init (envCtx.symAddr 35) .discarded libcrux_ml_kem_cst16_off580Atom.bytes,
   .init (envCtx.symAddr 36) .discarded libcrux_ml_kem_cst16_off460Atom.bytes,
   .init (envCtx.symAddr 37) .discarded libcrux_ml_kem_cst16_off590Atom.bytes,
   .init (envCtx.symAddr 38) .discarded libcrux_ml_kem_cst16_off470Atom.bytes,
   .init (envCtx.symAddr 39) .discarded libcrux_ml_kem_cst16_off5a0Atom.bytes,
   .init (envCtx.symAddr 40) .discarded libcrux_ml_kem_cst16_off480Atom.bytes,
   .init (envCtx.symAddr 41) .discarded libcrux_ml_kem_cst16_off490Atom.bytes,
   .init (envCtx.symAddr 42) .discarded libcrux_ml_kem_cst16_off4b0Atom.bytes,
   .init (envCtx.symAddr 43) .discarded libcrux_ml_kem_cst16_off4c0Atom.bytes,
   .init (envCtx.symAddr 44) .discarded libcrux_ml_kem_cst16_off4d0Atom.bytes,
   .init (envCtx.symAddr 45) .discarded libcrux_ml_kem_cst16_off5b0Atom.bytes]

private theorem symBuf_matches_rodata16 {addr : BitVec 64} {bs : List (BitVec 8)}
    (hLen : bs.length = 16) :
    (rodataSBuf addr (AsmCore.word128OfBytesLE bs 0)).Matches (.init addr .discarded bs) := by
  refine ⟨bs, rfl, hLen, (by show 16 ≤ 2 ^ 64; decide), (fun _ h => by cases h), ?_,
    (fun _ _ h => by cases h), (fun _ _ h _ _ => by cases h)⟩
  intro off v hLk
  simp only [rodataSBuf, lookupNat] at hLk
  by_cases h0 : Nat.beq 0 off = true
  · simp only [h0, ↓reduceIte, Option.some.injEq] at hLk
    have hO := Nat.beq_eq.mp h0; subst hO; subst hLk
    refine ⟨by omega, by show 0 + 16 ≤ 16; omega, ?_⟩
    rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hLk; cases hLk

private theorem symBuf_rodata16_eq_of_matches {addr : BitVec 64} {bs : List (BitVec 8)} {cell : BufCell}
    (hLen : bs.length = 16)
    (hM : (rodataSBuf addr (AsmCore.word128OfBytesLE bs 0)).Matches cell) :
    cell = .init addr .discarded bs := by
  rcases hM with ⟨bs', rfl, hL', _, _, hC16, _, _⟩
  dsimp only [rodataSBuf] at hL' ⊢
  have h0 := (hC16 0 (AsmCore.word128OfBytesLE bs 0) rfl).2.2
  rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, List.take_of_length_le (by omega),
      List.drop_zero, List.take_of_length_le (by omega)] at h0
  rw [h0]

private def rodataSpec (envCtx : Arm64EnvCtx) : List (BitVec 64 × List (BitVec 8)) :=
  [(envCtx.symAddr 24, libcrux_ml_kem_cst16_off4a0Atom.bytes),
   (envCtx.symAddr 25, libcrux_ml_kem_cst16_off4e0Atom.bytes),
   (envCtx.symAddr 26, libcrux_ml_kem_cst16_off4f0Atom.bytes),
   (envCtx.symAddr 27, libcrux_ml_kem_cst16_off500Atom.bytes),
   (envCtx.symAddr 28, libcrux_ml_kem_cst16_off510Atom.bytes),
   (envCtx.symAddr 29, libcrux_ml_kem_cst16_off520Atom.bytes),
   (envCtx.symAddr 30, libcrux_ml_kem_cst16_off530Atom.bytes),
   (envCtx.symAddr 31, libcrux_ml_kem_cst16_off540Atom.bytes),
   (envCtx.symAddr 32, libcrux_ml_kem_cst16_off550Atom.bytes),
   (envCtx.symAddr 33, libcrux_ml_kem_cst16_off560Atom.bytes),
   (envCtx.symAddr 34, libcrux_ml_kem_cst16_off570Atom.bytes),
   (envCtx.symAddr 35, libcrux_ml_kem_cst16_off580Atom.bytes),
   (envCtx.symAddr 36, libcrux_ml_kem_cst16_off460Atom.bytes),
   (envCtx.symAddr 37, libcrux_ml_kem_cst16_off590Atom.bytes),
   (envCtx.symAddr 38, libcrux_ml_kem_cst16_off470Atom.bytes),
   (envCtx.symAddr 39, libcrux_ml_kem_cst16_off5a0Atom.bytes),
   (envCtx.symAddr 40, libcrux_ml_kem_cst16_off480Atom.bytes),
   (envCtx.symAddr 41, libcrux_ml_kem_cst16_off490Atom.bytes),
   (envCtx.symAddr 42, libcrux_ml_kem_cst16_off4b0Atom.bytes),
   (envCtx.symAddr 43, libcrux_ml_kem_cst16_off4c0Atom.bytes),
   (envCtx.symAddr 44, libcrux_ml_kem_cst16_off4d0Atom.bytes),
   (envCtx.symAddr 45, libcrux_ml_kem_cst16_off5b0Atom.bytes)]

private theorem symBufsMatch_rodata_list :
    ∀ (xs : List (BitVec 64 × List (BitVec 8))),
      (xs.map Prod.snd).all (fun bs => decide (bs.length = 16)) = true →
      SymBufsMatch (xs.map fun p => rodataSBuf p.1 (AsmCore.word128OfBytesLE p.2 0))
        (xs.map fun p => .init p.1 .discarded p.2)
  | [], _ => symBufsMatch_nil
  | (a, bs) :: rest, hAll => by
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hAll
      exact symBufsMatch_cons (symBuf_matches_rodata16 hAll.1) (symBufsMatch_rodata_list rest hAll.2)

private theorem symBufsMatch_rodata_list_eq :
    ∀ (xs : List (BitVec 64 × List (BitVec 8))) {m : BufMem},
      (xs.map Prod.snd).all (fun bs => decide (bs.length = 16)) = true →
      SymBufsMatch (xs.map fun p => rodataSBuf p.1 (AsmCore.word128OfBytesLE p.2 0)) m →
      m = xs.map fun p => .init p.1 .discarded p.2
  | [], _, _, hM => symBufsMatch_nil_elim hM
  | (a, bs) :: rest, m, hAll, hM => by
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hAll
      rcases symBufsMatch_cons_elim hM with ⟨c, m', rfl, hC, hRest⟩
      rw [symBuf_rodata16_eq_of_matches hAll.1 hC, symBufsMatch_rodata_list_eq rest hAll.2 hRest]
      rfl

private theorem symBufsMatch_rodata (envCtx : Arm64EnvCtx) :
    SymBufsMatch (rodataSBufs envCtx.symAddr cbd2KActual) (rodataBufCells envCtx) :=
  symBufsMatch_rodata_list (rodataSpec envCtx) (by dsimp only [rodataSpec, List.map]; decide)

private theorem symBufsMatch_rodata_eq (envCtx : Arm64EnvCtx) {m : BufMem}
    (hM : SymBufsMatch (rodataSBufs envCtx.symAddr cbd2KActual) m) :
    m = rodataBufCells envCtx :=
  symBufsMatch_rodata_list_eq (rodataSpec envCtx) (by dsimp only [rodataSpec, List.map]; decide) hM

private theorem rodata_eq (envCtx : Arm64EnvCtx) (base0 : BitVec 64) (s : List (BitVec 8)) (F : SepProp) :
    (interpBufMem arm64V4Arch.logic (.init base0 .full s :: rodataBufCells envCtx) ∗ F) =
      (ptsTo base0 .full s ∗ decaps768ReencNoiseRodataSep envCtx ∗ F) := by
  dsimp only [interpBufMem, interpBufCell, rodataBufCells, decaps768ReencNoiseRodataSep,
    arm64V4Arch, AtomSep.IPM.instIpmLogicAtomSep]
  simp only [AtomSep.sepConj_emp, AtomSep.sepConj_assoc]

private theorem rodata_enter (envCtx : Arm64EnvCtx) (base0 : BitVec 64) (s : List (BitVec 8)) (F : SepProp) :
    (ptsTo base0 .full s ∗ decaps768ReencNoiseRodataSep envCtx ∗ F) ⊢
      (interpBufMem arm64V4Arch.logic (.init base0 .full s :: rodataBufCells envCtx) ∗ F) := by
  rw [rodata_eq]; exact AtomSep.Entails.refl _

private theorem rodata_exit (envCtx : Arm64EnvCtx) (base0 : BitVec 64) (s : List (BitVec 8)) (F : SepProp) :
    (interpBufMem arm64V4Arch.logic (.init base0 .full s :: rodataBufCells envCtx) ∗ F) ⊢
      (ptsTo base0 .full s ∗ decaps768ReencNoiseRodataSep envCtx ∗ F) := by
  rw [rodata_eq]; exact AtomSep.Entails.refl _

private def isB225PostCbdWritten16 (off : Nat) : Bool :=
  Nat.beq (off % 16) 0 &&
  ((Nat.ble 2032 off && Nat.blt off 2384) ||
   (Nat.ble 22528 off && Nat.blt off 22912))

private theorem isB225PostCbdWritten16_sound {off : Nat} (h : isB225PostCbdWritten16 off = true) :
    off % 16 = 0 ∧ ∀ j < 16, (2032 ≤ off + j ∧ off + j < 2384) ∨ (22528 ≤ off + j ∧ off + j < 22912) := by
  simp only [isB225PostCbdWritten16, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
  exact ⟨h.1, fun j hj => by omega⟩

private theorem b225_post_b226_b227_step (base0 zetasPtr x29Val : BitVec 64)
    (symAddr : SymId → BitVec 64) (retK1 retK2 : Val) (f : Nat → BitVec 128) (k : Cbd2K)
    {senv1 senv2 : List SymVal} {w1 w2 : List (Nat × MemW × SymVal)}
    (h1 : stepStackOps 25792 [] b225Ops0 (b225SArgs zetasPtr x29Val).reverse [] = some (senv1, w1))
    (h2 : stepStackOps 25792 [] b225Ops1 (.val retK1 :: senv1) [] = some (senv2, w2)) :
    let sb0 : SymBuf := { base := base0, len := 25792, dq := .full, chunk16 := some f }
    let rbufs := rodataSBufs symAddr k
    ∃ senv225 sb0_225 senv226 sb0_226 senv227 sb0_227,
      stepMlKemOpsFast rodataSymMap allocaMap0 b225OpsPost (.val retK2 :: senv2) (sb0 :: rbufs) =
        some (senv225, sb0_225 :: rbufs) ∧
      stepMlKemOpsFast rodataSymMap allocaMap0 b226Ops
        ([61, 58, 55, 27, 1, 118, 117, 21, 115, 32, 4, 29, 7, 67, 64, 49, 46, 43, 40].map
          (symEnvGet senv225)).reverse (sb0_225 :: rbufs) =
        some (senv226, sb0_226 :: rbufs) ∧
      stepMlKemOpsFast rodataSymMap allocaMap0 b227Ops
        ([45, 24, 169, 168, 167, 166, 165, 32, 0, 164, 6, 78, 64, 130, 163, 12, 2, 67, 59,
          19, 14, 37, 82, 34, 161, 91, 47, 160, 136, 50, 4, 156, 155, 154].map
          (symEnvGet senv226)).reverse (sb0_226 :: rbufs) =
        some (senv227, sb0_227 :: rbufs) ∧
      [127, 126, 125, 123, 122, 30, 120, 119, 118, 14, 48, 112, 111, 106, 5, 39, 82, 80,
       78, 68, 66, 98, 97, 84, 70, 57, 92].map (symEnvGet senv227) =
        b228SArgs (.ptr 0 22528) (.ptr 0 19312) (.val (.int .w64 zetasPtr))
          (.val (.int .w64 x29Val)) 0#64 nttCActual ∧
      sb0_227.base = base0 ∧ sb0_227.len = 25792 ∧ sb0_227.dq = .full ∧ sb0_227.chunk16 = some f ∧
      (sb0_227.cache16.all fun p => isB225PostCbdWritten16 p.1) = true ∧
      ((List.range 8).map fun m => lookupNat sb0_227.cache16 (22528 + 16 * m)) =
        ((List.range 8).map fun m => some (f (1589 + m))) ∧
      ((List.range 8).map fun m => lookupNat sb0_227.cache16 (22656 + 16 * m)) =
        ((List.range 8).map fun m => some (f (1536 + m))) ∧
      ((List.range 8).map fun m => lookupNat sb0_227.cache16 (22784 + 16 * m)) =
        ((List.range 8).map fun m => some (f (1302 + m))) ∧
      ((cbd2SpillCacheK k).map fun p => lookupNat sb0_227.cache16 p.1) =
        ((cbd2SpillCacheK k).map fun p => some p.2) := by
  injection h1 with hp1; injection hp1 with hs1 _; subst hs1
  injection h2 with hp2; injection hp2 with hs2 _; subst hs2
  intro sb0 rbufs
  apply exists_senv3_of_fe
  simp only [d768EnvGet_toList]
  refine ⟨_, _, _, _, _, _, stepMlKemOpsFast_ofList_of_FE rfl, stepMlKemOpsFast_ofArgs_of_FE rfl,
    stepMlKemOpsFast_ofArgs_of_FE rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp only [List.all_cons, List.all_nil, Bool.and_true]; rfl

private theorem decaps768V5_b225_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {stack coins : List (BitVec 8)} {zetasPtr x29Val : BitVec 64}
    {regs : RegEnv} {F : SepProp}
    (hCalls : Decaps768ReencNoiseCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hStackLen : stack.length = 25792)
    (hCoinsLen : coins.length = 32)
    (hM0 : (stack.drop 25104).take 33 = coins ++ [0#8])
    (hM1 : (stack.drop 25137).take 33 = coins ++ [1#8])
    (hM2 : (stack.drop 25170).take 33 = coins ++ [2#8])
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25792 →
      cbd2CstInStack stack' →
      (stack'.drop 22528).take 128 = shake256List 128 (coins ++ [0#8]) →
      (stack'.drop 22656).take 128 = shake256List 128 (coins ++ [1#8]) →
      (stack'.drop 22784).take 128 = shake256List 128 (coins ++ [2#8]) →
      (∀ idx < 25792,
        ¬ (2032 ≤ idx ∧ idx < 2384) → ¬ (11984 ≤ idx ∧ idx < 12112) →
        ¬ (20832 ≤ idx ∧ idx < 20960) → ¬ (22528 ≤ idx ∧ idx < 22912) →
        ¬ (24576 ≤ idx ∧ idx < 24704) → ¬ (25424 ≤ idx ∧ idx < 25552) →
        stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ decaps768ReencNoiseRodataSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 228
          ((b228SArgs (.val (.int .w64 (ab 0 + 22528#64))) (.val (.int .w64 (ab 0 + 19312#64)))
            (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val)) 0#64 nttCActual).map
            (SymVal.eval (fun _ => ab 0))) regs) :
    (ptsTo (ab 0) .full stack ∗ decaps768ReencNoiseRodataSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 225
        ((b225SArgs zetasPtr x29Val).map
          (SymVal.eval (fun j => match j with | 0 => ab 0 | _ => 0#64))) regs := by
  let base0 := ab 0
  let bases0 : Nat → BitVec 64 := fun j => match j with | 0 => base0 | _ => 0#64
  let basesR : Nat → BitVec 64 := fun j =>
    match j with
    | 0 => base0
    | n + 1 => if n < 22 then envCtx.symAddr (24 + n) else 0#64
  have hBlk225 : mlkemV5Decaps768_l1.blocks[225]? = some (d768Blk 225) := d768Blk_lookup (by decide)
  have hBlk226 : mlkemV5Decaps768_l1.blocks[226]? = some (d768Blk 226) := d768Blk_lookup (by decide)
  have hBlk227 : mlkemV5Decaps768_l1.blocks[227]? = some (d768Blk 227) := d768Blk_lookup (by decide)
  let msg0 := coins ++ [0#8]
  let msg1 := coins ++ [1#8]
  let msg2 := coins ++ [2#8]
  have hM0L : msg0.length = 33 := by simp [msg0, hCoinsLen]
  have hM1L : msg1.length = 33 := by simp [msg1, hCoinsLen]
  have hM2L : msg2.length = 33 := by simp [msg2, hCoinsLen]
  let sha0 := shake256List 128 msg0
  let sha1 := shake256List 128 msg1
  let sha2 := shake256List 128 msg2
  have hSh0L : sha0.length = 128 := shake256List_length 128 msg0
  have hSh1L : sha1.length = 128 := shake256List_length 128 msg1
  have hSh2L : sha2.length = 128 := shake256List_length 128 msg2
  let FR := decaps768ReencNoiseRodataSep envCtx ∗ F
  -- Enter b225, run b225Ops0, call keccak2(11984, 25424, 128, 24576, 128)
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768_local)
  rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 225 hBlk225, promoteBlock_keptAllocaPlan_ops,
      b225_ops_split]
  simp only [List.map_append, List.map_singleton, List.append_assoc]
  rw [← List.map_reverse]
  rcases b225_pre_steps zetasPtr x29Val (.int .w64 0#64) with
    ⟨senv1, w1, _, _, hPre1, hK1Args, hW1, hD1_0, hD1_1, hD1_2, hD1_3, _, _, _, _, _, _, _⟩
  refine arm64WpFuncM_of_stepStackOps (bases := bases0) (base0 := base0) (len := 25792)
    rfl rfl hStackLen (by decide) (fun _ _ _ h => by cases h) hPre1 ?_
  let s1 := applyStackWrites bases0 w1 stack
  have hBnd1 : ∀ wr ∈ w1, wr.1 + wr.2.1.bytes ≤ stack.length := by
    intro wr hM; have h := List.all_eq_true.mp hW1 wr hM
    simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega
  have hS1Len : s1.length = 25792 := by rw [applyStackWrites_length bases0 hBnd1, hStackLen]
  have hD1_msgs : ∀ off len, 25104 ≤ off → ∀ wr ∈ w1, disjointRange wr.1 wr.2.1.bytes off len = true := by
    intro off len hGe wr hM; have h := List.all_eq_true.mp hW1 wr hM
    simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
  have hS1M0 : (s1.drop 25104).take 33 = msg0 := by
    rw [applyStackWrites_disjoint bases0 hBnd1 (hD1_msgs 25104 33 (by omega)), hM0]
  have hS1M1 : (s1.drop 25137).take 33 = msg1 := by
    rw [applyStackWrites_disjoint bases0 hBnd1 (hD1_msgs 25137 33 (by omega)), hM1]
  have hS1M2 : (s1.drop 25170).take 33 = msg2 := by
    rw [applyStackWrites_disjoint bases0 hBnd1 (hD1_msgs 25170 33 (by omega)), hM2]
  have hS1Desc1 : (s1.drop 11984).take 32 =
      keccakSlicePairBytes (base0 + 25104#64) 33 (base0 + 25137#64) 33 := by
    have h0 := applyStackWrites_lookupLastWrite bases0 hBnd1 hD1_0
    have h1 := applyStackWrites_lookupLastWrite bases0 hBnd1 hD1_1
    have h2 := applyStackWrites_lookupLastWrite bases0 hBnd1 hD1_2
    have h3 := applyStackWrites_lookupLastWrite bases0 hBnd1 hD1_3
    rw [show (MemW.w64).bytes = 8 from rfl] at h0 h1 h2 h3
    rw [slice_append_eq (s := s1) (off := 11984) (a := 8) (b := 24),
        slice_append_eq (s := s1) (off := 11992) (a := 8) (b := 16),
        slice_append_eq (s := s1) (off := 12000) (a := 8) (b := 8), h0, h1, h2, h3]
    rfl
  dsimp only [List.singleton_append, evalPromotedOps]
  have hK1Eval : envGetList (senv1.map (SymVal.eval bases0)) [33, 32, 31, 30, 20] =
      [.int .w64 (base0 + 11984#64), .int .w64 (base0 + 25424#64), .int .w64 128#64,
       .int .w64 (base0 + 24576#64), .int .w64 128#64] := by
    rw [envGetList_map_symVal, hK1Args]; rfl
  rw [hK1Eval]
  have hSp5 := ptsTo_split_5 (base := base0) (s := s1)
    (o1 := 11984) (l1 := 32) (o2 := 24576) (l2 := 128)
    (o3 := 25104) (l3 := 33) (o4 := 25137) (l4 := 33) (o5 := 25424) (l5 := 128)
    (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
  let specK1 := reencNoiseKeccak136_1fFullV4Spec 3 128 .full .full .full
    (base0 + 25104#64) (base0 + 25137#64) msg0 msg1 ((s1.drop 25424).take 128) ((s1.drop 24576).take 128)
  refine arm64WpFuncM_call specK1
    (hCalls.keccak1f_ok 128 (base0 + 25104#64) (base0 + 25137#64) msg0 msg1 _ _)
    (F := ptsTo base0 .full (s1.take 11984) ∗
          ptsTo (base0 + 12016#64) .full ((s1.drop 12016).take 12560) ∗
          ptsTo (base0 + 24704#64) .full ((s1.drop 24704).take 400) ∗
          ptsTo (base0 + 25137#64) .full ((s1.drop 25137).take 0) ∗
          ptsTo (base0 + 25170#64) .full ((s1.drop 25170).take 254) ∗
          ptsTo (base0 + 25552#64) .full (s1.drop 25552) ∗ FR) ?_ ?_
  · rw [hSp5, hS1Desc1, hS1M0, hS1M1]
    simp only [specK1, reencNoiseKeccak136_1fFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine AtomSep.Entails.trans ?_
      (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)))
    · dsimp only [FR]; rw [hM0L, hM1L]; sep_perm
    · refine ⟨Or.inr trivial, trivial, trivial, by omega, by omega,
        bv64_add_off_le hAb (by omega) (by decide),
        bv64_add_off_le hAb (by omega) (by decide),
        slice_length_eq (by omega), slice_length_eq (by omega)⟩
  · intro retsK1
    simp only [specK1, reencNoiseKeccak136_1fFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
    refine elim_pure_5 fun hRetK1 => ?_
    rcases List.length_eq_one_iff.mp hRetK1 with ⟨retK1, rfl⟩
    let s2 := sliceReplace (sliceReplace s1 sha1 24576) sha0 25424
    have hRej5 := ptsTo_rejoin_5 (base := base0) (s := s1)
      (u1 := keccakSlicePairBytes (base0 + 25104#64) msg0.length (base0 + 25137#64) msg1.length)
      (u2 := sha1) (u3 := msg0) (u4 := msg1) (u5 := sha0)
      (o1 := 11984) (l1 := 32) (o2 := 24576) (l2 := 128)
      (o3 := 25104) (l3 := 33) (o4 := 25137) (l4 := 33) (o5 := 25424) (l5 := 128)
      (by decide) (by decide) (by decide) (by decide) (by omega) (by omega)
      (by simp) hSh1L hM0L hM1L hSh0L
    have hS2Eq :
        sliceReplace (sliceReplace (sliceReplace (sliceReplace
          (sliceReplace s1 (keccakSlicePairBytes (base0 + 25104#64) msg0.length (base0 + 25137#64) msg1.length) 11984)
          sha1 24576) msg0 25104) msg1 25137) sha0 25424 = s2 := by
      have h1 : sliceReplace s1 (keccakSlicePairBytes (base0 + 25104#64) msg0.length (base0 + 25137#64) msg1.length) 11984 = s1 := by
        rw [hM0L, hM1L, ← hS1Desc1]; exact sliceReplace_eq_self (by omega)
      rw [h1]
      have h1L : (sliceReplace s1 sha1 24576).length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
      have h2 : sliceReplace (sliceReplace s1 sha1 24576) msg0 25104 = sliceReplace s1 sha1 24576 := by
        have hSame : ((sliceReplace s1 sha1 24576).drop 25104).take 33 = msg0 := by
          rw [sliceReplace_drop_take_disjoint (by omega) (by omega), hS1M0]
        rw [← hSame]; exact sliceReplace_eq_self (by omega)
      rw [h2]
      have h3 : sliceReplace (sliceReplace s1 sha1 24576) msg1 25137 = sliceReplace s1 sha1 24576 := by
        have hSame : ((sliceReplace s1 sha1 24576).drop 25137).take 33 = msg1 := by
          rw [sliceReplace_drop_take_disjoint (by omega) (by omega), hS1M1]
        rw [← hSame]; exact sliceReplace_eq_self (by omega)
      rw [h3]
    rw [hS2Eq] at hRej5
    have hS2Len : s2.length = 25792 := by
      have h1L : (sliceReplace s1 sha1 24576).length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
      rw [sliceReplace_length (by omega), h1L]
    refine AtomSep.Entails.trans (Q := ptsTo base0 .full s2 ∗ FR) (by rw [← hRej5]; sep_perm) ?_
    -- Run b225Ops1, call keccak1(22528, 20832, 128, 11984, 128)
    rcases b225_pre_steps zetasPtr x29Val retK1 with
      ⟨senv1', w1', senv2, w2, hPre1', _, _, _, _, _, _, hPre2, hK2Args, hW2, hD2_0, hD2_1, hD2_2, hD2_3⟩
    have hEq1 : senv1' = senv1 := by
      rw [hPre1] at hPre1'; injection hPre1' with hP; injection hP with h1 _; exact h1.symm
    subst senv1'
    have hConsK1 : [retK1].reverse ++ senv1.map (SymVal.eval bases0) =
        (.val retK1 :: senv1).map (SymVal.eval bases0) := rfl
    rw [hConsK1]
    refine arm64WpFuncM_of_stepStackOps (bases := bases0) (base0 := base0) (len := 25792)
      rfl rfl hS2Len (by decide) (fun _ _ _ h => by cases h) hPre2 ?_
    let s3 := applyStackWrites bases0 w2 s2
    have hBnd2 : ∀ wr ∈ w2, wr.1 + wr.2.1.bytes ≤ s2.length := by
      intro wr hM; have h := List.all_eq_true.mp hW2 wr hM
      simp only [Bool.and_eq_true, Nat.ble_eq] at h; omega
    have hS3Len : s3.length = 25792 := by rw [applyStackWrites_length bases0 hBnd2, hS2Len]
    have hD2_out : ∀ off len, (off + len ≤ 22528 ∨ 22560 ≤ off) →
        ∀ wr ∈ w2, disjointRange wr.1 wr.2.1.bytes off len = true := by
      intro off len hDis wr hM; have h := List.all_eq_true.mp hW2 wr hM
      simp only [Bool.and_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
    have hS3M2 : (s3.drop 25170).take 33 = msg2 := by
      have h1L : (sliceReplace s1 sha1 24576).length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
      rw [applyStackWrites_disjoint bases0 hBnd2 (hD2_out 25170 33 (by omega)),
          sliceReplace_drop_take_disjoint (by omega) (by omega),
          sliceReplace_drop_take_disjoint (by omega) (by omega), hS1M2]
    have hS3Desc2 : (s3.drop 22528).take 32 =
        keccakSlicePairBytes (base0 + 25170#64) 33 (base0 + 25170#64) 33 := by
      have h0 := applyStackWrites_lookupLastWrite bases0 hBnd2 hD2_0
      have h1 := applyStackWrites_lookupLastWrite bases0 hBnd2 hD2_1
      have h2 := applyStackWrites_lookupLastWrite bases0 hBnd2 hD2_2
      have h3 := applyStackWrites_lookupLastWrite bases0 hBnd2 hD2_3
      rw [show (MemW.w64).bytes = 8 from rfl] at h0 h1 h2 h3
      rw [slice_append_eq (s := s3) (off := 22528) (a := 8) (b := 24),
          slice_append_eq (s := s3) (off := 22536) (a := 8) (b := 16),
          slice_append_eq (s := s3) (off := 22544) (a := 8) (b := 8), h0, h1, h2, h3]
      rfl
    dsimp only [List.singleton_append, evalPromotedOps]
    have hK2Eval : envGetList (senv2.map (SymVal.eval bases0)) [12, 10, 6, 8, 4] =
        [.int .w64 (base0 + 22528#64), .int .w64 (base0 + 20832#64), .int .w64 128#64,
         .int .w64 (base0 + 11984#64), .int .w64 128#64] := by
      rw [envGetList_map_symVal, hK2Args]; rfl
    rw [hK2Eval]
    have hSp4 := ptsTo_split_4 (base := base0) (s := s3)
      (o1 := 11984) (l1 := 128) (o2 := 20832) (l2 := 128)
      (o3 := 22528) (l3 := 32) (o4 := 25170) (l4 := 33)
      (by decide) (by decide) (by decide) (by omega) (by omega)
    let specK2 := reencNoiseKeccak136_1fSingleFullV4Spec 3 128 .full .full (base0 + 25170#64)
      msg2 ((s3.drop 20832).take 128) ((s3.drop 11984).take 128)
    refine arm64WpFuncM_call specK2 (hCalls.keccak1fSingle_ok 128 (base0 + 25170#64) msg2 _ _)
      (F := ptsTo base0 .full (s3.take 11984) ∗
            ptsTo (base0 + 12112#64) .full ((s3.drop 12112).take 8720) ∗
            ptsTo (base0 + 20960#64) .full ((s3.drop 20960).take 1568) ∗
            ptsTo (base0 + 22560#64) .full ((s3.drop 22560).take 2610) ∗
            ptsTo (base0 + 25203#64) .full (s3.drop 25203) ∗ FR) ?_ ?_
    · rw [hSp4, hS3Desc2, hS3M2]
      simp only [specK2, reencNoiseKeccak136_1fSingleFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
      refine AtomSep.Entails.trans ?_
        (AtomSep.sepConj_mono_left _ (AtomSep.pure_sepConj_intro_left ?_ (AtomSep.Entails.refl _)))
      · rw [hM2L]; sep_perm
      · refine ⟨Or.inr trivial, trivial, trivial, by omega,
          bv64_add_off_le hAb (by omega) (by decide),
          slice_length_eq (by omega), slice_length_eq (by omega)⟩
    · intro retsK2
      simp only [specK2, reencNoiseKeccak136_1fSingleFullV4Spec, List.getD_cons_zero, List.getD_cons_succ, Val.as64]
      refine elim_pure_4 fun hRetK2 => ?_
      rcases List.length_eq_one_iff.mp hRetK2 with ⟨retK2, rfl⟩
      let s4 := sliceReplace (sliceReplace s3 sha2 11984) sha2 20832
      have hRej4 := ptsTo_rejoin_4 (base := base0) (s := s3)
        (u1 := sha2) (u2 := sha2)
        (u3 := keccakSlicePairBytes (base0 + 25170#64) msg2.length (base0 + 25170#64) msg2.length)
        (u4 := msg2)
        (o1 := 11984) (l1 := 128) (o2 := 20832) (l2 := 128)
        (o3 := 22528) (l3 := 32) (o4 := 25170) (l4 := 33)
        (by decide) (by decide) (by decide) (by omega) (by omega)
        hSh2L hSh2L (by simp) hM2L
      have hS4Eq :
          sliceReplace (sliceReplace (sliceReplace (sliceReplace s3 sha2 11984) sha2 20832)
            (keccakSlicePairBytes (base0 + 25170#64) msg2.length (base0 + 25170#64) msg2.length) 22528)
            msg2 25170 = s4 := by
        have h1L : (sliceReplace s3 sha2 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
        have h2L : s4.length = 25792 := by rw [sliceReplace_length (by omega), h1L]
        have h3 : sliceReplace s4
            (keccakSlicePairBytes (base0 + 25170#64) msg2.length (base0 + 25170#64) msg2.length) 22528 = s4 := by
          have hSame : (s4.drop 22528).take 32 =
              keccakSlicePairBytes (base0 + 25170#64) msg2.length (base0 + 25170#64) msg2.length := by
            rw [sliceReplace_drop_take_disjoint (by omega) (by omega),
                sliceReplace_drop_take_disjoint (by omega) (by omega), hM2L, hS3Desc2]
          rw [← hSame]; exact sliceReplace_eq_self (by omega)
        rw [h3]
        have h4 : sliceReplace s4 msg2 25170 = s4 := by
          have hSame : (s4.drop 25170).take 33 = msg2 := by
            rw [sliceReplace_drop_take_disjoint (by omega) (by omega),
                sliceReplace_drop_take_disjoint (by omega) (by omega), hS3M2]
          rw [← hSame]; exact sliceReplace_eq_self (by omega)
        rw [h4]
      rw [hS4Eq] at hRej4
      have hS4Len : s4.length = 25792 := by
        have h1L : (sliceReplace s3 sha2 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
        rw [sliceReplace_length (by omega), h1L]
      have hS4Sha0 : (s4.drop 25424).take 128 = sha0 := by
        have h1L : (sliceReplace s3 sha2 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
        have h2L : (sliceReplace s1 sha1 24576).length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
        rw [sliceReplace_drop_take_disjoint (by omega) (by omega),
            sliceReplace_drop_take_disjoint (by omega) (by omega),
            applyStackWrites_disjoint bases0 hBnd2 (hD2_out 25424 128 (by omega))]
        simpa [hSh0L] using sliceReplace_self (s := sliceReplace s1 sha1 24576) (u := sha0) (off := 25424) (by omega)
      have hS4Sha1 : (s4.drop 24576).take 128 = sha1 := by
        have h1L : (sliceReplace s3 sha2 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
        have h2L : (sliceReplace s1 sha1 24576).length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
        rw [sliceReplace_drop_take_disjoint (by omega) (by omega),
            sliceReplace_drop_take_disjoint (by omega) (by omega),
            applyStackWrites_disjoint bases0 hBnd2 (hD2_out 24576 128 (by omega)),
            sliceReplace_drop_take_disjoint (by omega) (by omega)]
        simpa [hSh1L] using sliceReplace_self (s := s1) (u := sha1) (off := 24576) (by omega)
      have hS4Sha2 : (s4.drop 20832).take 128 = sha2 := by
        have h1L : (sliceReplace s3 sha2 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
        simpa [s4, hSh2L] using sliceReplace_self (s := sliceReplace s3 sha2 11984) (u := sha2) (off := 20832) (by omega)
      have hS4Pres : ∀ idx < 25792,
          ¬ (11984 ≤ idx ∧ idx < 12112) → ¬ (20832 ≤ idx ∧ idx < 20960) →
          ¬ (22528 ≤ idx ∧ idx < 22560) → ¬ (24576 ≤ idx ∧ idx < 24704) →
          ¬ (25424 ≤ idx ∧ idx < 25552) → s4[idx]? = stack[idx]? := by
        intro idx hIdx hN1 hN2 hN3 hN4 hN5
        have h1L : (sliceReplace s3 sha2 11984).length = 25792 := by rw [sliceReplace_length (by omega), hS3Len]
        have h2L : (sliceReplace s1 sha1 24576).length = 25792 := by rw [sliceReplace_length (by omega), hS1Len]
        have hD1 : ∀ wr ∈ w1, disjointRange wr.1 wr.2.1.bytes idx 1 = true := by
          intro wr hM; have h := List.all_eq_true.mp hW1 wr hM
          simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at h; rw [disjointRange_iff]; omega
        have h32 : s3[idx]? = s2[idx]? := by
          have hSl := applyStackWrites_disjoint bases0 hBnd2 (hD2_out idx 1 (by omega))
          have hG := congrArg (fun l : List (BitVec 8) => l[0]?) hSl; simpa using hG
        have h10 : s1[idx]? = stack[idx]? := by
          have hSl := applyStackWrites_disjoint bases0 hBnd1 hD1
          have hG := congrArg (fun l : List (BitVec 8) => l[0]?) hSl; simpa using hG
        rw [sliceReplace_getElem?_outside (by omega) (by omega),
            sliceReplace_getElem?_outside (by omega) (by omega), h32,
            sliceReplace_getElem?_outside (by omega) (by omega),
            sliceReplace_getElem?_outside (by omega) (by omega), h10]
      -- Step b225OpsPost + b226Ops + b227Ops with 23 buffers (stack + 22 rodata atoms) -> b228
      let f4 := fun k => AsmCore.word128OfBytesLE s4 (16 * k)
      rcases b225_post_b226_b227_step base0 zetasPtr x29Val envCtx.symAddr retK1 retK2 f4 cbd2KActual
          hPre1' hPre2 with
        ⟨senv225, sb0_225, senv226, sb0_226, senv227, sb0_227,
         hSt225, hSt226, hSt227, hArgs228, hB27, hL27, hD27, hCh27, hW27, hCp0, hCp1, hCp2, hCstLk⟩
      let sb0_init : SymBuf := { base := base0, len := 25792, dq := .full, chunk16 := some f4 }
      have hM4 : SymBufsMatch (sb0_init :: rodataSBufs envCtx.symAddr cbd2KActual)
          (.init base0 .full s4 :: rodataBufCells envCtx) :=
        symBufsMatch_cons (symBuf_matches_chunk16 (by decide) hS4Len) (symBufsMatch_rodata envCtx)
      have hB4 : ∀ j sb, (sb0_init :: rodataSBufs envCtx.symAddr cbd2KActual)[j]? = some sb → sb.base = basesR j := by
        intro j sb h
        rcases j with _ | j; · cases h; rfl
        exact rodataSBufs_base envCtx.symAddr cbd2KActual j sb h
      have hAllocaR : ∀ slot sv, allocaMap0 slot = some sv → sv.eval basesR = .int .w64 (ab slot) := by
        intro slot sv h; cases slot with | zero => cases h; rfl | succ _ => cases h
      have hSymR : ∀ (s : Nat) sv, rodataSymMap s = some sv → sv.eval basesR = .int .w64 (envCtx.symAddr s) := by
        intro s sv h
        simp only [rodataSymMap] at h
        split at h
        · rename_i hRng; cases h
          simp only [Bool.and_eq_true, Nat.ble_eq] at hRng
          have hSub : s - 23 = (s - 24) + 1 := by omega
          have hLt : s - 24 < 22 := by omega
          have hAdd : 24 + (s - 24) = s := by omega
          simp only [SymVal.eval, basesR, hSub, hLt, ↓reduceIte, hAdd]
        · cases h
      have hEnv2Eq : senv2.map (SymVal.eval bases0) = senv2.map (SymVal.eval basesR) := by
        have hPtr0 : ∀ sv ∈ senv2, sv.eval bases0 = sv.eval basesR := by
          intro sv hM
          -- Every SymVal in senv2 only references buffer 0 (bases0 0 = base0 = basesR 0)
          have hAll0 : (senv2.all fun x => match x with | .val _ => true | .ptr 0 _ => true | _ => false) = true := by
            injection hPre1' with hp1; injection hp1 with hs1 _; subst hs1
            injection hPre2 with hp2; injection hp2 with hs2 _; subst hs2
            rfl
          have hx := List.all_eq_true.mp hAll0 sv hM
          cases sv with
          | val _ => rfl
          | ptr i off => cases i with | zero => cases off <;> simp [SymVal.eval, bases0, basesR] | succ _ => cases hx
          | ptrPage _ _ => cases hx
          | ptrPageOff _ _ => cases hx
        exact List.map_congr_left hPtr0
      refine AtomSep.Entails.trans (Q := interpBufMem arm64V4Arch.logic (.init base0 .full s4 :: rodataBufCells envCtx) ∗ F)
        (AtomSep.Entails.trans (by rw [← hRej4]; dsimp only [FR]; sep_perm) (rodata_enter envCtx base0 s4 F)) ?_
      have hAppNil225 : b225OpsPost.map PromotedOp.orig = b225OpsPost.map PromotedOp.orig ++ [] := by simp
      have hRetK2Cons : [retK2].reverse ++ senv2.map (SymVal.eval bases0) =
          (.val retK2 :: senv2).map (SymVal.eval basesR) := by
        simp only [List.reverse_singleton, List.singleton_append, List.map_cons, SymVal.eval, hEnv2Eq]
      rw [hAppNil225, hRetK2Cons]
      refine arm64WpFuncM_of_stepMlKemOpsFast hB4 hSymR hAllocaR hSt225 hM4 fun m225 hM225 => ?_
      dsimp only [evalPromotedOps]
      have hTerm225 : (d768Blk 225).term =
          Term.br 226 [61, 58, 55, 27, 1, 118, 117, 21, 115, 32, 4, 29, 7, 67, 64, 49, 46, 43, 40] := rfl
      rw [hTerm225]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
      -- Step b226
      refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768_local)
      rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 226 hBlk226, promoteBlock_keptAllocaPlan_ops]
      have hB225 := stepMlKemOpsFast_preserves_bases hSt225 hB4
      have hAppNil226 : (d768Blk 226).ops.map PromotedOp.orig =
          b226Ops.map PromotedOp.orig ++ [] := by rw [List.append_nil]; rfl
      have hArgs226Eq :
          (envGetList (senv225.map (SymVal.eval basesR))
            [61, 58, 55, 27, 1, 118, 117, 21, 115, 32, 4, 29, 7, 67, 64, 49, 46, 43, 40]).reverse =
          (([61, 58, 55, 27, 1, 118, 117, 21, 115, 32, 4, 29, 7, 67, 64, 49, 46, 43, 40].map
            (symEnvGet senv225)).reverse).map (SymVal.eval basesR) := by
        rw [envGetList_map_symVal, List.map_reverse]
      rw [hAppNil226, hArgs226Eq]
      refine arm64WpFuncM_of_stepMlKemOpsFast hB225 hSymR hAllocaR hSt226 hM225 fun m226 hM226 => ?_
      dsimp only [evalPromotedOps]
      have hTerm226 : (d768Blk 226).term =
          Term.br 227 [45, 24, 169, 168, 167, 166, 165, 32, 0, 164, 6, 78, 64, 130, 163, 12, 2,
            67, 59, 19, 14, 37, 82, 34, 161, 91, 47, 160, 136, 50, 4, 156, 155, 154] := rfl
      rw [hTerm226]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
      -- Step b227 -> b228
      refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step checkMem2Reg_decaps768_local)
      rw [evalPromotedBlockStep_of_eq _ _ _ _ _ 227 hBlk227, promoteBlock_keptAllocaPlan_ops]
      have hB226 := stepMlKemOpsFast_preserves_bases hSt226 hB225
      have hAppNil227 : (d768Blk 227).ops.map PromotedOp.orig =
          b227Ops.map PromotedOp.orig ++ [] := by rw [List.append_nil]; rfl
      have hArgs227Eq :
          (envGetList (senv226.map (SymVal.eval basesR))
            [45, 24, 169, 168, 167, 166, 165, 32, 0, 164, 6, 78, 64, 130, 163, 12, 2,
             67, 59, 19, 14, 37, 82, 34, 161, 91, 47, 160, 136, 50, 4, 156, 155, 154]).reverse =
          (([45, 24, 169, 168, 167, 166, 165, 32, 0, 164, 6, 78, 64, 130, 163, 12, 2,
             67, 59, 19, 14, 37, 82, 34, 161, 91, 47, 160, 136, 50, 4, 156, 155, 154].map
            (symEnvGet senv226)).reverse).map (SymVal.eval basesR) := by
        rw [envGetList_map_symVal, List.map_reverse]
      rw [hAppNil227, hArgs227Eq]
      refine arm64WpFuncM_of_stepMlKemOpsFast hB226 hSymR hAllocaR hSt227 hM226 fun m227 hM227 => ?_
      dsimp only [evalPromotedOps]
      have hTerm227 : (d768Blk 227).term =
          Term.br 228 [127, 126, 125, 123, 122, 30, 120, 119, 118, 14, 48, 112, 111, 106, 5,
            39, 82, 80, 78, 68, 66, 98, 97, 84, 70, 57, 92] := rfl
      rw [hTerm227]; dsimp only [evalPromotedTerm]; rw [arm64WpFuncM_ret]
      have hArgs228Eq :
          envGetList (senv227.map (SymVal.eval basesR))
            [127, 126, 125, 123, 122, 30, 120, 119, 118, 14, 48, 112, 111, 106, 5,
             39, 82, 80, 78, 68, 66, 98, 97, 84, 70, 57, 92] =
          (b228SArgs (.val (.int .w64 (ab 0 + 22528#64))) (.val (.int .w64 (ab 0 + 19312#64)))
            (.val (.int .w64 zetasPtr)) (.val (.int .w64 x29Val)) 0#64 nttCActual).map
            (SymVal.eval (fun _ => ab 0)) := by
        rw [envGetList_map_symVal, hArgs228]; rfl
      rw [hArgs228Eq]
      rcases symBufsMatch_cons_elim hM227 with ⟨c0_5, mR, rfl, hMc0_5, hMR⟩
      have hMR_eq := symBufsMatch_rodata_eq envCtx hMR
      subst hMR_eq
      rcases hMc0_5 with ⟨s5, rfl, hS5Len, hS5Bnd, hS5Const, hS5C16, hS5C8, hS5Ch⟩
      have hS5M : sb0_227.Matches (.init base0 .full s5) := by
        rw [← hB27, ← hD27]; exact ⟨s5, rfl, hS5Len, hS5Bnd, hS5Const, hS5C16, hS5C8, hS5Ch⟩
      have hPres5 := symBuf_preserves_outside_pred
        (P := fun x => (2032 ≤ x ∧ x < 2384) ∨ (22528 ≤ x ∧ x < 22912))
        (by decide) isB225PostCbdWritten16_sound hS4Len hL27 hCh27 hS5M hW27
      have hExtractSha : ∀ (dstOff srcBlk : Nat) (sha : List (BitVec 8)),
          sha.length = 128 →
          (s4.drop (16 * srcBlk)).take 128 = sha →
          ((List.range 8).map fun m => lookupNat sb0_227.cache16 (dstOff + 16 * m)) =
            ((List.range 8).map fun m => some (f4 (srcBlk + m))) →
          dstOff + 128 ≤ 25792 → 16 * srcBlk + 128 ≤ 25792 →
          (s5.drop dstOff).take 128 = sha := by
        intro dstOff srcBlk sha hShL hS4Sh hCp hDB hSB
        apply List.ext_getElem
        · simp [hPres5.1, hShL]; omega
        · intro idx hi1 hi2
          have hIdx : idx < 128 := by rw [hShL] at hi2; exact hi2
          let m := idx / 16; let r := idx % 16
          have hm : m < 8 := by omega
          have hr : r < 16 := Nat.mod_lt _ (by omega)
          have hGet := congrArg (fun l => l[m]?) hCp
          simp only [List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.some.injEq] at hGet
          have hSl := (hS5M.get_cache16 hGet).2.2
          rw [leBytes128_eq_encodeLE, leBytes128_word128OfBytesLE (by omega)] at hSl
          have hEq := congrArg (fun l : List (BitVec 8) => l[r]?) hSl
          simp only [List.getElem?_take, hr, ↓reduceIte, List.getElem?_drop] at hEq
          have hOff1 : dstOff + 16 * m + r = dstOff + idx := by omega
          have hOff2 : 16 * (srcBlk + m) + r = 16 * srcBlk + idx := by omega
          rw [hOff1, hOff2] at hEq
          have hShIdx := congrArg (fun l : List (BitVec 8) => l[idx]?) hS4Sh
          simp only [List.getElem?_take, hIdx, ↓reduceIte, List.getElem?_drop] at hShIdx
          have hRes : s5[dstOff + idx]? = sha[idx]? := hEq.trans hShIdx
          rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hRes
          simpa [List.getElem_take, List.getElem_drop] using Option.some.inj hRes
      have hS5Sha0 : (s5.drop 22528).take 128 = sha0 :=
        hExtractSha 22528 1589 sha0 hSh0L hS4Sha0 hCp0 (by omega) (by omega)
      have hS5Sha1 : (s5.drop 22656).take 128 = sha1 :=
        hExtractSha 22656 1536 sha1 hSh1L hS4Sha1 hCp1 (by omega) (by omega)
      have hS5Sha2 : (s5.drop 22784).take 128 = sha2 :=
        hExtractSha 22784 1302 sha2 hSh2L hS4Sha2 hCp2 (by omega) (by omega)
      have hS5Cst : cbd2CstInStack s5 := by
        intro p hp
        have hEqCache : cbd2SpillCacheK cbd2KActual = cbd2SpillCache := by
          unfold cbd2SpillCacheK cbd2SpillCache; dsimp only [cbd2KActual]
        rw [← hEqCache] at hp
        rcases List.getElem_of_mem hp with ⟨j, hj, rfl⟩
        have hGet := congrArg (fun l => l[j]?) hCstLk
        simp only [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.some.injEq] at hGet
        exact (hS5M.get_cache16 hGet).2.2.trans (leBytes128_eq_encodeLE _)
      have hS5Pres : ∀ idx < 25792,
          ¬ (2032 ≤ idx ∧ idx < 2384) → ¬ (11984 ≤ idx ∧ idx < 12112) →
          ¬ (20832 ≤ idx ∧ idx < 20960) → ¬ (22528 ≤ idx ∧ idx < 22912) →
          ¬ (24576 ≤ idx ∧ idx < 24704) → ¬ (25424 ≤ idx ∧ idx < 25552) →
          s5[idx]? = stack[idx]? := by
        intro idx hIdx hN0 hN1 hN2 hN3 hN4 hN5
        rw [hPres5.2 idx hIdx (by omega), hS4Pres idx hIdx hN1 hN2 (by omega) hN4 hN5]
      refine AtomSep.Entails.trans (by rw [hB27, hD27]; exact rodata_exit envCtx base0 s5 F) ?_
      exact hCont s5 hPres5.1 hS5Cst hS5Sha0 hS5Sha1 hS5Sha2 hS5Pres

/-- **Part A (`b224..b253 -> b254`)**: copies `t_hat || A^T`, zeroes `ct'`, samples
    `coins‖0,1,2` via `keccak2_136_1f`, loads the 22 CBD2 `.rodata` shuffle constants,
    and runs 3× (CBD2 + forward binomial NTT) producing `rHat[0..2]` at `[19296, 19808, 20320]`. -/
private theorem decaps768V5_partA_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (post tailPost : List Val → SepProp)
    (stack coins : List (BitVec 8)) (zetasPtr x29Val : BitVec 64)
    (dqZ : Dfrac) (regs : RegEnv) (F : SepProp)
    (hCalls : Decaps768ReencNoiseCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hX29 : x29Val = ab 0 + 25856#64)
    (hStackLen : stack.length = 25792)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 4656).take 32 = coins)
    (h576 : (stack.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes)
    (h592 : (stack.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 25792 →
      (stack'.drop 5808).take 6176 = (stack.drop 11984).take 6176 →
      (stack'.drop 18160).take 1088 = List.replicate 1088 0#8 →
      (stack'.drop 19248).take 32 = coins →
      (stack'.drop 19296).take 512 = poly16ToBytes (reencNoiseRHat coins 0) →
      (stack'.drop 19808).take 512 = poly16ToBytes (reencNoiseRHat coins 1) →
      (stack'.drop 20320).take 512 = poly16ToBytes (reencNoiseRHat coins 2) →
      cbd2CstInStack stack' →
      (∀ idx < 25792, ¬ reencNoiseWritten idx → stack'[idx]? = stack[idx]?) →
      (ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗
        decaps768ReencNoiseRodataSep envCtx ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
          post tailPost 254 [.int .w64 zetasPtr, .int .w64 x29Val] regs) :
    (ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗
      decaps768ReencNoiseRodataSep envCtx ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 224 [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  have slice_eq_of_pres : ∀ {a b : List (BitVec 8)} {off len : Nat},
      a.length = 25792 → b.length = 25792 → off + len ≤ 25792 →
      (∀ idx, off ≤ idx → idx < off + len → a[idx]? = b[idx]?) →
      (a.drop off).take len = (b.drop off).take len := by
    intro a b off len hLa hLb hBnd hEq
    apply List.ext_getElem?; intro j; by_cases hj : j < len
    · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
      exact hEq (off + j) (by omega) (by omega)
    · rw [List.getElem?_eq_none (by simp [hLa]; omega), List.getElem?_eq_none (by simp [hLb]; omega)]
  refine decaps768V5_b224_ok hCalls hAb hStackLen hCoinsLen hCoins
    (F := ptsTo zetasPtr dqZ zetasAtom.bytes ∗ decaps768ReencNoiseRodataSep envCtx ∗ F)
    fun s1 hL1 hCopy1 hZero1 hCoins1 hM0_1 hM1_1 hM2_1 hPres1 => ?_
  refine AtomSep.Entails.trans
    (Q := ptsTo (ab 0) .full s1 ∗ decaps768ReencNoiseRodataSep envCtx ∗ (ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F))
    (by sep_perm) ?_
  refine decaps768V5_b225_ok hCalls hAb hL1 hCoinsLen hM0_1 hM1_1 hM2_1
    (F := ptsTo zetasPtr dqZ zetasAtom.bytes ∗ F)
    fun s2 hL2 hCst2 hSh0_2 hSh1_2 hSh2_2 hPres2 => ?_
  have hCopy2 : (s2.drop 5808).take 6176 = (stack.drop 11984).take 6176 :=
    (slice_eq_of_pres hL2 hL1 (by omega) fun idx h1 h2 =>
      hPres2 idx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hCopy1
  have hZero2 : (s2.drop 18160).take 1088 = List.replicate 1088 0#8 :=
    (slice_eq_of_pres hL2 hL1 (by omega) fun idx h1 h2 =>
      hPres2 idx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hZero1
  have hCoins2 : (s2.drop 19248).take 32 = coins :=
    (slice_eq_of_pres hL2 hL1 (by omega) fun idx h1 h2 =>
      hPres2 idx (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hCoins1
  have hPres2All : ∀ idx < 25792, ¬ reencNoiseWritten idx → s2[idx]? = stack[idx]? := by
    intro idx hIdx hNW
    rw [hPres2 idx hIdx (by unfold reencNoiseWritten at hNW; omega)
        (by unfold reencNoiseWritten at hNW; omega) (by unfold reencNoiseWritten at hNW; omega)
        (by unfold reencNoiseWritten at hNW; omega) (by unfold reencNoiseWritten at hNW; omega)
        (by unfold reencNoiseWritten at hNW; omega)]
    exact hPres1 idx hIdx hNW
  have h576_2 : (s2.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes :=
    (slice_eq_of_pres hL2 hStackLen (by omega) fun idx h1 h2 =>
      hPres2All idx (by omega) (by unfold reencNoiseWritten; omega)).trans h576
  have h592_2 : (s2.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes :=
    (slice_eq_of_pres hL2 hStackLen (by omega) fun idx h1 h2 =>
      hPres2All idx (by omega) (by unfold reencNoiseWritten; omega)).trans h592
  refine AtomSep.Entails.trans
    (Q := ptsTo (ab 0) .full s2 ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗ (decaps768ReencNoiseRodataSep envCtx ∗ F))
    (by sep_perm) ?_
  -- Iteration 0: rHat[0]
  refine rHat_iter_wp ⟨0, by decide⟩ hX29 hL2 (shake256List_length 128 (coins ++ [0#8]))
    (by simpa using hSh0_2) h576_2 h592_2 hCst2
    (F := decaps768ReencNoiseRodataSep envCtx ∗ F)
    fun s3 hL3 hCst3 h576_3 h592_3 hPres3 hR0_3 => ?_
  have hSh1_3 : (s3.drop 22656).take 128 = shake256List 128 (coins ++ [1#8]) :=
    (slice_eq_of_pres hL3 hL2 (by omega) fun idx h1 h2 =>
      hPres3 idx (by omega) (by unfold cbd2LocalWritten; omega) (by omega) (by omega)).trans hSh1_2
  have hSh2_3 : (s3.drop 22784).take 128 = shake256List 128 (coins ++ [2#8]) :=
    (slice_eq_of_pres hL3 hL2 (by omega) fun idx h1 h2 =>
      hPres3 idx (by omega) (by unfold cbd2LocalWritten; omega) (by omega) (by omega)).trans hSh2_2
  -- Iteration 1: rHat[1]
  refine rHat_iter_wp ⟨1, by decide⟩ hX29 hL3 (shake256List_length 128 (coins ++ [1#8]))
    (by simpa using hSh1_3) h576_3 h592_3 hCst3
    (F := decaps768ReencNoiseRodataSep envCtx ∗ F)
    fun s4 hL4 hCst4 h576_4 h592_4 hPres4 hR1_4 => ?_
  have hSh2_4 : (s4.drop 22784).take 128 = shake256List 128 (coins ++ [2#8]) :=
    (slice_eq_of_pres hL4 hL3 (by omega) fun idx h1 h2 =>
      hPres4 idx (by omega) (by unfold cbd2LocalWritten; omega) (by omega) (by omega)).trans hSh2_3
  -- Iteration 2: rHat[2] -> b254
  refine rHat_iter_wp ⟨2, by decide⟩ hX29 hL4 (shake256List_length 128 (coins ++ [2#8]))
    (by simpa using hSh2_4) h576_4 h592_4 hCst4
    (F := decaps768ReencNoiseRodataSep envCtx ∗ F)
    fun s5 hL5 hCst5 _ _ hPres5 hR2_5 => ?_
  dsimp only at hPres3 hPres4 hPres5
  have hPres52 : ∀ idx < 25792, ¬ cbd2LocalWritten idx →
      ¬ (19296 ≤ idx ∧ idx < 20832) → ¬ (25784 ≤ idx ∧ idx < 25792) → s5[idx]? = s2[idx]? := by
    intro idx hIdx hNC hNR hNS
    rw [hPres5 idx hIdx hNC (by omega) hNS, hPres4 idx hIdx hNC (by omega) hNS,
        hPres3 idx hIdx hNC (by omega) hNS]
  have hCopy5 : (s5.drop 5808).take 6176 = (stack.drop 11984).take 6176 :=
    (slice_eq_of_pres hL5 hL2 (by omega) fun idx h1 h2 =>
      hPres52 idx (by omega) (by unfold cbd2LocalWritten; omega) (by omega) (by omega)).trans hCopy2
  have hZero5 : (s5.drop 18160).take 1088 = List.replicate 1088 0#8 :=
    (slice_eq_of_pres hL5 hL2 (by omega) fun idx h1 h2 =>
      hPres52 idx (by omega) (by unfold cbd2LocalWritten; omega) (by omega) (by omega)).trans hZero2
  have hCoins5 : (s5.drop 19248).take 32 = coins :=
    (slice_eq_of_pres hL5 hL2 (by omega) fun idx h1 h2 =>
      hPres52 idx (by omega) (by unfold cbd2LocalWritten; omega) (by omega) (by omega)).trans hCoins2
  have hR0_5 : (s5.drop 19296).take 512 = poly16ToBytes (reencNoiseRHat coins 0) := by
    have hEq := slice_eq_of_pres (off := 19296) (len := 512) hL5 hL3 (by omega) fun idx h1 h2 => by
      rw [hPres5 idx (by omega) (by unfold cbd2LocalWritten; omega) (by omega) (by omega),
          hPres4 idx (by omega) (by unfold cbd2LocalWritten; omega) (by omega) (by omega)]
    exact hEq.trans hR0_3
  have hR1_5 : (s5.drop 19808).take 512 = poly16ToBytes (reencNoiseRHat coins 1) := by
    have hEq := slice_eq_of_pres (off := 19808) (len := 512) hL5 hL4 (by omega) fun idx h1 h2 =>
      hPres5 idx (by omega) (by unfold cbd2LocalWritten; omega) (by omega) (by omega)
    exact hEq.trans hR1_4
  have hR2_5' : (s5.drop 20320).take 512 = poly16ToBytes (reencNoiseRHat coins 2) := hR2_5
  have hPres5All : ∀ idx < 25792, ¬ reencNoiseWritten idx → s5[idx]? = stack[idx]? := by
    intro idx hIdx hNW
    rw [hPres52 idx hIdx (by unfold cbd2LocalWritten; unfold reencNoiseWritten at hNW; omega)
        (by unfold reencNoiseWritten at hNW; omega) (by unfold reencNoiseWritten at hNW; omega)]
    exact hPres2All idx hIdx hNW
  exact hCont s5 hL5 hCopy5 hZero5 hCoins5 hR0_5 hR1_5 hR2_5' hCst5 hPres5All

public section

/-- **Wave 4C Phase 6 (`b224..b272 -> b273`)** of `decapsulate_compressed_key`
    (`mlkemV5Decaps768_l1` under `keptAllocaPlan 25792`). -/
theorem decaps768V5_reencNoise_ok
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : ProcessOutcome → Prop) (post tailPost : List Val → SepProp)
    (stack coins : List (BitVec 8)) (zetasPtr x29Val : BitVec 64)
    (dqZ : Dfrac) (regs : RegEnv) (F : SepProp)
    (hCalls : Decaps768ReencNoiseCallsOk envCtx)
    (hAb : (ab 0).toNat + 25792 ≤ 2 ^ 64)
    (hX29 : x29Val = ab 0 + 25856#64)
    (hStackLen : stack.length = 25792)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 4656).take 32 = coins)
    (h576 : (stack.drop 576).take 16 = libcrux_ml_kem_cst16_off3e0Atom.bytes)
    (h592 : (stack.drop 592).take 16 = libcrux_ml_kem_cst16_off3d0Atom.bytes)
    (hCont :
      ∀ stack' : List (BitVec 8),
        stack'.length = 25792 →
        (stack'.drop 5808).take 6176 = (stack.drop 11984).take 6176 →
        (stack'.drop 11984).take 512 = poly16ToBytes (reencNoiseE2 coins) →
        (stack'.drop 18160).take 1088 = List.replicate 1088 0#8 →
        (stack'.drop 19296).take 512 = poly16ToBytes (reencNoiseRHat coins 0) →
        (stack'.drop 19808).take 512 = poly16ToBytes (reencNoiseRHat coins 1) →
        (stack'.drop 20320).take 512 = poly16ToBytes (reencNoiseRHat coins 2) →
        (stack'.drop 20832).take 512 = poly16ToBytes (reencNoiseE1 coins 0) →
        (stack'.drop 21344).take 512 = poly16ToBytes (reencNoiseE1 coins 1) →
        (stack'.drop 21856).take 512 = poly16ToBytes (reencNoiseE1 coins 2) →
        (∀ idx < 25792, ¬ reencNoiseWritten idx → stack'[idx]? = stack[idx]?) →
        ptsTo (ab 0) .full stack' ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗
          decaps768ReencNoiseRodataSep envCtx ∗ F ⊢
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
            post tailPost 273 [.int .w64 zetasPtr, .int .w64 x29Val] regs) :
    ptsTo (ab 0) .full stack ∗ ptsTo zetasPtr dqZ zetasAtom.bytes ∗
      decaps768ReencNoiseRodataSep envCtx ∗ F ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Decaps768_l1 (keptAllocaPlan 25792)
        post tailPost 224 [.int .w64 zetasPtr, .int .w64 x29Val] regs := by
  have slice_eq_of_pres : ∀ {a b : List (BitVec 8)} {off len : Nat},
      a.length = 25792 → b.length = 25792 → off + len ≤ 25792 →
      (∀ idx, off ≤ idx → idx < off + len → a[idx]? = b[idx]?) →
      (a.drop off).take len = (b.drop off).take len := by
    intro a b off len hLa hLb hBnd hEq
    apply List.ext_getElem?; intro j; by_cases hj : j < len
    · simp only [List.getElem?_take, hj, ↓reduceIte, List.getElem?_drop]
      exact hEq (off + j) (by omega) (by omega)
    · rw [List.getElem?_eq_none (by simp [hLa]; omega), List.getElem?_eq_none (by simp [hLb]; omega)]
  refine decaps768V5_partA_ok envCtx cfg ab onExit post tailPost stack coins zetasPtr x29Val dqZ regs F
    hCalls hAb hX29 hStackLen hCoinsLen hCoins h576 h592
    fun sMid hLMid hCopyMid hZeroMid hCoinsMid hR0Mid hR1Mid hR2Mid hCstMid hPresMid => ?_
  refine decaps768V5_partB_ok envCtx cfg ab onExit post tailPost sMid coins zetasPtr x29Val regs
    (ptsTo zetasPtr dqZ zetasAtom.bytes ∗ decaps768ReencNoiseRodataSep envCtx ∗ F)
    hCalls hAb hX29 hLMid hCoinsLen hCoinsMid hCstMid
    fun sFin hLFin hE1_0 hE1_1 hE1_2 hE2 hPresFin => ?_
  have hCopyFin : (sFin.drop 5808).take 6176 = (stack.drop 11984).take 6176 :=
    (slice_eq_of_pres hLFin hLMid (by omega) fun idx h1 h2 =>
      hPresFin idx (by omega) (by unfold b254Written; omega)).trans hCopyMid
  have hZeroFin : (sFin.drop 18160).take 1088 = List.replicate 1088 0#8 :=
    (slice_eq_of_pres hLFin hLMid (by omega) fun idx h1 h2 =>
      hPresFin idx (by omega) (by unfold b254Written; omega)).trans hZeroMid
  have hR0Fin : (sFin.drop 19296).take 512 = poly16ToBytes (reencNoiseRHat coins 0) :=
    (slice_eq_of_pres hLFin hLMid (by omega) fun idx h1 h2 =>
      hPresFin idx (by omega) (by unfold b254Written; omega)).trans hR0Mid
  have hR1Fin : (sFin.drop 19808).take 512 = poly16ToBytes (reencNoiseRHat coins 1) :=
    (slice_eq_of_pres hLFin hLMid (by omega) fun idx h1 h2 =>
      hPresFin idx (by omega) (by unfold b254Written; omega)).trans hR1Mid
  have hR2Fin : (sFin.drop 20320).take 512 = poly16ToBytes (reencNoiseRHat coins 2) :=
    (slice_eq_of_pres hLFin hLMid (by omega) fun idx h1 h2 =>
      hPresFin idx (by omega) (by unfold b254Written; omega)).trans hR2Mid
  have hPresAll : ∀ idx < 25792, ¬ reencNoiseWritten idx → sFin[idx]? = stack[idx]? := by
    intro idx hIdx hNW
    rw [hPresFin idx hIdx (fun hB => hNW (b254Written_sub_reenc hB)), hPresMid idx hIdx hNW]
  exact hCont sFin hLFin hCopyFin hE2 hZeroFin hR0Fin hR1Fin hR2Fin hE1_0 hE1_1 hE1_2 hPresAll

end

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768V5ReencNoise
