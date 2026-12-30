/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V5
public import GeneratedLean.VDec.MlKemV5Encaps1DecompShards.Meta -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5DotInvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd -- proof-setup: allow-public-import
import ProofLib.Arm64.Sep.Tactics
import ProofLib.Core.Solvers.ListSliceLemmas
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure
import LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Prologue
import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedCbdPure

/-!
# ProofLib V5 Phase 4 of `mlkem768::incremental::encapsulate1_serialized` (`b173..b191` → `b192`)

Proves `encaps1V5_phase4_ok` on `mlkemV5Encaps1_l1` under `keptAllocaPlan 16896`:
- Entry `b173` takes 1 argument `[.int .w64 zetasPtr]` (threaded unchanged through to `b192`).
- Zeroes `e1[0..2]` at `ab 0 + [0x36c0..0x3cc0)` via `memset` (`sym 1, ccId 1`).
- Reads `coins` (`32` B at `ab 0 + [0x3090..0x30b0)`), runs `2× keccak2<136, 0x1f>` (`sym 7, ccId 2`)
  for `coins ‖ 3, 4, 5`, and runs the 3-poly CBD2 loop (`b176..b183`) writing `e1[0..2]` to
  `ab 0 + [0x36c0..0x3cc0)`.
- Appends `6#8` at `ab 0 + 0x30b0`, runs `keccak2<136, 0x1f>` (`sym 7, ccId 2`) for `coins ‖ 6`,
  and runs the CBD2 loop (`b186..b191`) writing `e2` to `ab 0 + [0x10d0..0x12d0)`.
- Arrives at `b192 [.int .w64 zetasPtr] []` matching `Encaps1V5DotInvNtt.encaps1V5_phase5_ok`,
  preserving byte-for-byte all ranges `[0x0000..0x05c0)`, `[0x0750..0x08b0)`, `[0x0a30..0x10d0)`,
  `[0x12d0..0x30b0)`, `[0x30b1..0x36c0)`, and `[0x4130..0x4200)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5NoiseE

open Arm64.Process (ProcessOutcome)
open AsmCore (leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open AtomSep (Dfrac Qp SepProp Entails emp ptsTo ptsTo_append)
open ProofLib.V4 ProofLib.V4.L1 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open CryptoGames.MLKEM (Poly Poly16 zeroPoly samplePolyCbd2 sampleVecCbd2)
open CryptoGames.SHA3 (shake256List)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.MlKemCorrectProofs (shake256List_length)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open GeneratedLean.VDec.MlKemV5Encaps1Decomp (mlkemV5Encaps1_l1)
open LibsignalBinary.Generated.Crypto (
  libcrux_ml_kem_cst16_off30Atom libcrux_ml_kem_cst16_off40Atom
  libcrux_ml_kem_cst16_off50Atom libcrux_ml_kem_cst16_off60Atom
  libcrux_ml_kem_cst16_off70Atom libcrux_ml_kem_cst16_off80Atom
  libcrux_ml_kem_cst16_off90Atom libcrux_ml_kem_cst16_offa0Atom
  libcrux_ml_kem_cst16_offb0Atom libcrux_ml_kem_cst16_offc0Atom
  libcrux_ml_kem_cst16_offd0Atom libcrux_ml_kem_cst16_offe0Atom
  libcrux_ml_kem_cst16_offf0Atom libcrux_ml_kem_cst16_off100Atom
  libcrux_ml_kem_cst16_off110Atom libcrux_ml_kem_cst16_off120Atom
  libcrux_ml_kem_cst16_off130Atom libcrux_ml_kem_cst16_off140Atom
  libcrux_ml_kem_cst16_off150Atom libcrux_ml_kem_cst16_off160Atom
  libcrux_ml_kem_cst16_off170Atom libcrux_ml_kem_cst16_off180Atom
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
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5BufSim (
  keptAllocaPlan SymVal SymBuf SymBufsMatch symBases symBases_agree
  symBufsMatch_nil symBufsMatch_cons symBufsMatch_cons_elim
  stepMlKemOpsFast runBrChain
  bufReaches_keptAllocaPlan bufReaches_runBrChain
  bufReaches_br_of_stepMlKemOpsFast bufReaches_condBr_of_stepMlKemOpsFast
  arm64WpFuncM_of_stepMlKemOpsFast lookupNat symEnvGet
)
open LibsignalBinary.Proofs.Crypto.MlKem.MlKemV5SimdBridgesWave4 (
  simdDeinterleave4_16b lane8_simdDeinterleave4_16b
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  pure_lane8_eq simdAdd4s simdUshr4s simdAddhn4h simdAddhn2_8h
  simdTbl2_16b simdIns32 simdIns64
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdSub8h simdUshr8h simdUzp1_8h simdUzp2_8h simdTrn1_8h simdTrn2_8h simdZip1_8h simdZip2_8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (
  lane8_word128OfBytesLE lane8_simdDeinterleaveReg_ld4
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5DotInvNtt (Encaps1Memset1536Ok)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5Prologue (encaps1V5_keptPlan_valid)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  poly16VecBytes poly16VecBytes_length vecs128Bytes vecs128BytesFrom
  leBytes128_polyVec128_bytesToPoly16 poly16VecBytes_bytesToPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1NoiseBase (sampleVecCbd2_3_getD leBytes128_pair_32)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (
  hwGatherU32x4 hwCbd2PartA hwCbd2PartA_eq hwCbd2Row hwTranspose8x8 hwCbd2PartB
  hwCbd2OutVec hwCbd2OutVec_eq hwCbd2Full_eq_polyVec128
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (
  neonCbd2Poly16 neonCbd2Poly16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 lane32 lane64 PolyVec128)

public section

/-! ## 1. Public Contracts & Constant Table -/

/-- External `keccak2<136, 0x1f>` (`SHAKE-256`, 128-byte output) contract at `(sym := 7, ccId := 2)`
    for 33-byte input messages overwriting initialized 128-byte output slices. Supports both
    distinct inputs (`dq0 = dq1 = .full`) and aliased single-buffer inputs (`p0 = p1`, halved
    fractions `dq0 = dq1 = .own Qp.full.div2`). -/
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

/-- The 22 `.rodata` CBD2 constant 128-bit vectors spilled at `ab 0 + [0x750..0x8b0)` (`352` B)
    in Phase 3 (`b144..b146`) and read unchanged by the `e1` and `e2` CBD2 loops in Phase 4. -/
@[expose] def cbd2CstVec (k : Nat) : BitVec 128 :=
  match k with
  | 0  => word128OfBytesLE libcrux_ml_kem_cst16_off180Atom.bytes 0
  | 1  => word128OfBytesLE libcrux_ml_kem_cst16_off170Atom.bytes 0
  | 2  => word128OfBytesLE libcrux_ml_kem_cst16_off160Atom.bytes 0
  | 3  => word128OfBytesLE libcrux_ml_kem_cst16_off150Atom.bytes 0
  | 4  => word128OfBytesLE libcrux_ml_kem_cst16_off140Atom.bytes 0
  | 5  => word128OfBytesLE libcrux_ml_kem_cst16_off130Atom.bytes 0
  | 6  => word128OfBytesLE libcrux_ml_kem_cst16_off120Atom.bytes 0
  | 7  => word128OfBytesLE libcrux_ml_kem_cst16_off110Atom.bytes 0
  | 8  => word128OfBytesLE libcrux_ml_kem_cst16_off100Atom.bytes 0
  | 9  => word128OfBytesLE libcrux_ml_kem_cst16_offf0Atom.bytes 0
  | 10 => word128OfBytesLE libcrux_ml_kem_cst16_offe0Atom.bytes 0
  | 11 => word128OfBytesLE libcrux_ml_kem_cst16_offd0Atom.bytes 0
  | 12 => word128OfBytesLE libcrux_ml_kem_cst16_offc0Atom.bytes 0
  | 13 => word128OfBytesLE libcrux_ml_kem_cst16_offb0Atom.bytes 0
  | 14 => word128OfBytesLE libcrux_ml_kem_cst16_offa0Atom.bytes 0
  | 15 => word128OfBytesLE libcrux_ml_kem_cst16_off70Atom.bytes 0
  | 16 => word128OfBytesLE libcrux_ml_kem_cst16_off60Atom.bytes 0
  | 17 => word128OfBytesLE libcrux_ml_kem_cst16_off50Atom.bytes 0
  | 18 => word128OfBytesLE libcrux_ml_kem_cst16_off40Atom.bytes 0
  | 19 => word128OfBytesLE libcrux_ml_kem_cst16_off30Atom.bytes 0
  | 20 => word128OfBytesLE libcrux_ml_kem_cst16_off90Atom.bytes 0
  | 21 => word128OfBytesLE libcrux_ml_kem_cst16_off80Atom.bytes 0
  | _  => 0#128

/-- Byte-list form (`352` B) of the 22 spilled CBD2 constant vectors at `ab 0 + [0x750..0x8b0)`. -/
@[expose] def cbd2CstBytes : List (BitVec 8) :=
  ((List.range 22).map fun k => leBytes128 (cbd2CstVec k)).flatten

/-- Concrete `Poly16` computed for `e1[i]` (`i : Fin 3`) from `coins` (`SHAKE-256(coins ‖ (3+i))`). -/
@[expose] def encaps1Phase4E1 (coins : List (BitVec 8)) (i : Fin 3) : Poly16 :=
  neonCbd2Poly16 (shake256List 128 (coins ++ [BitVec.ofNat 8 (3 + i.val)]))

/-- Concrete `Poly16` computed for `e2` from `coins` (`SHAKE-256(coins ‖ 6)`). -/
@[expose] def encaps1Phase4E2 (coins : List (BitVec 8)) : Poly16 :=
  neonCbd2Poly16 (shake256List 128 (coins ++ [6#8]))

/-- Pure correctness of `encaps1Phase4E1` and `encaps1Phase4E2` against `sampleVecCbd2 3 coins 3`
    and `samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))`. -/
theorem encaps1Phase4E_spec {coins : List (BitVec 8)} (hcoins : coins.length = 32) :
    (∀ i : Fin 3,
      PolyBounded16 2 (encaps1Phase4E1 coins i) ∧
      PolyRepresents (encaps1Phase4E1 coins i) ((sampleVecCbd2 3 coins 3).getD i.val zeroPoly)) ∧
    PolyBounded16 2 (encaps1Phase4E2 coins) ∧
    PolyRepresents (encaps1Phase4E2 coins) (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) := by
  have hget := sampleVecCbd2_3_getD hcoins
  refine ⟨fun i => ?_, neonCbd2Poly16_spec (by simp [shake256List_length])⟩
  fin_cases i
  · simpa [encaps1Phase4E1, hget.1] using neonCbd2Poly16_spec (bs := shake256List 128 (coins ++ [3#8])) (by simp [shake256List_length])
  · simpa [encaps1Phase4E1, hget.2.1] using neonCbd2Poly16_spec (bs := shake256List 128 (coins ++ [4#8])) (by simp [shake256List_length])
  · simpa [encaps1Phase4E1, hget.2.2] using neonCbd2Poly16_spec (bs := shake256List 128 (coins ++ [5#8])) (by simp [shake256List_length])

end

/-! ## 2. Private Pure Helpers & Constant Equivalence -/

private def cbd2CstVecDec (k : Nat) : BitVec 128 :=
  match k with
  | 0  => word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0
  | 1  => word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0
  | 2  => word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0
  | 3  => word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0
  | 4  => word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0
  | 5  => word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0
  | 6  => word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0
  | 7  => word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0
  | 8  => word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0
  | 9  => word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0
  | 10 => word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0
  | 11 => word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0
  | 12 => word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0
  | 13 => word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0
  | 14 => word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0
  | 15 => word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0
  | 16 => word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0
  | 17 => word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0
  | 18 => word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0
  | 19 => word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0
  | 20 => word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0
  | 21 => word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0
  | _  => 0#128

private theorem cbd2CstVec_eq_dec : ∀ k : Nat, cbd2CstVec k = cbd2CstVecDec k
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 | 21 => by decide
  | _ + 22 => rfl

private theorem cbd2_dup8x16_ff03 : dup8x16 0xff03#16 = 0xff03ff03ff03ff03ff03ff03ff03ff03#128 := by
  decide

private theorem cbd2_dup8x16_ffc3 : dup8x16 0xffc3#16 = 0xffc3ffc3ffc3ffc3ffc3ffc3ffc3ffc3#128 := by
  decide

private theorem cbd2_dup8x16_fff3 : dup8x16 0xfff3#16 = 0xfff3fff3fff3fff3fff3fff3fff3fff3#128 := by
  decide

private theorem simdDeinterleave4_16b_eq_ld4 (bs : List (BitVec 8)) (sIdx : Fin 4) :
    simdDeinterleave4_16b sIdx (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) =
    AsmCore.simdDeinterleaveReg true 0#2 4 sIdx.val (word128OfBytesLE bs 0) (word128OfBytesLE bs 16)
      (word128OfBytesLE bs 32) (word128OfBytesLE bs 48) := by
  apply AtomSep.Pure.eq_of_lane8_eq
  intro i hi
  let e : Fin 16 := ⟨i, hi⟩
  change AtomSep.Pure.lane8 _ e.val = AtomSep.Pure.lane8 _ e.val
  rw [pure_lane8_eq, pure_lane8_eq, lane8_simdDeinterleave4_16b, lane8_simdDeinterleaveReg_ld4 bs sIdx.val sIdx.isLt]
  split
  · rw [lane8_word128OfBytesLE]; congr 1; dsimp only [e] at *; omega
  · split
    · rw [lane8_word128OfBytesLE]; congr 1; dsimp only [e] at *; omega
    · split
      · rw [lane8_word128OfBytesLE]; congr 1; dsimp only [e] at *; omega
      · rw [lane8_word128OfBytesLE]; congr 1; dsimp only [e] at *; omega

/-! ## 3. CBD2 Half-Loop Symbolic Execution (`b177..b182` & `b186..b191`) -/

private def cbd2AllocaMap : AllocaId → Option SymVal :=
  fun s => if s == 0 then some (.ptr 0 0) else none

private def cbd2SymMap : SymId → Option SymVal := fun _ => none

private def cbd2LowChunk (origChunk : Nat → BitVec 128) (k : Nat) : BitVec 128 :=
  if 0x75 ≤ k ∧ k < 0x8b then cbd2CstVecDec (k - 0x75) else origChunk k

private abbrev c460 := word128OfBytesLE libcrux_ml_kem_cst16_off460Atom.bytes 0
private abbrev c470 := word128OfBytesLE libcrux_ml_kem_cst16_off470Atom.bytes 0
private abbrev c480 := word128OfBytesLE libcrux_ml_kem_cst16_off480Atom.bytes 0
private abbrev c490 := word128OfBytesLE libcrux_ml_kem_cst16_off490Atom.bytes 0
private abbrev c4a0 := word128OfBytesLE libcrux_ml_kem_cst16_off4a0Atom.bytes 0
private abbrev c4b0 := word128OfBytesLE libcrux_ml_kem_cst16_off4b0Atom.bytes 0
private abbrev c4c0 := word128OfBytesLE libcrux_ml_kem_cst16_off4c0Atom.bytes 0
private abbrev c4d0 := word128OfBytesLE libcrux_ml_kem_cst16_off4d0Atom.bytes 0
private abbrev c4e0 := word128OfBytesLE libcrux_ml_kem_cst16_off4e0Atom.bytes 0
private abbrev c4f0 := word128OfBytesLE libcrux_ml_kem_cst16_off4f0Atom.bytes 0
private abbrev c500 := word128OfBytesLE libcrux_ml_kem_cst16_off500Atom.bytes 0
private abbrev c510 := word128OfBytesLE libcrux_ml_kem_cst16_off510Atom.bytes 0
private abbrev c520 := word128OfBytesLE libcrux_ml_kem_cst16_off520Atom.bytes 0
private abbrev c530 := word128OfBytesLE libcrux_ml_kem_cst16_off530Atom.bytes 0
private abbrev c540 := word128OfBytesLE libcrux_ml_kem_cst16_off540Atom.bytes 0
private abbrev c550 := word128OfBytesLE libcrux_ml_kem_cst16_off550Atom.bytes 0
private abbrev c560 := word128OfBytesLE libcrux_ml_kem_cst16_off560Atom.bytes 0
private abbrev c570 := word128OfBytesLE libcrux_ml_kem_cst16_off570Atom.bytes 0
private abbrev c580 := word128OfBytesLE libcrux_ml_kem_cst16_off580Atom.bytes 0
private abbrev c590 := word128OfBytesLE libcrux_ml_kem_cst16_off590Atom.bytes 0
private abbrev c5a0 := word128OfBytesLE libcrux_ml_kem_cst16_off5a0Atom.bytes 0
private abbrev c5b0 := word128OfBytesLE libcrux_ml_kem_cst16_off5b0Atom.bytes 0
private abbrev cbdM3 : BitVec 128 := 0x00030003000300030003000300030003#128

private def cbd2HalfOff (half : Bool) : Nat := if half then 256 else 0
private def cbd2NextHalfOff (half : Bool) : BitVec 64 := if half then 512#64 else 256#64

/-- Shared scratch `cache16` written into `ab 0 + [0x660..0x740]` by `b179` / `b188`. -/
private def cbd2ScrCache1 (r0 : Fin 8 → BitVec 128) : List (Nat × BitVec 128) := [
  (0x660, simdZip2_8h (r0 0) (r0 1)),
  (0x6b0, simdIns32 (simdTbl2_16b (r0 0) (r0 1) c550) 1 (lane32 (simdZip2_8h (r0 2) (r0 3)) 1)),
  (0x6c0, simdTrn1_8h (r0 2) (r0 3)),
  (0x710, simdTrn2_8h (r0 0) (r0 1)),
  (0x6e0, r0 7),
  (0x6d0, r0 6),
  (0x720, simdZip1_8h (r0 2) (r0 3)),
  (0x730, simdTbl2_16b (r0 2) (r0 3) c4a0),
  (0x700, r0 5),
  (0x6f0, r0 4),
  (0x740, simdZip1_8h (r0 0) (r0 1))
]

/-- Shared scratch `cache16` written into `ab 0 + [0x5c0..0x740]` by `b180` / `b189`. -/
private def cbd2ScrCache2 (r0 r1 : Fin 8 → BitVec 128) : List (Nat × BitVec 128) := [
  (0x5c0, simdTbl2_16b (r1 2) (r1 3) c570),
  (0x5d0, simdZip2_8h (r1 2) (r1 3)),
  (0x5e0, simdTbl2_16b (r1 2) (r1 3) c530),
  (0x670, simdTbl2_16b (r0 0) (r0 1) c510),
  (0x5f0, simdTrn2_8h (r1 2) (r1 3)),
  (0x640, simdTbl2_16b (r0 2) (r0 3) c590),
  (0x600, simdTrn1_8h (r1 2) (r1 3)),
  (0x620, simdIns32 (simdTbl2_16b (r1 4) (r1 5) c4c0) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) c4b0) 3)),
  (0x680, simdTrn2_8h (r0 2) (r0 3)),
  (0x650, simdTbl2_16b (r0 2) (r0 3) c530),
  (0x610, simdZip1_8h (r1 2) (r1 3)),
  (0x690, simdIns32 (simdTbl2_16b (r0 0) (r0 1) c580) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) c570) 1)),
  (0x630, simdIns32 (simdZip1_8h (r1 0) (r1 1)) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) c4a0) 1)),
  (0x6a0, simdTbl2_16b (r0 0) (r0 1) c4f0)
] ++ cbd2ScrCache1 r0

/-- Output `cache16` written into `out + halfOff + [0x80..0xf0]` by `b181` / `b190`. -/
private def cbd2OutCacheHi (half : Bool) (r1 : Fin 8 → BitVec 128) : List (Nat × BitVec 128) :=
  let o := cbd2HalfOff half
  let t := hwTranspose8x8 (r1 0) (r1 1) (r1 2) (r1 3) (r1 4) (r1 5) (r1 6) (r1 7)
  [(o + 0x90, t 1), (o + 0x80, t 0), (o + 0xb0, t 3), (o + 0xa0, t 2),
   (o + 0xf0, t 7), (o + 0xe0, t 6), (o + 0xd0, t 5), (o + 0xc0, t 4)]

/-- Output `cache16` written into `out + halfOff + [0x00..0xf0]` by `b181..b182` / `b190..b191`. -/
private def cbd2OutCacheFull (half : Bool) (r0 r1 : Fin 8 → BitVec 128) : List (Nat × BitVec 128) :=
  let o := cbd2HalfOff half
  let t := hwTranspose8x8 (r0 0) (r0 1) (r0 2) (r0 3) (r0 4) (r0 5) (r0 6) (r0 7)
  [(o + 0x10, t 1), (o + 0x00, t 0), (o + 0x30, t 3), (o + 0x20, t 2),
   (o + 0x50, t 5), (o + 0x40, t 4), (o + 0x70, t 7), (o + 0x60, t 6)] ++
  cbd2OutCacheHi half r1

/-- Symbolic args entering `b178` from `b177` (given Part-A intermediates). -/
private def cbd2E1Args178 (e1Base outerIdx zetasPtr polyInPtr nextOuterIdx : BitVec 64) (half : Bool)
    (e0 o0 e1 o1 s1 e2 o2 s2 e3 o3 s3 : BitVec 128) : List SymVal := [
  .val (.int .w64 e1Base), .ptr 2 0, .val (.v128 s3), .val (.int .w64 outerIdx),
  .val (.int .w64 zetasPtr), .val (.v128 o3), .val (.v128 e0), .val (.v128 o1),
  .val (.v128 o2), .val (.v128 e2), .val (.v128 cbdM3), .val (.int .w64 polyInPtr),
  .val (.v128 s2), .val (.v128 s1), .val (.v128 e3), .val (.v128 o0), .val (.v128 e1),
  .val (.int .w64 nextOuterIdx), .val (.int .w64 (BitVec.ofNat 64 (cbd2HalfOff half))),
  .ptr 1 64, .ptr 0 1776, .ptr 0 1744
]

/-- Symbolic args entering `b179` from `b178` (in terms of `lo0, hi0, ah0, lo1, hi1, ah1`). -/
private def cbd2E1Args179 (e1Base outerIdx zetasPtr polyInPtr nextOuterIdx : BitVec 64) (half : Bool)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) : List SymVal :=
  let r0_0 := simdSub8h (lo0 &&& cbdM3) (simdUshr8h lo0 2 &&& cbdM3)
  let r0_1 := simdSub8h (simdUshr8h lo0 4 &&& cbdM3) (simdUshr8h lo0 6 &&& cbdM3)
  let r0_2 := simdSub8h (simdUshr8h lo0 8 &&& dup8x16 0xff03#16) (simdUshr8h lo0 10 &&& dup8x16 0xffc3#16)
  let r0_3 := simdSub8h (simdUshr8h lo0 12 &&& dup8x16 0xfff3#16) (simdUshr8h lo0 14)
  let r0_5 := simdSub8h (simdUshr8h hi0 4 &&& cbdM3) (simdUshr8h hi0 6 &&& cbdM3)
  let r1_0 := simdSub8h (lo1 &&& cbdM3) (simdUshr8h lo1 2 &&& cbdM3)
  let r1_1 := simdSub8h (simdUshr8h lo1 4 &&& cbdM3) (simdUshr8h lo1 6 &&& cbdM3)
  let r1_3 := simdSub8h (simdUshr8h lo1 12 &&& dup8x16 0xfff3#16) (simdUshr8h lo1 14)
  let r1_5 := simdSub8h (simdUshr8h hi1 4 &&& cbdM3) (simdUshr8h hi1 6 &&& cbdM3)
  [
    .val (.int .w64 e1Base), .ptr 2 0, .val (.v128 (simdZip1_8h r0_0 r0_1)),
    .val (.int .w64 outerIdx), .val (.int .w64 zetasPtr),
    .val (.v128 r0_5), .val (.v128 hi1), .val (.v128 (simdUshr8h hi0 2 &&& cbdM3)),
    .val (.v128 r0_2), .val (.v128 r0_3), .val (.v128 r1_1), .val (.v128 hi0),
    .val (.v128 ah1), .val (.v128 (simdUshr8h hi1 14)),
    .val (.v128 (simdUshr8h lo1 10 &&& dup8x16 0xffc3#16)), .val (.v128 cbdM3),
    .val (.v128 (simdUshr8h lo1 8 &&& dup8x16 0xff03#16)),
    .val (.v128 r0_0), .val (.v128 r0_1), .val (.int .w64 polyInPtr),
    .val (.v128 (ah0 &&& cbdM3)), .val (.v128 (simdUshr8h hi0 10)),
    .val (.v128 (simdUshr8h hi1 10)), .val (.v128 c570),
    .val (.v128 r1_0), .val (.v128 r1_3), .val (.v128 (simdUshr8h hi0 14)),
    .val (.v128 (simdUshr8h hi0 12)), .val (.v128 r1_5),
    .val (.int .w64 nextOuterIdx), .val (.int .w64 (BitVec.ofNat 64 (cbd2HalfOff half))),
    .ptr 1 64, .ptr 0 1776, .ptr 0 1744
  ]

/-- Symbolic args entering `b180` from `b179` (in terms of `r0, r1 : Fin 8 → BitVec 128`). -/
private def cbd2E1Args180 (e1Base outerIdx zetasPtr polyInPtr nextOuterIdx : BitVec 64) (half : Bool)
    (r0 r1 : Fin 8 → BitVec 128) : List SymVal := [
  .val (.int .w64 e1Base), .ptr 2 0, .val (.v128 (simdZip1_8h (r1 2) (r1 3))),
  .val (.int .w64 outerIdx), .val (.int .w64 zetasPtr),
  .val (.v128 c550), .val (.v128 (simdTbl2_16b (r0 2) (r0 3) c530)), .val (.v128 c520),
  .val (.v128 (r0 2)), .val (.v128 (r0 3)), .val (.v128 (r1 4)), .val (.v128 (r1 1)),
  .val (.v128 c580),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 0) (r0 1) c580) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) c570) 1))),
  .val (.v128 (r1 2)),
  .val (.v128 (simdIns32 (simdZip1_8h (r1 0) (r1 1)) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) c4a0) 1))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 4) (r1 5) c4c0) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) c4b0) 3))),
  .val (.v128 (r1 6)), .val (.v128 (r1 7)), .val (.v128 c500), .val (.v128 c560),
  .val (.v128 (r0 0)), .val (.v128 (r0 1)), .val (.int .w64 polyInPtr),
  .val (.v128 (simdTbl2_16b (r1 4) (r1 5) c5b0)), .val (.v128 c530), .val (.v128 c4f0),
  .val (.v128 (simdTbl2_16b (r0 0) (r0 1) c4f0)), .val (.v128 c570),
  .val (.v128 (r1 0)), .val (.v128 (r1 3)), .val (.v128 c5b0),
  .val (.bool half), .val (.v128 (r1 5)),
  .val (.int .w64 nextOuterIdx), .val (.int .w64 (cbd2NextHalfOff half)),
  .ptr 1 64, .ptr 2 (cbd2HalfOff half), .ptr 0 1744
]

/-- Symbolic args entering `b181` from `b180`. -/
private def cbd2E1Args181 (e1Base outerIdx zetasPtr polyInPtr nextOuterIdx : BitVec 64) (half : Bool)
    (r0 r1 : Fin 8 → BitVec 128) : List SymVal := [
  .val (.int .w64 e1Base), .ptr 2 0,
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 0) (r1 1) c580) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) c570) 1))),
  .val (.int .w64 outerIdx), .val (.int .w64 zetasPtr),
  .val (.v128 (simdIns32 (simdTrn1_8h (r1 4) (r1 5)) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) c540) 3))),
  .val (.v128 (simdTbl2_16b (r1 0) (r1 1) c510)), .val (.v128 c520),
  .val (.v128 (simdTbl2_16b (r1 6) (r1 7) c500)), .val (.v128 c4e0),
  .val (.v128 (simdTbl2_16b (r0 0) (r0 1) c5a0)),
  .val (.v128 (simdZip1_8h (r1 4) (r1 5))), .val (.v128 (simdZip1_8h (r1 2) (r1 3))),
  .val (.v128 (simdTrn2_8h (r1 0) (r1 1))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 4) (r1 5) c520) 3 (lane32 (simdZip1_8h (r1 6) (r1 7)) 3))),
  .val (.v128 c4d0),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 4) (r1 5) c4e0) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) c4d0) 3))),
  .val (.v128 c500), .val (.v128 c560), .val (.v128 c540), .val (.int .w64 polyInPtr),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 4) (r1 5) c5b0) 3 (lane32 (simdZip2_8h (r1 6) (r1 7)) 3))),
  .val (.v128 (simdIns32 (simdTrn2_8h (r1 4) (r1 5)) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) c560) 3))),
  .val (.v128 (simdIns32 (simdZip2_8h (r1 4) (r1 5)) 3 (lane32 (simdTrn1_8h (r1 6) (r1 7)) 3))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 0) (r1 1) c550) 1 (lane32 (simdZip2_8h (r1 2) (r1 3)) 1))),
  .val (.v128 (simdIns32 (simdZip2_8h (r1 0) (r1 1)) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) c530) 1))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 0) (r1 1) c5a0) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) c590) 1))),
  .val (.v128 (simdTbl2_16b (r1 0) (r1 1) c4f0)), .val (.v128 c5b0),
  .val (.bool half), .val (.int .w64 nextOuterIdx), .val (.int .w64 (cbd2NextHalfOff half)),
  .ptr 1 64, .ptr 2 (cbd2HalfOff half), .ptr 0 1744
]

/-- Symbolic args entering `b182` from `b181`. -/
private def cbd2E1Args182 (e1Base outerIdx zetasPtr polyInPtr nextOuterIdx : BitVec 64) (half : Bool)
    (r0 : Fin 8 → BitVec 128) : List SymVal := [
  .val (.int .w64 e1Base), .ptr 2 0, .val (.v128 (simdZip1_8h (r0 2) (r0 3))),
  .val (.int .w64 outerIdx), .val (.int .w64 zetasPtr),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 0) (r0 1) c580) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) c570) 1))),
  .val (.v128 (simdIns32 (simdTrn1_8h (r0 4) (r0 5)) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) c540) 3))),
  .val (.v128 (hwTranspose8x8 (r0 0) (r0 1) (r0 2) (r0 3) (r0 4) (r0 5) (r0 6) (r0 7) 7)),
  .val (.v128 (simdIns32 (simdZip1_8h (r0 4) (r0 5)) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) c500) 3))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 0) (r0 1) c4f0) 1 (lane32 (simdTrn1_8h (r0 2) (r0 3)) 1))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 4) (r0 5) c4e0) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) c4d0) 3))),
  .val (.v128 (simdTbl2_16b (r0 4) (r0 5) c4c0)), .val (.int .w64 polyInPtr),
  .val (.v128 (simdTbl2_16b (r0 6) (r0 7) c4b0)), .val (.v128 (simdTbl2_16b (r0 2) (r0 3) c4a0)),
  .val (.v128 (simdTrn2_8h (r0 0) (r0 1))),
  .val (.v128 (simdIns32 (simdZip2_8h (r0 4) (r0 5)) 3 (lane32 (simdTrn1_8h (r0 6) (r0 7)) 3))),
  .val (.v128 (simdIns32 (simdTrn2_8h (r0 4) (r0 5)) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) c560) 3))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 4) (r0 5) c520) 3 (lane32 (simdZip1_8h (r0 6) (r0 7)) 3))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 0) (r0 1) c510) 1 (lane32 (simdTrn2_8h (r0 2) (r0 3)) 1))),
  .val (.v128 (simdIns32 (simdZip2_8h (r0 0) (r0 1)) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) c530) 1))),
  .val (.bool half), .val (.int .w64 nextOuterIdx), .val (.int .w64 (cbd2NextHalfOff half)),
  .ptr 1 64, .ptr 2 (cbd2HalfOff half)
]

private theorem step_b177_exact (ab0 e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8)) :
    let c0 := word128OfBytesLE bs64 0
    let c1 := word128OfBytesLE bs64 16
    let c2 := word128OfBytesLE bs64 32
    let c3 := word128OfBytesLE bs64 48
    let t1 := simdDeinterleave4_16b 0 c0 c1 c2 c3
    let t2 := simdDeinterleave4_16b 1 c0 c1 c2 c3
    let t3 := simdDeinterleave4_16b 2 c0 c1 c2 c3
    let t4 := simdDeinterleave4_16b 3 c0 c1 c2 c3
    let w4_7 := hwGatherU32x4 t1 t2 t3 t4 c480
    let w0_3 := hwGatherU32x4 t1 t2 t3 t4 c490
    let w12_15 := hwGatherU32x4 t1 t2 t3 t4 c460
    let w8_11 := hwGatherU32x4 t1 t2 t3 t4 c470
    let m55 := 0x55555555555555555555555555555555#128
    let e0 := simdUshr4s w0_3 1 &&& m55
    let o0 := w0_3 &&& m55
    let e1 := simdUshr4s w4_7 1 &&& m55
    let o1 := w4_7 &&& m55
    let e2 := simdUshr4s w8_11 1 &&& m55
    let o2 := w8_11 &&& m55
    let e3 := simdUshr4s w12_15 1 &&& m55
    let o3 := w12_15 &&& m55
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk) }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 177
      [.val (.int .w64 e1Base), .ptr 2 0, .val (.int .w64 outerIdx), .val (.int .w64 zetasPtr),
       .val (.int .w64 polyInPtr), .val (.int .w64 nextOuterIdx),
       .val (.int .w64 (BitVec.ofNat 64 (cbd2HalfOff half))), .ptr 1 0]
      [sbuf0, sbuf1, sbuf2] =
    some (178,
      cbd2E1Args178 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half
        e0 o0 e1 o1 (simdAdd4s e1 o1) e2 o2 (simdAdd4s e2 o2) e3 o3 (simdAdd4s e3 o3),
      [sbuf0, sbuf1, sbuf2]) := by
  cases half <;> rfl

private theorem step_b178_exact (ab0 e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (e0 o0 e1 o1 s1 e2 o2 s2 e3 o3 s3 : BitVec 128) :
    let s0 := simdAdd4s e0 o0
    let lo0 := simdUzp1_8h s0 s1
    let hi0 := simdUzp2_8h s0 s1
    let ah0 := simdAddhn2_8h (simdAddhn4h e0 o0) e1 o1
    let lo1 := simdUzp1_8h s2 s3
    let hi1 := simdUzp2_8h s2 s3
    let ah1 := simdAddhn2_8h (simdAddhn4h e2 o2) e3 o3
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk) }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 178
      (cbd2E1Args178 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half e0 o0 e1 o1 s1 e2 o2 s2 e3 o3 s3)
      [sbuf0, sbuf1, sbuf2] =
    some (179,
      cbd2E1Args179 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half lo0 hi0 ah0 lo1 hi1 ah1,
      [sbuf0, sbuf1, sbuf2]) := by
  cases half <;> rfl

private theorem step_b179_exact (ab0 e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) :
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk) }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 179
      (cbd2E1Args179 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half lo0 hi0 ah0 lo1 hi1 ah1)
      [sbuf0, sbuf1, sbuf2] =
    some (180,
      cbd2E1Args180 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half
        (hwCbd2Row lo0 hi0 ah0) (hwCbd2Row lo1 hi1 ah1),
      [{ sbuf0 with cache16 := cbd2ScrCache1 (hwCbd2Row lo0 hi0 ah0) }, sbuf1, sbuf2]) := by
  cases half <;>
    simp only [cbd2E1Args179, cbd2E1Args180, cbd2ScrCache1, hwCbd2Row, cbd2HalfOff, cbd2NextHalfOff,
      cbd2_dup8x16_ff03, cbd2_dup8x16_ffc3, cbd2_dup8x16_fff3] <;>
    rfl

private theorem step_b180_exact (ab0 e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (r0 r1 : Fin 8 → BitVec 128) :
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk), cache16 := cbd2ScrCache1 r0 }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 180
      (cbd2E1Args180 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half r0 r1)
      [sbuf0, sbuf1, sbuf2] =
    some (181,
      cbd2E1Args181 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half r0 r1,
      [{ sbuf0 with cache16 := cbd2ScrCache2 r0 r1 }, sbuf1, sbuf2]) := by
  cases half <;> rfl

private theorem step_b181_exact (ab0 e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (r0 r1 : Fin 8 → BitVec 128) :
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk), cache16 := cbd2ScrCache2 r0 r1 }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 181
      (cbd2E1Args181 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half r0 r1)
      [sbuf0, sbuf1, sbuf2] =
    some (182,
      cbd2E1Args182 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half r0,
      [sbuf0, sbuf1, { sbuf2 with cache16 := cbd2OutCacheHi half r1 }]) := by
  cases half <;> rfl

private theorem step_b182_exact (ab0 e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (r0 r1 : Fin 8 → BitVec 128) :
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk), cache16 := cbd2ScrCache2 r0 r1 }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk, cache16 := cbd2OutCacheHi half r1 }
    match mlkemV5Encaps1_l1.blocks[182]? with
    | some blk182 =>
        blk182.term = .condBr 0 177 [54, 53, 51, 50, 42, 32, 31, 30] 183 [54, 53, 51, 50, 42, 32] ∧
        ∃ senv',
          stepMlKemOpsFast cbd2SymMap cbd2AllocaMap blk182.ops
            (cbd2E1Args182 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half r0).reverse
            [sbuf0, sbuf1, sbuf2] =
          some (senv', [sbuf0, sbuf1, { sbuf2 with cache16 := cbd2OutCacheFull half r0 r1 }]) ∧
          MlKemV5BufSim.symEnvGet senv' 0 = .val (.bool (!half)) ∧
          ([54, 53, 51, 50, 42, 32, 31, 30].map (MlKemV5BufSim.symEnvGet senv')) =
            [.val (.int .w64 e1Base), .ptr 2 0, .val (.int .w64 outerIdx), .val (.int .w64 zetasPtr),
             .val (.int .w64 polyInPtr), .val (.int .w64 nextOuterIdx),
             .val (.int .w64 (cbd2NextHalfOff half)), .ptr 1 64] ∧
          ([54, 53, 51, 50, 42, 32].map (MlKemV5BufSim.symEnvGet senv')) =
            [.val (.int .w64 e1Base), .ptr 2 0, .val (.int .w64 outerIdx), .val (.int .w64 zetasPtr),
             .val (.int .w64 polyInPtr), .val (.int .w64 nextOuterIdx)]
    | none => False := by
  cases half <;> exact ⟨rfl, _, rfl, rfl, rfl, rfl⟩

private theorem step_b176_exact (ab0 e1Base polyInPtr zetasPtr : BitVec 64)
    (i : Fin 3) (lowChunk : Nat → BitVec 128) :
    let sbuf0 : SymBuf := { base := ab0, len := 0x12d0, chunk16 := some lowChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 176
      [.val (.int .w64 e1Base), .ptr 0 0x10d0, .val (.int .w64 (BitVec.ofNat 64 i.val)),
       .val (.int .w64 zetasPtr), .val (.int .w64 polyInPtr)]
      [sbuf0] =
    some (177,
      [.val (.int .w64 e1Base), .ptr 0 0x10d0, .val (.int .w64 (BitVec.ofNat 64 i.val)),
       .val (.int .w64 zetasPtr), .val (.int .w64 polyInPtr),
       .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))), .val (.int .w64 0#64),
       .val (.int .w64 (0#64 ||| polyInPtr))],
      [{ sbuf0 with cache16 := (List.range 32).map fun k => (0x10d0 + 16 * k, 0#128) }]) := by
  fin_cases i <;> rfl

private theorem step_b183_exact (ab0 e1Base polyInPtr zetasPtr : BitVec 64)
    (i : Fin 3) (lowChunk e1Chunk : Nat → BitVec 128) :
    let sbuf0 : SymBuf := { base := ab0, len := 0x12d0, chunk16 := some lowChunk }
    let sbuf1 : SymBuf := { base := e1Base, len := 1536, dq := .full, chunk16 := some e1Chunk }
    match mlkemV5Encaps1_l1.blocks[183]? with
    | some blk183 =>
        blk183.term = .condBr 0 176 [146, 145, 115, 143, 123] 184 [143] ∧
        ∃ senv',
          stepMlKemOpsFast cbd2SymMap cbd2AllocaMap blk183.ops
            ([.ptr 1 0, .ptr 0 0x10d0, .val (.int .w64 (BitVec.ofNat 64 i.val)),
              .val (.int .w64 zetasPtr), .val (.int .w64 polyInPtr),
              .val (.int .w64 (BitVec.ofNat 64 (i.val + 1)))].reverse)
            [sbuf0, sbuf1] =
          some (senv', [sbuf0, { sbuf1 with cache16 := (List.range 32).reverse.map fun k => (512 * i.val + 16 * k, lowChunk (269 + k)) }]) ∧
          MlKemV5BufSim.symEnvGet senv' 0 = .val (.bool (decide (i.val + 1 ≠ 3))) ∧
          ([146, 145, 115, 143, 123].map (MlKemV5BufSim.symEnvGet senv')) =
            [.ptr 1 0, .ptr 0 0x10d0, .val (.int .w64 (BitVec.ofNat 64 (i.val + 1))),
             .val (.int .w64 zetasPtr), .val (.int .w64 (polyInPtr + 128#64))] ∧
          ([143].map (MlKemV5BufSim.symEnvGet senv')) = [.val (.int .w64 zetasPtr)]
    | none => False := by
  fin_cases i <;> exact ⟨rfl, _, rfl, rfl, rfl, rfl⟩

/-! ### `e2` CBD2 Half-Loop Exact Block Steps (`b186..b191`) -/

private def cbd2E2Args187 (zetasPtr : BitVec 64) (half : Bool)
    (e0 o0 e1 o1 s1 e2 o2 s2 e3 o3 s3 : BitVec 128) : List SymVal := [
  .ptr 2 0, .val (.v128 s3), .val (.int .w64 (BitVec.ofNat 64 (cbd2HalfOff half))),
  .val (.int .w64 zetasPtr), .val (.v128 o3), .val (.v128 e0), .val (.v128 o1),
  .val (.v128 o2), .val (.v128 e2), .val (.v128 cbdM3), .ptr 1 64,
  .val (.v128 s2), .val (.v128 s1), .val (.v128 e3), .val (.v128 o0), .val (.v128 e1),
  .ptr 0 1776, .ptr 0 1744
]

private def cbd2E2Args188 (zetasPtr : BitVec 64) (half : Bool)
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) : List SymVal :=
  let r0_0 := simdSub8h (lo0 &&& cbdM3) (simdUshr8h lo0 2 &&& cbdM3)
  let r0_1 := simdSub8h (simdUshr8h lo0 4 &&& cbdM3) (simdUshr8h lo0 6 &&& cbdM3)
  let r0_2 := simdSub8h (simdUshr8h lo0 8 &&& dup8x16 0xff03#16) (simdUshr8h lo0 10 &&& dup8x16 0xffc3#16)
  let r0_3 := simdSub8h (simdUshr8h lo0 12 &&& dup8x16 0xfff3#16) (simdUshr8h lo0 14)
  let r0_5 := simdSub8h (simdUshr8h hi0 4 &&& cbdM3) (simdUshr8h hi0 6 &&& cbdM3)
  let r1_0 := simdSub8h (lo1 &&& cbdM3) (simdUshr8h lo1 2 &&& cbdM3)
  let r1_1 := simdSub8h (simdUshr8h lo1 4 &&& cbdM3) (simdUshr8h lo1 6 &&& cbdM3)
  let r1_3 := simdSub8h (simdUshr8h lo1 12 &&& dup8x16 0xfff3#16) (simdUshr8h lo1 14)
  let r1_5 := simdSub8h (simdUshr8h hi1 4 &&& cbdM3) (simdUshr8h hi1 6 &&& cbdM3)
  [
    .ptr 2 0, .val (.v128 (simdZip1_8h r0_0 r0_1)),
    .val (.int .w64 (BitVec.ofNat 64 (cbd2HalfOff half))), .val (.int .w64 zetasPtr),
    .val (.v128 r0_5), .val (.v128 hi1), .val (.v128 (simdUshr8h hi0 2 &&& cbdM3)),
    .val (.v128 r0_2), .val (.v128 r0_3), .val (.v128 r1_1), .val (.v128 hi0),
    .val (.v128 ah1), .val (.v128 (simdUshr8h hi1 14)),
    .val (.v128 (simdUshr8h lo1 10 &&& dup8x16 0xffc3#16)), .val (.v128 cbdM3),
    .val (.v128 (simdUshr8h lo1 8 &&& dup8x16 0xff03#16)),
    .val (.v128 r0_0), .val (.v128 r0_1), .ptr 1 64,
    .val (.v128 (ah0 &&& cbdM3)), .val (.v128 (simdUshr8h hi0 10)),
    .val (.v128 (simdUshr8h hi1 10)), .val (.v128 c570),
    .val (.v128 r1_0), .val (.v128 r1_3), .val (.v128 (simdUshr8h hi0 14)),
    .val (.v128 (simdUshr8h hi0 12)), .val (.v128 r1_5),
    .ptr 0 1776, .ptr 0 1744
  ]

private def cbd2E2Args189 (zetasPtr : BitVec 64) (half : Bool)
    (r0 r1 : Fin 8 → BitVec 128) : List SymVal := [
  .ptr 2 0, .val (.v128 (simdZip1_8h (r1 2) (r1 3))),
  .val (.int .w64 (cbd2NextHalfOff half)), .val (.int .w64 zetasPtr),
  .val (.v128 c550), .val (.v128 (simdTbl2_16b (r0 2) (r0 3) c530)), .val (.v128 c520),
  .val (.v128 (r0 2)), .val (.v128 (r0 3)), .val (.v128 (r1 4)), .val (.v128 (r1 1)),
  .val (.v128 c580),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 0) (r0 1) c580) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) c570) 1))),
  .val (.v128 (r1 2)),
  .val (.v128 (simdIns32 (simdZip1_8h (r1 0) (r1 1)) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) c4a0) 1))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 4) (r1 5) c4c0) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) c4b0) 3))),
  .val (.v128 (r1 6)), .val (.v128 (r1 7)), .val (.v128 c500), .val (.v128 c560),
  .val (.v128 (r0 0)), .val (.v128 (r0 1)), .ptr 1 64,
  .val (.v128 (simdTbl2_16b (r1 4) (r1 5) c5b0)), .val (.v128 c530), .val (.v128 c4f0),
  .val (.v128 (simdTbl2_16b (r0 0) (r0 1) c4f0)), .val (.v128 c570),
  .val (.v128 (r1 0)), .val (.v128 (r1 3)), .val (.v128 c5b0),
  .val (.bool half), .val (.v128 (r1 5)),
  .ptr 2 (cbd2HalfOff half), .ptr 0 1744
]

private def cbd2E2Args190 (zetasPtr : BitVec 64) (half : Bool)
    (r0 r1 : Fin 8 → BitVec 128) : List SymVal := [
  .ptr 2 0,
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 0) (r1 1) c580) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) c570) 1))),
  .val (.int .w64 (cbd2NextHalfOff half)), .val (.int .w64 zetasPtr),
  .val (.v128 (simdIns32 (simdTrn1_8h (r1 4) (r1 5)) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) c540) 3))),
  .val (.v128 (simdTbl2_16b (r1 0) (r1 1) c510)), .val (.v128 c520),
  .val (.v128 (simdTbl2_16b (r1 6) (r1 7) c500)), .val (.v128 c4e0),
  .val (.v128 (simdTbl2_16b (r0 0) (r0 1) c5a0)),
  .val (.v128 (simdZip1_8h (r1 4) (r1 5))), .val (.v128 (simdZip1_8h (r1 2) (r1 3))),
  .val (.v128 (simdTrn2_8h (r1 0) (r1 1))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 4) (r1 5) c520) 3 (lane32 (simdZip1_8h (r1 6) (r1 7)) 3))),
  .val (.v128 c4d0),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 4) (r1 5) c4e0) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) c4d0) 3))),
  .val (.v128 c500), .val (.v128 c560), .val (.v128 c540), .ptr 1 64,
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 4) (r1 5) c5b0) 3 (lane32 (simdZip2_8h (r1 6) (r1 7)) 3))),
  .val (.v128 (simdIns32 (simdTrn2_8h (r1 4) (r1 5)) 3 (lane32 (simdTbl2_16b (r1 6) (r1 7) c560) 3))),
  .val (.v128 (simdIns32 (simdZip2_8h (r1 4) (r1 5)) 3 (lane32 (simdTrn1_8h (r1 6) (r1 7)) 3))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 0) (r1 1) c550) 1 (lane32 (simdZip2_8h (r1 2) (r1 3)) 1))),
  .val (.v128 (simdIns32 (simdZip2_8h (r1 0) (r1 1)) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) c530) 1))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r1 0) (r1 1) c5a0) 1 (lane32 (simdTbl2_16b (r1 2) (r1 3) c590) 1))),
  .val (.v128 (simdTbl2_16b (r1 0) (r1 1) c4f0)), .val (.v128 c5b0),
  .val (.bool half), .ptr 2 (cbd2HalfOff half), .ptr 0 1744
]

private def cbd2E2Args191 (zetasPtr : BitVec 64) (half : Bool)
    (r0 : Fin 8 → BitVec 128) : List SymVal := [
  .ptr 2 0, .val (.v128 (simdZip1_8h (r0 2) (r0 3))),
  .val (.int .w64 (cbd2NextHalfOff half)), .val (.int .w64 zetasPtr),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 0) (r0 1) c580) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) c570) 1))),
  .val (.v128 (simdIns32 (simdTrn1_8h (r0 4) (r0 5)) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) c540) 3))),
  .val (.v128 (hwTranspose8x8 (r0 0) (r0 1) (r0 2) (r0 3) (r0 4) (r0 5) (r0 6) (r0 7) 7)),
  .val (.v128 (simdIns32 (simdZip1_8h (r0 4) (r0 5)) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) c500) 3))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 0) (r0 1) c4f0) 1 (lane32 (simdTrn1_8h (r0 2) (r0 3)) 1))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 4) (r0 5) c4e0) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) c4d0) 3))),
  .val (.v128 (simdTbl2_16b (r0 4) (r0 5) c4c0)), .ptr 1 64,
  .val (.v128 (simdTbl2_16b (r0 6) (r0 7) c4b0)), .val (.v128 (simdTbl2_16b (r0 2) (r0 3) c4a0)),
  .val (.v128 (simdTrn2_8h (r0 0) (r0 1))),
  .val (.v128 (simdIns32 (simdZip2_8h (r0 4) (r0 5)) 3 (lane32 (simdTrn1_8h (r0 6) (r0 7)) 3))),
  .val (.v128 (simdIns32 (simdTrn2_8h (r0 4) (r0 5)) 3 (lane32 (simdTbl2_16b (r0 6) (r0 7) c560) 3))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 4) (r0 5) c520) 3 (lane32 (simdZip1_8h (r0 6) (r0 7)) 3))),
  .val (.v128 (simdIns32 (simdTbl2_16b (r0 0) (r0 1) c510) 1 (lane32 (simdTrn2_8h (r0 2) (r0 3)) 1))),
  .val (.v128 (simdIns32 (simdZip2_8h (r0 0) (r0 1)) 1 (lane32 (simdTbl2_16b (r0 2) (r0 3) c530) 1))),
  .val (.bool half), .ptr 2 (cbd2HalfOff half)
]

private theorem step_b186_exact (ab0 outBase inPtr zetasPtr : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8)) :
    let c0 := word128OfBytesLE bs64 0
    let c1 := word128OfBytesLE bs64 16
    let c2 := word128OfBytesLE bs64 32
    let c3 := word128OfBytesLE bs64 48
    let t1 := simdDeinterleave4_16b 0 c0 c1 c2 c3
    let t2 := simdDeinterleave4_16b 1 c0 c1 c2 c3
    let t3 := simdDeinterleave4_16b 2 c0 c1 c2 c3
    let t4 := simdDeinterleave4_16b 3 c0 c1 c2 c3
    let w4_7 := hwGatherU32x4 t1 t2 t3 t4 c480
    let w0_3 := hwGatherU32x4 t1 t2 t3 t4 c490
    let w12_15 := hwGatherU32x4 t1 t2 t3 t4 c460
    let w8_11 := hwGatherU32x4 t1 t2 t3 t4 c470
    let m55 := 0x55555555555555555555555555555555#128
    let e0 := simdUshr4s w0_3 1 &&& m55
    let o0 := w0_3 &&& m55
    let e1 := simdUshr4s w4_7 1 &&& m55
    let o1 := w4_7 &&& m55
    let e2 := simdUshr4s w8_11 1 &&& m55
    let o2 := w8_11 &&& m55
    let e3 := simdUshr4s w12_15 1 &&& m55
    let o3 := w12_15 &&& m55
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk) }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 186
      [.ptr 2 0, .val (.int .w64 (BitVec.ofNat 64 (cbd2HalfOff half))),
       .val (.int .w64 zetasPtr), .ptr 1 0]
      [sbuf0, sbuf1, sbuf2] =
    some (187,
      cbd2E2Args187 zetasPtr half
        e0 o0 e1 o1 (simdAdd4s e1 o1) e2 o2 (simdAdd4s e2 o2) e3 o3 (simdAdd4s e3 o3),
      [sbuf0, sbuf1, sbuf2]) := by
  cases half <;> rfl

private theorem step_b187_exact (ab0 outBase inPtr zetasPtr : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (e0 o0 e1 o1 s1 e2 o2 s2 e3 o3 s3 : BitVec 128) :
    let s0 := simdAdd4s e0 o0
    let lo0 := simdUzp1_8h s0 s1
    let hi0 := simdUzp2_8h s0 s1
    let ah0 := simdAddhn2_8h (simdAddhn4h e0 o0) e1 o1
    let lo1 := simdUzp1_8h s2 s3
    let hi1 := simdUzp2_8h s2 s3
    let ah1 := simdAddhn2_8h (simdAddhn4h e2 o2) e3 o3
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk) }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 187
      (cbd2E2Args187 zetasPtr half e0 o0 e1 o1 s1 e2 o2 s2 e3 o3 s3)
      [sbuf0, sbuf1, sbuf2] =
    some (188,
      cbd2E2Args188 zetasPtr half lo0 hi0 ah0 lo1 hi1 ah1,
      [sbuf0, sbuf1, sbuf2]) := by
  cases half <;> rfl

private theorem step_b188_exact (ab0 outBase inPtr zetasPtr : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) :
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk) }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 188
      (cbd2E2Args188 zetasPtr half lo0 hi0 ah0 lo1 hi1 ah1)
      [sbuf0, sbuf1, sbuf2] =
    some (189,
      cbd2E2Args189 zetasPtr half (hwCbd2Row lo0 hi0 ah0) (hwCbd2Row lo1 hi1 ah1),
      [{ sbuf0 with cache16 := cbd2ScrCache1 (hwCbd2Row lo0 hi0 ah0) }, sbuf1, sbuf2]) := by
  cases half <;>
    simp only [cbd2E2Args188, cbd2E2Args189, cbd2ScrCache1, hwCbd2Row, cbd2HalfOff, cbd2NextHalfOff,
      cbd2_dup8x16_ff03, cbd2_dup8x16_ffc3, cbd2_dup8x16_fff3] <;>
    rfl

private theorem step_b189_exact (ab0 outBase inPtr zetasPtr : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (r0 r1 : Fin 8 → BitVec 128) :
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk), cache16 := cbd2ScrCache1 r0 }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 189
      (cbd2E2Args189 zetasPtr half r0 r1)
      [sbuf0, sbuf1, sbuf2] =
    some (190,
      cbd2E2Args190 zetasPtr half r0 r1,
      [{ sbuf0 with cache16 := cbd2ScrCache2 r0 r1 }, sbuf1, sbuf2]) := by
  cases half <;> rfl

private theorem step_b190_exact (ab0 outBase inPtr zetasPtr : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (r0 r1 : Fin 8 → BitVec 128) :
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk), cache16 := cbd2ScrCache2 r0 r1 }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
    MlKemV5BufSim.stepBlockBrFast mlkemV5Encaps1_l1 cbd2SymMap cbd2AllocaMap 190
      (cbd2E2Args190 zetasPtr half r0 r1)
      [sbuf0, sbuf1, sbuf2] =
    some (191,
      cbd2E2Args191 zetasPtr half r0,
      [sbuf0, sbuf1, { sbuf2 with cache16 := cbd2OutCacheHi half r1 }]) := by
  cases half <;> rfl

private theorem step_b191_exact (ab0 outBase inPtr zetasPtr : BitVec 64)
    (half : Bool) (origChunk outChunk : Nat → BitVec 128) (bs64 : List (BitVec 8))
    (r0 r1 : Fin 8 → BitVec 128) :
    let sbuf0 : SymBuf := { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk), cache16 := cbd2ScrCache2 r0 r1 }
    let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some (fun k => word128OfBytesLE bs64 (16 * k)) }
    let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk, cache16 := cbd2OutCacheHi half r1 }
    match mlkemV5Encaps1_l1.blocks[191]? with
    | some blk191 =>
        blk191.term = .condBr 0 186 [50, 48, 47, 39] 192 [47] ∧
        ∃ senv',
          stepMlKemOpsFast cbd2SymMap cbd2AllocaMap blk191.ops
            (cbd2E2Args191 zetasPtr half r0).reverse
            [sbuf0, sbuf1, sbuf2] =
          some (senv', [sbuf0, sbuf1, { sbuf2 with cache16 := cbd2OutCacheFull half r0 r1 }]) ∧
          MlKemV5BufSim.symEnvGet senv' 0 = .val (.bool (!half)) ∧
          ([50, 48, 47, 39].map (MlKemV5BufSim.symEnvGet senv')) =
            [.ptr 2 0, .val (.int .w64 (cbd2NextHalfOff half)),
             .val (.int .w64 zetasPtr), .ptr 1 64] ∧
          ([47].map (MlKemV5BufSim.symEnvGet senv')) = [.val (.int .w64 zetasPtr)]
    | none => False := by
  cases half <;> exact ⟨rfl, _, rfl, rfl, rfl, rfl⟩

/-! ## 4. Chunk, Slice, & Composed CBD2 Loop Theorems (`b176..b183` → `b184`, `b186..b191` → `b192`) -/

private theorem encodeLE_w128_eq (v : BitVec 128) : Val.encodeLE .w128 (.v128 v) = leBytes128 v := by
  rfl

private theorem list_eq_of_chunks16 {a b : List (BitVec 8)} :
    ∀ {n : Nat}, a.length = 16 * n → b.length = 16 * n →
      (∀ k < n, (a.drop (16 * k)).take 16 = (b.drop (16 * k)).take 16) → a = b
  | 0, ha, hb, _ => by
      have ha0 : a.length = 0 := by omega
      have hb0 : b.length = 0 := by omega
      rw [List.eq_nil_of_length_eq_zero ha0, List.eq_nil_of_length_eq_zero hb0]
  | n + 1, ha, hb, h => by
      have h0 : a.take 16 = b.take 16 := by simpa using h 0 (by omega)
      have htail : a.drop 16 = b.drop 16 := by
        apply list_eq_of_chunks16 (n := n) (by simp [ha]; omega) (by simp [hb]; omega)
        intro k hk
        simpa [List.drop_drop, Nat.mul_add, Nat.add_comm] using h (k + 1) (by omega)
      rw [← List.take_append_drop 16 a, ← List.take_append_drop 16 b, h0, htail]

private theorem slice16_word128 {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    (bs.drop off).take 16 = Val.encodeLE .w128 (.v128 (word128OfBytesLE bs off)) := by
  rw [encodeLE_w128_eq]
  exact (AtomSep.Solvers.leBytes128_word128OfBytesLE_seg h).symm

private theorem symBuf_init_chunk16_noConst {base : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    {f : Nat → BitVec 128} (hlen : bs.length = len) (hB : len ≤ 2 ^ 64)
    (hC : ∀ k, 16 * k + 16 ≤ bs.length → (bs.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (f k))) :
    SymBuf.Matches { base := base, len := len, chunk16 := some f } (.init base .full bs) :=
  ⟨bs, rfl, hlen, hB, fun _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h),
    fun _ k h _ hLt => (by cases h; exact hC k (by simpa [hlen] using hLt))⟩

private theorem cbd2CstBytes_length : cbd2CstBytes.length = 352 := by
  decide

private theorem cbd2CstBytes_chunk16 {k : Nat} (hk : k < 22) :
    (cbd2CstBytes.drop (16 * k)).take 16 = Val.encodeLE .w128 (.v128 (cbd2CstVecDec k)) := by
  rw [encodeLE_w128_eq, ← cbd2CstVec_eq_dec k]
  revert k hk
  decide

private theorem cbd2LowChunk_matches {ab0 : BitVec 64} {bs : List (BitVec 8)}
    (hlen : bs.length = 0x8b0) (hCst : (bs.drop 0x750).take 352 = cbd2CstBytes) :
    SymBuf.Matches { base := ab0, len := 0x8b0, chunk16 := some (cbd2LowChunk fun k => word128OfBytesLE bs (16 * k)) }
      (.init ab0 .full bs) :=
  symBuf_init_chunk16_noConst hlen (by omega) fun k hk => by
    dsimp only [cbd2LowChunk]
    split
    · rename_i hRng
      have hk22 : k - 0x75 < 22 := by omega
      have hslice : (bs.drop (16 * k)).take 16 = (cbd2CstBytes.drop (16 * (k - 0x75))).take 16 := by
        rw [← hCst, List.drop_take, List.take_take, List.drop_drop]
        have h1 : 0x750 + 16 * (k - 0x75) = 16 * k := by omega
        have h2 : min 16 (352 - 16 * (k - 0x75)) = 16 := by omega
        rw [h1, h2]
      rw [hslice]
      exact cbd2CstBytes_chunk16 hk22
    · exact slice16_word128 hk

private theorem lookupNat_cbd2ScrCache2_low (r0 r1 : Fin 8 → BitVec 128) (k : Nat) (hk : k < 0x5c) :
    lookupNat (cbd2ScrCache2 r0 r1) (16 * k) = none := by
  have hlt : 16 * k < 0x5c0 := by omega
  dsimp only [cbd2ScrCache2, cbd2ScrCache1, List.cons_append, List.nil_append, lookupNat]
  repeat (rw [ite_eq_right (by simp [Nat.beq_eq]; omega)])

private theorem lookupNat_cbd2ScrCache2_cst (r0 r1 : Fin 8 → BitVec 128) (k : Nat) (hk : 0x75 ≤ k) :
    lookupNat (cbd2ScrCache2 r0 r1) (16 * k) = none := by
  have hge : 0x750 ≤ 16 * k := by omega
  dsimp only [cbd2ScrCache2, cbd2ScrCache1, List.cons_append, List.nil_append, lookupNat]
  repeat (rw [ite_eq_right (by simp [Nat.beq_eq]; omega)])

private theorem lookupNat_cbd2OutCacheFull (half : Bool) (lo0 hi0 ah0 lo1 hi1 ah1 : BitVec 128) (m : Fin 16) :
    lookupNat (cbd2OutCacheFull half (hwCbd2Row lo0 hi0 ah0) (hwCbd2Row lo1 hi1 ah1))
      (cbd2HalfOff half + 16 * m.val) = some (hwCbd2PartB lo0 hi0 ah0 lo1 hi1 ah1 m) := by
  cases half <;> fin_cases m <;>
    simp only [cbd2OutCacheFull, cbd2OutCacheHi, cbd2HalfOff, hwCbd2PartB, lookupNat,
      List.cons_append, List.nil_append] <;>
    rfl

private theorem lookupNat_cbd2OutCacheFull_other (r0 r1 : Fin 8 → BitVec 128) (k : Nat) (hk : k < 16) :
    lookupNat (cbd2OutCacheFull true r0 r1) (16 * k) = none := by
  have hlt : 16 * k < 256 := by omega
  dsimp only [cbd2OutCacheFull, cbd2OutCacheHi, cbd2HalfOff, List.cons_append, List.nil_append, lookupNat]
  repeat (rw [ite_eq_right (by simp [Nat.beq_eq]; omega)])

private theorem bufReaches_of_stepBlockBrFast
    {fn : V4Fn} {symMap : SymId → Option SymVal} {allocaMap : AllocaId → Option SymVal}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {bases : Nat → BitVec 64} {Stop : StepOutcome → BufMem → Prop}
    {b nextBlk : BlockId} {sargs sargs' : List SymVal} {sbufs sbufs' : List SymBuf}
    {rs : RegEnv} {m : BufMem}
    (hBases : ∀ i sb, sbufs[i]? = some sb → sb.base = bases i)
    (hSym : ∀ s sv, symMap s = some sv → sv.eval bases = .int .w64 (symAddr s))
    (hAlloca : ∀ slot sv, allocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot))
    (hStep : MlKemV5BufSim.stepBlockBrFast fn symMap allocaMap b sargs sbufs = some (nextBlk, sargs', sbufs'))
    (hMatch : SymBufsMatch sbufs m)
    (hNext : ∀ m', SymBufsMatch sbufs' m' →
      BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
        nextBlk (sargs'.map (SymVal.eval bases)) rs m' arm64BufRawSem) :
    BufReaches (promoteFn fn Mem2RegPlan.empty) symAddr ab tls Stop
      b (sargs.map (SymVal.eval bases)) rs m arm64BufRawSem := by
  have hRun : runBrChain fn symMap allocaMap 1 b sargs sbufs = some (nextBlk, sargs', sbufs') := by
    simp only [runBrChain, hStep, Option.bind_some]
  exact bufReaches_runBrChain 1 hBases hSym hAlloca hRun hMatch hNext

private theorem ptsTo_split_at (addr : BitVec 64) {bs : List (BitVec 8)} (n : Nat)
    (hn : n ≤ bs.length) (hB : bs.length ≤ 2 ^ 64) :
    ptsTo addr .full bs =
      (ptsTo addr .full (bs.take n) ∗ ptsTo (addr + BitVec.ofNat 64 n) .full (bs.drop n)) := by
  have hLen : (bs.take n).length = n := List.length_take_of_le hn
  conv_lhs => rw [← List.take_append_drop n bs]
  rw [ptsTo_append (by simp; omega), hLen]

/-- One half-iteration (`b177..b182`) of the `e1` CBD2 inner loop in `arm64WpPromotedBlock`. -/
private theorem phase4_cbd2_e1_half_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx : BitVec 64}
    {lowBs bs64 outBs : List (BitVec 8)} (half : Bool)
    (hLowLen : lowBs.length = 0x8b0)
    (hCst : (lowBs.drop 0x750).take 352 = cbd2CstBytes)
    (hBs64Len : bs64.length = 64)
    (hOutLen : outBs.length = 512)
    (hCont : ∀ lowBs' outBs' : List (BitVec 8),
      lowBs'.length = 0x8b0 →
      outBs'.length = 512 →
      lowBs'.take 0x5c0 = lowBs.take 0x5c0 →
      (lowBs'.drop 0x750).take 352 = cbd2CstBytes →
      (∀ m : Fin 16, (outBs'.drop (cbd2HalfOff half + 16 * m.val)).take 16 =
        leBytes128 (hwCbd2OutVec bs64 m)) →
      (half = true → outBs'.take 256 = outBs.take 256) →
      (ptsTo (ab 0) .full lowBs' ∗ ptsTo inPtr .full bs64 ∗ ptsTo outBase .full outBs' ∗ F) ⊢
        if half then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
            post tailPost 183
            [.int .w64 e1Base, .int .w64 outBase, .int .w64 outerIdx, .int .w64 zetasPtr,
             .int .w64 polyInPtr, .int .w64 nextOuterIdx] []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
            post tailPost 177
            [.int .w64 e1Base, .int .w64 outBase, .int .w64 outerIdx, .int .w64 zetasPtr,
             .int .w64 polyInPtr, .int .w64 nextOuterIdx, .int .w64 256#64, .int .w64 (inPtr + 64#64)] []) :
    (ptsTo (ab 0) .full lowBs ∗ ptsTo inPtr .full bs64 ∗ ptsTo outBase .full outBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 177
        [.int .w64 e1Base, .int .w64 outBase, .int .w64 outerIdx, .int .w64 zetasPtr,
         .int .w64 polyInPtr, .int .w64 nextOuterIdx,
         .int .w64 (BitVec.ofNat 64 (cbd2HalfOff half)), .int .w64 inPtr] [] := by
  let origChunk : Nat → BitVec 128 := fun k => word128OfBytesLE lowBs (16 * k)
  let inChunk : Nat → BitVec 128 := fun k => word128OfBytesLE bs64 (16 * k)
  let outChunk : Nat → BitVec 128 := fun k => word128OfBytesLE outBs (16 * k)
  let sbuf0 : SymBuf := { base := ab 0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk) }
  let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some inChunk }
  let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
  let sbufs0 := [sbuf0, sbuf1, sbuf2]
  let bases := symBases sbufs0
  have hBases0 : ∀ i sb, sbufs0[i]? = some sb → sb.base = bases i := symBases_agree sbufs0
  have hSym : ∀ s sv, cbd2SymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  have hAlloca : ∀ slot sv, cbd2AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h
    simp only [cbd2AllocaMap] at h
    split at h
    · rename_i hs; cases h; have : slot = 0 := beq_iff_eq.mp hs; subst this; rfl
    · cases h
  have hM0 : sbuf0.Matches (.init (ab 0) .full lowBs) := cbd2LowChunk_matches hLowLen hCst
  have hM1 : sbuf1.Matches (.init inPtr .full bs64) := by
    simpa [sbuf1, hBs64Len] using SymBuf.Matches.init_chunk16 (base := inPtr) (dq := .full) (bs := bs64)
      (f := inChunk) (by omega) (fun k hk => slice16_word128 hk)
  have hM2 : sbuf2.Matches (.init outBase .full outBs) :=
    symBuf_init_chunk16_noConst hOutLen (by omega) (fun k hk => slice16_word128 hk)
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full lowBs, .init inPtr .full bs64, .init outBase .full outBs] :=
    symBufsMatch_cons hM0 (symBufsMatch_cons hM1 (symBufsMatch_cons hM2 symBufsMatch_nil))
  let pA := hwCbd2PartA bs64
  let lo0 := pA.1
  let hi0 := pA.2.1
  let ah0 := pA.2.2.1
  let lo1 := pA.2.2.2.1
  let hi1 := pA.2.2.2.2.1
  let ah1 := pA.2.2.2.2.2
  let r0 := hwCbd2Row lo0 hi0 ah0
  let r1 := hwCbd2Row lo1 hi1 ah1
  let sbuf0_1 := { sbuf0 with cache16 := cbd2ScrCache1 r0 }
  let sbuf0_2 := { sbuf0 with cache16 := cbd2ScrCache2 r0 r1 }
  let sbuf2_1 := { sbuf2 with cache16 := cbd2OutCacheHi half r1 }
  let sbuf2_2 := { sbuf2 with cache16 := cbd2OutCacheFull half r0 r1 }
  let nextBlk : BlockId := if half then 183 else 177
  let nextArgs : List Val :=
    if half then
      [.int .w64 e1Base, .int .w64 outBase, .int .w64 outerIdx, .int .w64 zetasPtr,
       .int .w64 polyInPtr, .int .w64 nextOuterIdx]
    else
      [.int .w64 e1Base, .int .w64 outBase, .int .w64 outerIdx, .int .w64 zetasPtr,
       .int .w64 polyInPtr, .int .w64 nextOuterIdx, .int .w64 256#64, .int .w64 (inPtr + 64#64)]
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    out = .jump nextBlk nextArgs [] ∧ SymBufsMatch [sbuf0_2, sbuf1, sbuf2_2] m'
  have hReach : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop
      177
      ([.val (.int .w64 e1Base), .ptr 2 0, .val (.int .w64 outerIdx), .val (.int .w64 zetasPtr),
        .val (.int .w64 polyInPtr), .val (.int .w64 nextOuterIdx),
        .val (.int .w64 (BitVec.ofNat 64 (cbd2HalfOff half))), .ptr 1 0].map (SymVal.eval bases))
      [] [.init (ab 0) .full lowBs, .init inPtr .full bs64, .init outBase .full outBs] arm64BufRawSem := by
    have h177 := step_b177_exact (ab 0) e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx half origChunk outChunk bs64
    refine bufReaches_of_stepBlockBrFast hBases0 hSym hAlloca h177 hMatch0 fun m1 hM1' => ?_
    refine bufReaches_of_stepBlockBrFast hBases0 hSym hAlloca
      (step_b178_exact (ab 0) e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx half origChunk outChunk bs64
        _ _ _ _ _ _ _ _ _ _ _)
      hM1' fun m2 hM2' => ?_
    have hDeint :
        ∀ sIdx : Fin 4,
          simdDeinterleave4_16b sIdx (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
            (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) =
          AsmCore.simdDeinterleaveReg true 0#2 4 sIdx.val (word128OfBytesLE bs64 0) (word128OfBytesLE bs64 16)
            (word128OfBytesLE bs64 32) (word128OfBytesLE bs64 48) :=
      simdDeinterleave4_16b_eq_ld4 bs64
    simp only [hDeint]
    change BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop
      179 ((cbd2E1Args179 e1Base outerIdx zetasPtr polyInPtr nextOuterIdx half lo0 hi0 ah0 lo1 hi1 ah1).map (SymVal.eval bases))
      [] m2 arm64BufRawSem
    have h179 := step_b179_exact (ab 0) e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx half origChunk outChunk bs64 lo0 hi0 ah0 lo1 hi1 ah1
    refine bufReaches_of_stepBlockBrFast hBases0 hSym hAlloca h179 hM2' fun m3 hM3' => ?_
    have hBases2 : ∀ i sb, ([sbuf0_1, sbuf1, sbuf2] : List SymBuf)[i]? = some sb → sb.base = bases i :=
      fun i _ h => match i with | 0 | 1 | 2 => by cases h; rfl | _ + 3 => nomatch h
    have h180 := step_b180_exact (ab 0) e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx half origChunk outChunk bs64 r0 r1
    refine bufReaches_of_stepBlockBrFast hBases2 hSym hAlloca h180 hM3' fun m4 hM4' => ?_
    have hBases3 : ∀ i sb, ([sbuf0_2, sbuf1, sbuf2] : List SymBuf)[i]? = some sb → sb.base = bases i :=
      fun i _ h => match i with | 0 | 1 | 2 => by cases h; rfl | _ + 3 => nomatch h
    have h181 := step_b181_exact (ab 0) e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx half origChunk outChunk bs64 r0 r1
    refine bufReaches_of_stepBlockBrFast hBases3 hSym hAlloca h181 hM4' fun m5 hM5' => ?_
    have hBases4 : ∀ i sb, ([sbuf0_2, sbuf1, sbuf2_1] : List SymBuf)[i]? = some sb → sb.base = bases i :=
      fun i _ h => match i with | 0 | 1 | 2 => by cases h; rfl | _ + 3 => nomatch h
    have h182 := step_b182_exact (ab 0) e1Base outBase polyInPtr inPtr zetasPtr outerIdx nextOuterIdx half origChunk outChunk bs64 r0 r1
    cases hBlk182 : mlkemV5Encaps1_l1.blocks[182]? with
    | none => rw [hBlk182] at h182; exact False.elim h182
    | some blk182 =>
        rw [hBlk182] at h182
        rcases h182 with ⟨hTerm182, senv', hStep182, hCond182, hTArgs, hEArgs⟩
        refine bufReaches_condBr_of_stepMlKemOpsFast hBlk182 hTerm182 hBases4 hSym hAlloca hStep182
          (by rw [hCond182]; rfl) hM5' fun m6 hM6' => ?_
        cases half
        · simp only [Bool.not_false, ↓reduceIte, hTArgs]
          exact BufReaches.done _ _ _ _ ⟨by simp [nextBlk, nextArgs, cbd2NextHalfOff, SymVal.eval, bases, sbufs0, symBases, sbuf1, sbuf2], hM6'⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEArgs]
          exact BufReaches.done _ _ _ _ ⟨by simp [nextBlk, nextArgs, SymVal.eval, bases, sbufs0, symBases, sbuf2], hM6'⟩
  have hReachKept := bufReaches_keptAllocaPlan (sz := 16896) hReach
  have hWp := arm64WpPromotedBlock_of_bufReaches (envCtx := envCtx) (cfg := cfg) (onExit := onExit)
    (post := post) (tailPost := tailPost) (F := F) encaps1V5_keptPlan_valid hReachKept
    (fun nb nvs nrs m' hStop => by
      rcases hStop with ⟨hJ, hM'⟩
      cases hJ
      rcases symBufsMatch_cons_elim hM' with ⟨c0, r1', rfl, hc0, h1'⟩
      rcases symBufsMatch_cons_elim h1' with ⟨c1, r2', rfl, hc1, h2'⟩
      rcases symBufsMatch_cons_elim h2' with ⟨c2, r3', rfl, hc2, h3'⟩
      rw [MlKemV5BufSim.symBufsMatch_nil_elim h3']
      rcases hc0 with ⟨lowBs', rfl, hL0', _, _, _, _, hCh0⟩
      rcases hc1 with ⟨bs64', rfl, _, _, hCb1, _, _, _⟩
      have hBsEq : bs64' = bs64 := hCb1 bs64 rfl
      rcases hc2 with ⟨outBs', rfl, hL2', _, _, hC16_2, _, hCh2⟩
      have hL0Val : lowBs'.length = 0x8b0 := hL0'
      have hL2Val : outBs'.length = 512 := hL2'
      have hTakeLow : lowBs'.take 0x5c0 = lowBs.take 0x5c0 := by
        apply list_eq_of_chunks16 (n := 0x5c) (by simp [hL0Val]) (by simp [hLowLen])
        intro k hk
        have hMiss := lookupNat_cbd2ScrCache2_low r0 r1 k hk
        have h1 := hCh0 (cbd2LowChunk origChunk) k rfl hMiss (by dsimp [sbuf0_2, sbuf0]; omega)
        have h2 : cbd2LowChunk origChunk k = origChunk k := by dsimp [cbd2LowChunk]; rw [ite_eq_right (by omega)]
        rw [h2] at h1
        have hL : ((lowBs'.take 0x5c0).drop (16 * k)).take 16 = (lowBs'.drop (16 * k)).take 16 := by
          rw [List.drop_take, List.take_take]; congr 1; omega
        have hR : ((lowBs.take 0x5c0).drop (16 * k)).take 16 = (lowBs.drop (16 * k)).take 16 := by
          rw [List.drop_take, List.take_take]; congr 1; omega
        rw [hL, hR, h1, ← slice16_word128 (by omega)]
      have hCst' : (lowBs'.drop 0x750).take 352 = cbd2CstBytes := by
        apply list_eq_of_chunks16 (n := 22) (by simp [hL0Val]) (by simp [cbd2CstBytes_length])
        intro k hk
        have hMiss := lookupNat_cbd2ScrCache2_cst r0 r1 (0x75 + k) (by omega)
        have h1 := hCh0 (cbd2LowChunk origChunk) (0x75 + k) rfl hMiss (by dsimp [sbuf0_2, sbuf0]; omega)
        have h2 : cbd2LowChunk origChunk (0x75 + k) = cbd2CstVecDec k := by
          dsimp [cbd2LowChunk]; rw [ite_eq_left (by omega)]; congr 1; omega
        rw [h2] at h1
        have hL : (((lowBs'.drop 0x750).take 352).drop (16 * k)).take 16 = (lowBs'.drop (16 * (0x75 + k))).take 16 := by
          rw [List.drop_take, List.take_take, List.drop_drop]
          have ha : 0x750 + 16 * k = 16 * (0x75 + k) := by omega
          have hb : min 16 (352 - 16 * k) = 16 := by omega
          rw [ha, hb]
        rw [hL, h1, cbd2CstBytes_chunk16 hk]
      have hOutM : ∀ m : Fin 16, (outBs'.drop (cbd2HalfOff half + 16 * m.val)).take 16 =
          leBytes128 (hwCbd2OutVec bs64 m) := by
        intro m
        have hLk := lookupNat_cbd2OutCacheFull half lo0 hi0 ah0 lo1 hi1 ah1 m
        have hEq := (hC16_2 _ _ hLk).2.2
        rw [encodeLE_w128_eq] at hEq
        dsimp only [hwCbd2OutVec]
        exact hEq
      have hKeep0 : half = true → outBs'.take 256 = outBs.take 256 := by
        intro hT; subst hT
        apply list_eq_of_chunks16 (n := 16) (by simp [hL2Val]) (by simp [hOutLen])
        intro k hk
        have hMiss := lookupNat_cbd2OutCacheFull_other r0 r1 k hk
        have h1 := hCh2 outChunk k rfl hMiss (by dsimp [sbuf2_2, sbuf2]; omega)
        have hL : ((outBs'.take 256).drop (16 * k)).take 16 = (outBs'.drop (16 * k)).take 16 := by
          rw [List.drop_take, List.take_take]; congr 1; omega
        have hR : ((outBs.take 256).drop (16 * k)).take 16 = (outBs.drop (16 * k)).take 16 := by
          rw [List.drop_take, List.take_take]; congr 1; omega
        rw [hL, hR, h1, ← slice16_word128 (by omega)]
      have hC := hCont lowBs' outBs' hL0Val hL2Val hTakeLow hCst' hOutM hKeep0
      rw [hBsEq]
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
      refine AtomSep.Entails.trans (by sep_perm) ?_
      cases half <;>
        simpa only [nextBlk, nextArgs, sbuf0_2, sbuf0, sbuf1, sbuf2_2, sbuf2, ↓reduceIte, Bool.false_eq_true] using hC)
    (fun _ _ _ hStop => nomatch hStop.1)
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, SymVal.eval, bases, sbufs0, symBases, sbuf0, sbuf1, sbuf2,
    List.map, List.getElem?_cons_zero, List.getElem?_cons_succ] at hWp
  exact AtomSep.Entails.trans (by sep_perm) hWp

private theorem lookupNat_map_mem {xs : List Nat} {g : Nat → Nat} {f : Nat → BitVec 128} {x : Nat}
    (hInj : ∀ a ∈ xs, ∀ b ∈ xs, g a = g b → a = b) (hx : x ∈ xs) :
    lookupNat (xs.map fun k => (g k, f k)) (g x) = some (f x) := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.map_cons, lookupNat]
      by_cases hEq : Nat.beq (g a) (g x) = true
      · have hga : g a = g x := Nat.eq_of_beq_eq_true hEq
        have hax : a = x := hInj a (List.mem_cons_self ..) x hx hga
        subst hax; simp
      · simp only [Bool.not_eq_true] at hEq
        rw [hEq]
        have hne : x ≠ a := fun h => by subst h; simp at hEq
        have hx' : x ∈ rest := (List.mem_cons.mp hx).resolve_left hne
        exact ih (fun u hu v hv => hInj u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv)) hx'

private theorem lookupNat_map_not_mem {xs : List Nat} {g : Nat → Nat} {f : Nat → BitVec 128} {off : Nat}
    (hNe : ∀ a ∈ xs, g a ≠ off) :
    lookupNat (xs.map fun k => (g k, f k)) off = none := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
      simp only [List.map_cons, lookupNat]
      have hne : Nat.beq (g a) off = false := beq_false_of_ne (hNe a (List.mem_cons_self ..))
      rw [hne]
      exact ih (fun u hu => hNe u (List.mem_cons_of_mem _ hu))

private theorem vecs128BytesFrom_chunk16 (vecs : Fin 32 → BitVec 128) :
    ∀ (k n j : Nat), j < n →
      ((vecs128BytesFrom vecs k n).drop (16 * j)).take 16 =
        leBytes128 (vecs ⟨(k + j) % 32, Nat.mod_lt _ (by decide)⟩)
  | _, 0, _, hj => absurd hj (by omega)
  | k, _ + 1, 0, _ => by
      have hLen : (leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩)).length = 16 := by
        simp [leBytes128, AsmCore.leBytes128]
      simp only [Nat.mul_zero, Nat.add_zero, List.drop_zero, vecs128BytesFrom]
      rw [List.take_append_of_le_length (by omega), ← hLen, List.take_length]
  | k, n + 1, j + 1, hj => by
      have hLen : (leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩)).length = 16 := by
        simp [leBytes128, AsmCore.leBytes128]
      have hDrop : ((leBytes128 (vecs ⟨k % 32, Nat.mod_lt _ (by decide)⟩) ++
          vecs128BytesFrom vecs (k + 1) n).drop (16 * (j + 1))) =
          (vecs128BytesFrom vecs (k + 1) n).drop (16 * j) := by
        rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hLen]; omega), List.nil_append, hLen,
          show 16 * (j + 1) - 16 = 16 * j by omega]
      simp only [vecs128BytesFrom, hDrop]
      have hih := vecs128BytesFrom_chunk16 vecs (k + 1) n j (by omega)
      have hIdx : k + 1 + j = k + (j + 1) := by omega
      simpa only [hIdx] using hih

private theorem cbd2_two_halves_eq_poly16VecBytes {outBs prf : List (BitVec 8)}
    (hOutLen : outBs.length = 512)
    (h0 : ∀ m : Fin 16, (outBs.drop (16 * m.val)).take 16 = leBytes128 (hwCbd2OutVec (prf.take 64) m))
    (h1 : ∀ m : Fin 16, (outBs.drop (256 + 16 * m.val)).take 16 = leBytes128 (hwCbd2OutVec (prf.drop 64) m)) :
    outBs = poly16VecBytes (neonCbd2Poly16 prf) := by
  apply list_eq_of_chunks16 (n := 32) hOutLen (by simp [poly16VecBytes_length])
  intro k hk
  have hR := vecs128BytesFrom_chunk16 (PolyVec128 (neonCbd2Poly16 prf)) 0 32 k hk
  simp only [Nat.zero_add, Nat.mod_eq_of_lt hk] at hR
  change (outBs.drop (16 * k)).take 16 = ((vecs128BytesFrom (PolyVec128 (neonCbd2Poly16 prf)) 0 32).drop (16 * k)).take 16
  rw [hR, ← hwCbd2Full_eq_polyVec128 prf ⟨k, hk⟩]
  by_cases h16 : k < 16
  · simp only [h16, ↓reduceDIte]; exact h0 ⟨k, h16⟩
  · simp only [h16, ↓reduceDIte]
    have hEq : 16 * k = 256 + 16 * (k - 16) := by omega
    rw [hEq]; exact h1 ⟨k - 16, by omega⟩

/-- One half-iteration (`b186..b191`) of the `e2` CBD2 inner loop in `arm64WpPromotedBlock`. -/
private theorem phase4_cbd2_e2_half_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {outBase inPtr zetasPtr : BitVec 64}
    {lowBs bs64 outBs : List (BitVec 8)} (half : Bool)
    (hLowLen : lowBs.length = 0x8b0)
    (hCst : (lowBs.drop 0x750).take 352 = cbd2CstBytes)
    (hBs64Len : bs64.length = 64)
    (hOutLen : outBs.length = 512)
    (hCont : ∀ lowBs' outBs' : List (BitVec 8),
      lowBs'.length = 0x8b0 →
      outBs'.length = 512 →
      lowBs'.take 0x5c0 = lowBs.take 0x5c0 →
      (lowBs'.drop 0x750).take 352 = cbd2CstBytes →
      (∀ m : Fin 16, (outBs'.drop (cbd2HalfOff half + 16 * m.val)).take 16 =
        leBytes128 (hwCbd2OutVec bs64 m)) →
      (half = true → outBs'.take 256 = outBs.take 256) →
      (ptsTo (ab 0) .full lowBs' ∗ ptsTo inPtr .full bs64 ∗ ptsTo outBase .full outBs' ∗ F) ⊢
        if half then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
            post tailPost 192 [.int .w64 zetasPtr] []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
            post tailPost 186
            [.int .w64 outBase, .int .w64 256#64, .int .w64 zetasPtr, .int .w64 (inPtr + 64#64)] []) :
    (ptsTo (ab 0) .full lowBs ∗ ptsTo inPtr .full bs64 ∗ ptsTo outBase .full outBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 186
        [.int .w64 outBase, .int .w64 (BitVec.ofNat 64 (cbd2HalfOff half)),
         .int .w64 zetasPtr, .int .w64 inPtr] [] := by
  let origChunk : Nat → BitVec 128 := fun k => word128OfBytesLE lowBs (16 * k)
  let inChunk : Nat → BitVec 128 := fun k => word128OfBytesLE bs64 (16 * k)
  let outChunk : Nat → BitVec 128 := fun k => word128OfBytesLE outBs (16 * k)
  let sbuf0 : SymBuf := { base := ab 0, len := 0x8b0, chunk16 := some (cbd2LowChunk origChunk) }
  let sbuf1 : SymBuf := { base := inPtr, len := 64, dq := .full, constBytes := some bs64, chunk16 := some inChunk }
  let sbuf2 : SymBuf := { base := outBase, len := 512, dq := .full, chunk16 := some outChunk }
  let sbufs0 := [sbuf0, sbuf1, sbuf2]
  let bases := symBases sbufs0
  have hBases0 : ∀ i sb, sbufs0[i]? = some sb → sb.base = bases i := symBases_agree sbufs0
  have hSym : ∀ s sv, cbd2SymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  have hAlloca : ∀ slot sv, cbd2AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; simp only [cbd2AllocaMap] at h; split at h
    · rename_i hs; cases h; have : slot = 0 := beq_iff_eq.mp hs; subst this; rfl
    · cases h
  have hM0 : sbuf0.Matches (.init (ab 0) .full lowBs) := cbd2LowChunk_matches hLowLen hCst
  have hM1 : sbuf1.Matches (.init inPtr .full bs64) := by
    simpa [sbuf1, hBs64Len] using SymBuf.Matches.init_chunk16 (base := inPtr) (dq := .full) (bs := bs64)
      (f := inChunk) (by omega) (fun k hk => slice16_word128 hk)
  have hM2 : sbuf2.Matches (.init outBase .full outBs) :=
    symBuf_init_chunk16_noConst hOutLen (by omega) (fun k hk => slice16_word128 hk)
  have hMatch0 : SymBufsMatch sbufs0 [.init (ab 0) .full lowBs, .init inPtr .full bs64, .init outBase .full outBs] :=
    symBufsMatch_cons hM0 (symBufsMatch_cons hM1 (symBufsMatch_cons hM2 symBufsMatch_nil))
  let pA := hwCbd2PartA bs64
  let lo0 := pA.1; let hi0 := pA.2.1; let ah0 := pA.2.2.1
  let lo1 := pA.2.2.2.1; let hi1 := pA.2.2.2.2.1; let ah1 := pA.2.2.2.2.2
  let r0 := hwCbd2Row lo0 hi0 ah0
  let r1 := hwCbd2Row lo1 hi1 ah1
  let sbuf0_1 := { sbuf0 with cache16 := cbd2ScrCache1 r0 }
  let sbuf0_2 := { sbuf0 with cache16 := cbd2ScrCache2 r0 r1 }
  let sbuf2_1 := { sbuf2 with cache16 := cbd2OutCacheHi half r1 }
  let sbuf2_2 := { sbuf2 with cache16 := cbd2OutCacheFull half r0 r1 }
  let nextBlk : BlockId := if half then 192 else 186
  let nextArgs : List Val :=
    if half then [.int .w64 zetasPtr]
    else [.int .w64 outBase, .int .w64 256#64, .int .w64 zetasPtr, .int .w64 (inPtr + 64#64)]
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    out = .jump nextBlk nextArgs [] ∧ SymBufsMatch [sbuf0_2, sbuf1, sbuf2_2] m'
  have hReach : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop
      186 ([.ptr 2 0, .val (.int .w64 (BitVec.ofNat 64 (cbd2HalfOff half))),
            .val (.int .w64 zetasPtr), .ptr 1 0].map (SymVal.eval bases))
      [] [.init (ab 0) .full lowBs, .init inPtr .full bs64, .init outBase .full outBs] arm64BufRawSem := by
    have h186 := step_b186_exact (ab 0) outBase inPtr zetasPtr half origChunk outChunk bs64
    refine bufReaches_of_stepBlockBrFast hBases0 hSym hAlloca h186 hMatch0 fun m1 hM1' => ?_
    refine bufReaches_of_stepBlockBrFast hBases0 hSym hAlloca
      (step_b187_exact (ab 0) outBase inPtr zetasPtr half origChunk outChunk bs64 _ _ _ _ _ _ _ _ _ _ _)
      hM1' fun m2 hM2' => ?_
    have hDeint := simdDeinterleave4_16b_eq_ld4 bs64
    simp only [hDeint]
    change BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop
      188 ((cbd2E2Args188 zetasPtr half lo0 hi0 ah0 lo1 hi1 ah1).map (SymVal.eval bases)) [] m2 arm64BufRawSem
    have h188 := step_b188_exact (ab 0) outBase inPtr zetasPtr half origChunk outChunk bs64 lo0 hi0 ah0 lo1 hi1 ah1
    refine bufReaches_of_stepBlockBrFast hBases0 hSym hAlloca h188 hM2' fun m3 hM3' => ?_
    have hBases2 : ∀ i sb, ([sbuf0_1, sbuf1, sbuf2] : List SymBuf)[i]? = some sb → sb.base = bases i :=
      fun i _ h => match i with | 0 | 1 | 2 => by cases h; rfl | _ + 3 => nomatch h
    have h189 := step_b189_exact (ab 0) outBase inPtr zetasPtr half origChunk outChunk bs64 r0 r1
    refine bufReaches_of_stepBlockBrFast hBases2 hSym hAlloca h189 hM3' fun m4 hM4' => ?_
    have hBases3 : ∀ i sb, ([sbuf0_2, sbuf1, sbuf2] : List SymBuf)[i]? = some sb → sb.base = bases i :=
      fun i _ h => match i with | 0 | 1 | 2 => by cases h; rfl | _ + 3 => nomatch h
    have h190 := step_b190_exact (ab 0) outBase inPtr zetasPtr half origChunk outChunk bs64 r0 r1
    refine bufReaches_of_stepBlockBrFast hBases3 hSym hAlloca h190 hM4' fun m5 hM5' => ?_
    have hBases4 : ∀ i sb, ([sbuf0_2, sbuf1, sbuf2_1] : List SymBuf)[i]? = some sb → sb.base = bases i :=
      fun i _ h => match i with | 0 | 1 | 2 => by cases h; rfl | _ + 3 => nomatch h
    have h191 := step_b191_exact (ab 0) outBase inPtr zetasPtr half origChunk outChunk bs64 r0 r1
    cases hBlk191 : mlkemV5Encaps1_l1.blocks[191]? with
    | none => rw [hBlk191] at h191; exact False.elim h191
    | some blk191 =>
        rw [hBlk191] at h191
        rcases h191 with ⟨hTerm191, senv', hStep191, hCond191, hTArgs, hEArgs⟩
        refine bufReaches_condBr_of_stepMlKemOpsFast hBlk191 hTerm191 hBases4 hSym hAlloca hStep191
          (by rw [hCond191]; rfl) hM5' fun m6 hM6' => ?_
        cases half
        · simp only [Bool.not_false, ↓reduceIte, hTArgs]
          exact BufReaches.done _ _ _ _ ⟨by simp [nextBlk, nextArgs, cbd2NextHalfOff, SymVal.eval, bases, sbufs0, symBases, sbuf1, sbuf2], hM6'⟩
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEArgs]
          exact BufReaches.done _ _ _ _ ⟨by simp [nextBlk, nextArgs, SymVal.eval, bases, sbufs0], hM6'⟩
  have hReachKept := bufReaches_keptAllocaPlan (sz := 16896) hReach
  have hWp := arm64WpPromotedBlock_of_bufReaches (envCtx := envCtx) (cfg := cfg) (onExit := onExit)
    (post := post) (tailPost := tailPost) (F := F) encaps1V5_keptPlan_valid hReachKept
    (fun nb nvs nrs m' hStop => by
      rcases hStop with ⟨hJ, hM'⟩; cases hJ
      rcases symBufsMatch_cons_elim hM' with ⟨c0, r1', rfl, hc0, h1'⟩
      rcases symBufsMatch_cons_elim h1' with ⟨c1, r2', rfl, hc1, h2'⟩
      rcases symBufsMatch_cons_elim h2' with ⟨c2, r3', rfl, hc2, h3'⟩
      rw [MlKemV5BufSim.symBufsMatch_nil_elim h3']
      rcases hc0 with ⟨lowBs', rfl, hL0', _, _, _, _, hCh0⟩
      rcases hc1 with ⟨bs64', rfl, _, _, hCb1, _, _, _⟩
      have hBsEq : bs64' = bs64 := hCb1 bs64 rfl
      rcases hc2 with ⟨outBs', rfl, hL2', _, _, hC16_2, _, hCh2⟩
      have hL0Val : lowBs'.length = 0x8b0 := hL0'
      have hL2Val : outBs'.length = 512 := hL2'
      have hTakeLow : lowBs'.take 0x5c0 = lowBs.take 0x5c0 := by
        apply list_eq_of_chunks16 (n := 0x5c) (by simp [hL0Val]) (by simp [hLowLen])
        intro k hk
        have h1 := hCh0 (cbd2LowChunk origChunk) k rfl (lookupNat_cbd2ScrCache2_low r0 r1 k hk) (by dsimp [sbuf0_2, sbuf0]; omega)
        have h2 : cbd2LowChunk origChunk k = origChunk k := by dsimp [cbd2LowChunk]; rw [ite_eq_right (by omega)]
        rw [h2] at h1
        have hL : ((lowBs'.take 0x5c0).drop (16 * k)).take 16 = (lowBs'.drop (16 * k)).take 16 := by rw [List.drop_take, List.take_take]; congr 1; omega
        have hR : ((lowBs.take 0x5c0).drop (16 * k)).take 16 = (lowBs.drop (16 * k)).take 16 := by rw [List.drop_take, List.take_take]; congr 1; omega
        rw [hL, hR, h1, ← slice16_word128 (by omega)]
      have hCst' : (lowBs'.drop 0x750).take 352 = cbd2CstBytes := by
        apply list_eq_of_chunks16 (n := 22) (by simp [hL0Val]) (by simp [cbd2CstBytes_length])
        intro k hk
        have h1 := hCh0 (cbd2LowChunk origChunk) (0x75 + k) rfl (lookupNat_cbd2ScrCache2_cst r0 r1 (0x75 + k) (by omega)) (by dsimp [sbuf0_2, sbuf0]; omega)
        have h2 : cbd2LowChunk origChunk (0x75 + k) = cbd2CstVecDec k := by dsimp [cbd2LowChunk]; rw [ite_eq_left (by omega)]; congr 1; omega
        rw [h2] at h1
        have hL : (((lowBs'.drop 0x750).take 352).drop (16 * k)).take 16 = (lowBs'.drop (16 * (0x75 + k))).take 16 := by
          rw [List.drop_take, List.take_take, List.drop_drop]
          have ha : 0x750 + 16 * k = 16 * (0x75 + k) := by omega
          have hb : min 16 (352 - 16 * k) = 16 := by omega
          rw [ha, hb]
        rw [hL, h1, cbd2CstBytes_chunk16 hk]
      have hOutM : ∀ m : Fin 16, (outBs'.drop (cbd2HalfOff half + 16 * m.val)).take 16 = leBytes128 (hwCbd2OutVec bs64 m) := by
        intro m; have hEq := (hC16_2 _ _ (lookupNat_cbd2OutCacheFull half lo0 hi0 ah0 lo1 hi1 ah1 m)).2.2
        rw [encodeLE_w128_eq] at hEq; exact hEq
      have hKeep0 : half = true → outBs'.take 256 = outBs.take 256 := by
        intro hT; subst hT
        apply list_eq_of_chunks16 (n := 16) (by simp [hL2Val]) (by simp [hOutLen])
        intro k hk
        have h1 := hCh2 outChunk k rfl (lookupNat_cbd2OutCacheFull_other r0 r1 k hk) (by dsimp [sbuf2_2, sbuf2]; omega)
        have hL : ((outBs'.take 256).drop (16 * k)).take 16 = (outBs'.drop (16 * k)).take 16 := by rw [List.drop_take, List.take_take]; congr 1; omega
        have hR : ((outBs.take 256).drop (16 * k)).take 16 = (outBs.drop (16 * k)).take 16 := by rw [List.drop_take, List.take_take]; congr 1; omega
        rw [hL, hR, h1, ← slice16_word128 (by omega)]
      have hC := hCont lowBs' outBs' hL0Val hL2Val hTakeLow hCst' hOutM hKeep0
      rw [hBsEq]
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil]
      refine AtomSep.Entails.trans (by sep_perm) ?_
      cases half <;>
        simpa only [nextBlk, nextArgs, sbuf0_2, sbuf0, sbuf1, sbuf2_2, sbuf2, ↓reduceIte, Bool.false_eq_true] using hC)
    (fun _ _ _ hStop => nomatch hStop.1)
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, SymVal.eval, bases, sbufs0, symBases, sbuf0, sbuf1, sbuf2,
    List.map, List.getElem?_cons_zero, List.getElem?_cons_succ] at hWp
  exact AtomSep.Entails.trans (by sep_perm) hWp

/-- Full `e2` CBD2 loop (`b186..b191` × 2 → `b192`). -/
private theorem phase4_e2_cbd2_loop_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {outBase inPtr zetasPtr : BitVec 64}
    {lowBs prf6 outBs : List (BitVec 8)}
    (hLowLen : lowBs.length = 0x8b0)
    (hCst : (lowBs.drop 0x750).take 352 = cbd2CstBytes)
    (hPrfLen : prf6.length = 128)
    (hOutLen : outBs.length = 512)
    (hCont : ∀ lowBs' : List (BitVec 8),
      lowBs'.length = 0x8b0 →
      lowBs'.take 0x5c0 = lowBs.take 0x5c0 →
      (lowBs'.drop 0x750).take 352 = cbd2CstBytes →
      (ptsTo (ab 0) .full lowBs' ∗ ptsTo inPtr .full prf6 ∗
       ptsTo outBase .full (poly16VecBytes (neonCbd2Poly16 prf6)) ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 192 [.int .w64 zetasPtr] []) :
    (ptsTo (ab 0) .full lowBs ∗ ptsTo inPtr .full prf6 ∗ ptsTo outBase .full outBs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 186 [.int .w64 outBase, .int .w64 0#64, .int .w64 zetasPtr, .int .w64 inPtr] [] := by
  have hSplit := ptsTo_split_at inPtr (bs := prf6) 64 (by omega) (by omega)
  rw [hSplit]
  refine AtomSep.Entails.trans (by sep_perm)
    (phase4_cbd2_e2_half_ok (bs64 := prf6.take 64) (F := ptsTo (inPtr + 64#64) .full (prf6.drop 64) ∗ F) false
      hLowLen hCst (by rw [List.length_take, hPrfLen]; decide) hOutLen fun low1 out1 hL1 hO1 hT1 hC1 hM0 _ => ?_)
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine AtomSep.Entails.trans (by sep_perm)
    (phase4_cbd2_e2_half_ok (bs64 := prf6.drop 64) (F := ptsTo inPtr .full (prf6.take 64) ∗ F) true
      hL1 hC1 (by simp [hPrfLen]) hO1 fun low2 out2 hL2 hO2 hT2 hC2 hM1 hKeep => ?_)
  simp only [↓reduceIte]
  have hM0' : ∀ m : Fin 16, (out2.drop (16 * m.val)).take 16 = leBytes128 (hwCbd2OutVec (prf6.take 64) m) := by
    intro m
    have hEq : (out2.drop (16 * m.val)).take 16 = ((out2.take 256).drop (16 * m.val)).take 16 := by
      rw [List.drop_take, List.take_take]; congr 1; omega
    have hEq1 : (out1.drop (16 * m.val)).take 16 = ((out1.take 256).drop (16 * m.val)).take 16 := by
      rw [List.drop_take, List.take_take]; congr 1; omega
    rw [hEq, hKeep rfl, ← hEq1]
    simpa [cbd2HalfOff] using hM0 m
  have hOutEq : out2 = poly16VecBytes (neonCbd2Poly16 prf6) :=
    cbd2_two_halves_eq_poly16VecBytes hO2 hM0' (by simpa [cbd2HalfOff] using hM1)
  rw [hOutEq]
  exact AtomSep.Entails.trans (by rw [hSplit]; sep_perm) (hCont low2 hL2 (hT2.trans hT1) hC2)

/-- One outer iteration (`b176..b183`) of the `e1` 3-polynomial CBD2 loop. -/
private theorem phase4_e1_poly_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {zetasPtr : BitVec 64} (i : Fin 3)
    {lowFull e1Bs : List (BitVec 8)}
    (hLowLen : lowFull.length = 0x12d0)
    (hCst : (lowFull.drop 0x750).take 352 = cbd2CstBytes)
    (hE1Len : e1Bs.length = 1536)
    (hCont : ∀ lowFull' e1Bs' : List (BitVec 8),
      lowFull'.length = 0x12d0 →
      e1Bs'.length = 1536 →
      lowFull'.take 0x5c0 = lowFull.take 0x5c0 →
      (lowFull'.drop 0x750).take 352 = cbd2CstBytes →
      (lowFull'.drop 0x8b0).take 0x820 = (lowFull.drop 0x8b0).take 0x820 →
      (e1Bs'.drop (512 * i.val)).take 512 =
        poly16VecBytes (neonCbd2Poly16 ((lowFull.drop (0x8b0 + 128 * i.val)).take 128)) →
      (∀ j : Fin 3, j ≠ i → (e1Bs'.drop (512 * j.val)).take 512 = (e1Bs.drop (512 * j.val)).take 512) →
      (ptsTo (ab 0) .full lowFull' ∗ ptsTo (ab 0 + 0x36c0#64) .full e1Bs' ∗ F) ⊢
        if i.val + 1 ≠ 3 then
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
            post tailPost 176
            [.int .w64 (ab 0 + 0x36c0#64), .int .w64 (ab 0 + 0x10d0#64),
             .int .w64 (BitVec.ofNat 64 (i.val + 1)), .int .w64 zetasPtr,
             .int .w64 (ab 0 + BitVec.ofNat 64 (0x8b0 + 128 * i.val) + 128#64)] []
        else
          arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
            post tailPost 184 [.int .w64 zetasPtr] []) :
    (ptsTo (ab 0) .full lowFull ∗ ptsTo (ab 0 + 0x36c0#64) .full e1Bs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 176
        [.int .w64 (ab 0 + 0x36c0#64), .int .w64 (ab 0 + 0x10d0#64),
         .int .w64 (BitVec.ofNat 64 i.val), .int .w64 zetasPtr,
         .int .w64 (ab 0 + BitVec.ofNat 64 (0x8b0 + 128 * i.val))] [] := by
  let polyInPtr : BitVec 64 := ab 0 + BitVec.ofNat 64 (0x8b0 + 128 * i.val)
  let e1Base : BitVec 64 := ab 0 + 0x36c0#64
  let outBase : BitVec 64 := ab 0 + 0x10d0#64
  let lowChunk : Nat → BitVec 128 := fun k => word128OfBytesLE lowFull (16 * k)
  let sbuf0 : SymBuf := { base := ab 0, len := 0x12d0, chunk16 := some lowChunk }
  let sbuf0' := { sbuf0 with cache16 := (List.range 32).map fun k => (0x10d0 + 16 * k, 0#128) }
  let bases := symBases [sbuf0]
  have hBases0 : ∀ idx sb, ([sbuf0] : List SymBuf)[idx]? = some sb → sb.base = bases idx :=
    symBases_agree [sbuf0]
  have hSym : ∀ s sv, cbd2SymMap s = some sv → sv.eval bases = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
  have hAlloca : ∀ slot sv, cbd2AllocaMap slot = some sv → sv.eval bases = .int .w64 (ab slot) := by
    intro slot sv h; simp only [cbd2AllocaMap] at h; split at h
    · rename_i hs; cases h; have : slot = 0 := beq_iff_eq.mp hs; subst this; rfl
    · cases h
  have hM0 : sbuf0.Matches (.init (ab 0) .full lowFull) :=
    symBuf_init_chunk16_noConst hLowLen (by omega) (fun k hk => slice16_word128 hk)
  let args177 : List Val :=
    [.int .w64 e1Base, .int .w64 outBase, .int .w64 (BitVec.ofNat 64 i.val), .int .w64 zetasPtr,
     .int .w64 polyInPtr, .int .w64 (BitVec.ofNat 64 (i.val + 1)), .int .w64 0#64, .int .w64 polyInPtr]
  let Stop176 : StepOutcome → BufMem → Prop := fun out m' =>
    out = .jump 177 args177 [] ∧ SymBufsMatch [sbuf0'] m'
  have hReach176 : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop176
      176 ([.val (.int .w64 e1Base), .ptr 0 0x10d0, .val (.int .w64 (BitVec.ofNat 64 i.val)),
            .val (.int .w64 zetasPtr), .val (.int .w64 polyInPtr)].map (SymVal.eval bases))
      [] [.init (ab 0) .full lowFull] arm64BufRawSem := by
    refine bufReaches_of_stepBlockBrFast hBases0 hSym hAlloca
      (step_b176_exact (ab 0) e1Base polyInPtr zetasPtr i lowChunk)
      (symBufsMatch_cons hM0 symBufsMatch_nil) fun m1 hM1' => ?_
    exact BufReaches.done _ _ _ _ ⟨by
      simp [args177, outBase, e1Base, SymVal.eval, bases, symBases, sbuf0, BitVec.zero_or], hM1'⟩
  have hWp176 := arm64WpPromotedBlock_of_bufReaches (envCtx := envCtx) (cfg := cfg) (onExit := onExit)
    (post := post) (tailPost := tailPost) (F := ptsTo e1Base .full e1Bs ∗ F) encaps1V5_keptPlan_valid
    (bufReaches_keptAllocaPlan (sz := 16896) hReach176)
    (fun nb nvs nrs m' hStop => by
      rcases hStop with ⟨hJ, hM'⟩; cases hJ
      rcases symBufsMatch_cons_elim hM' with ⟨c0, r1', rfl, hc0, h1'⟩
      rw [MlKemV5BufSim.symBufsMatch_nil_elim h1']
      rcases hc0 with ⟨low1, rfl, hL1', _, _, _, _, hCh1⟩
      have hL1Val : low1.length = 0x12d0 := hL1'
      have hKeepPre : low1.take 0x10d0 = lowFull.take 0x10d0 := by
        apply list_eq_of_chunks16 (n := 269) (by simp [hL1Val]) (by simp [hLowLen])
        intro k hk
        have hMiss : lookupNat sbuf0'.cache16 (16 * k) = none :=
          lookupNat_map_not_mem (fun a _ => by omega)
        have h1 := hCh1 lowChunk k rfl hMiss (by dsimp [sbuf0', sbuf0]; omega)
        have hL : ((low1.take 0x10d0).drop (16 * k)).take 16 = (low1.drop (16 * k)).take 16 := by
          rw [List.drop_take, List.take_take]; congr 1; omega
        have hR : ((lowFull.take 0x10d0).drop (16 * k)).take 16 = (lowFull.drop (16 * k)).take 16 := by
          rw [List.drop_take, List.take_take]; congr 1; omega
        rw [hL, hR, h1, ← slice16_word128 (by omega)]
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, sbuf0', sbuf0]
      -- Split low1 into lowBs (0..0x8b0), midAll (0x8b0..0x10d0), outBs (0x10d0..0x12d0)
      let lowBs1 := low1.take 0x8b0
      let midAll := (low1.take 0x10d0).drop 0x8b0
      let outBs1 := low1.drop 0x10d0
      have hLowBs1Eq : lowBs1 = lowFull.take 0x8b0 := by
        have h1 : low1.take 0x8b0 = (low1.take 0x10d0).take 0x8b0 := by rw [List.take_take]; congr 1
        have h2 : lowFull.take 0x8b0 = (lowFull.take 0x10d0).take 0x8b0 := by rw [List.take_take]; congr 1
        rw [show lowBs1 = low1.take 0x8b0 from rfl, h1, hKeepPre, ← h2]
      have hMidAllEq : midAll = (lowFull.drop 0x8b0).take 0x820 := by
        dsimp only [midAll]; rw [hKeepPre, List.drop_take]
      have hMidLen : midAll.length = 0x820 := by rw [hMidAllEq]; simp [hLowLen]
      -- Isolate prf_i (128 B at offset 128 * i.val inside midAll)
      let prePrf := midAll.take (128 * i.val)
      let prfTail := midAll.drop (128 * i.val)
      let prfI := prfTail.take 128
      let postPrf := prfTail.drop 128
      have hPrfIEq : prfI = (lowFull.drop (0x8b0 + 128 * i.val)).take 128 := by
        dsimp only [prfI, prfTail]; rw [hMidAllEq, List.drop_take, List.drop_drop, List.take_take]
        have hm : min 128 (0x820 - 128 * i.val) = 128 := by omega
        rw [hm]
      have hPrfILen : prfI.length = 128 := by rw [hPrfIEq]; simp [hLowLen]; omega
      have hSplit1 : ptsTo (ab 0) .full low1 =
          (ptsTo (ab 0) .full (low1.take 0x10d0) ∗ ptsTo outBase .full outBs1) := by
        simpa [outBase, outBs1] using ptsTo_split_at (ab 0) (bs := low1) 0x10d0 (by omega) (by omega)
      have hSplit2 : ptsTo (ab 0) .full (low1.take 0x10d0) =
          (ptsTo (ab 0) .full lowBs1 ∗ ptsTo (ab 0 + 0x8b0#64) .full midAll) := by
        have h := ptsTo_split_at (ab 0) (bs := low1.take 0x10d0) 0x8b0 (by simp [hL1Val]) (by simp [hL1Val])
        have ht : (low1.take 0x10d0).take 0x8b0 = lowBs1 := by rw [List.take_take]; rfl
        simpa [ht, midAll] using h
      have hSplit3 : ptsTo (ab 0 + 0x8b0#64) .full midAll =
          (ptsTo (ab 0 + 0x8b0#64) .full prePrf ∗ (ptsTo polyInPtr .full prfI ∗
           ptsTo (polyInPtr + 128#64) .full postPrf)) := by
        have ha := ptsTo_split_at (ab 0 + 0x8b0#64) (bs := midAll) (128 * i.val) (by omega) (by omega)
        have hb := ptsTo_split_at polyInPtr (bs := prfTail) 128 (by simp [prfTail, hMidLen]; omega) (by simp [prfTail, hMidLen]; omega)
        have hAddr : ab 0 + 0x8b0#64 + BitVec.ofNat 64 (128 * i.val) = polyInPtr := by
          dsimp only [polyInPtr]; rw [BitVec.add_assoc]; congr 1
          rw [← BitVec.ofNat_add]
        rw [ha, hAddr, hb]
      have hSplit4 : ptsTo polyInPtr .full prfI =
          (ptsTo polyInPtr .full (prfI.take 64) ∗ ptsTo (polyInPtr + 64#64) .full (prfI.drop 64)) :=
        ptsTo_split_at polyInPtr (bs := prfI) 64 (by omega) (by omega)
      have hCst1 : (lowBs1.drop 0x750).take 352 = cbd2CstBytes := by
        rw [hLowBs1Eq, List.drop_take, List.take_take]
        have hm : min 352 (0x8b0 - 0x750) = 352 := by omega
        rw [hm]; exact hCst
      have hLowBs1Len : lowBs1.length = 0x8b0 := by simp [lowBs1, hL1Val]
      have hOutBs1Len : outBs1.length = 512 := by simp [outBs1, hL1Val]
      rw [hSplit1, hSplit2, hSplit3, hSplit4]
      dsimp only [args177]
      refine AtomSep.Entails.trans (by sep_perm)
        (phase4_cbd2_e1_half_ok (bs64 := prfI.take 64)
          (F := ptsTo (polyInPtr + 64#64) .full (prfI.drop 64) ∗
                ptsTo (ab 0 + 0x8b0#64) .full prePrf ∗ ptsTo (polyInPtr + 128#64) .full postPrf ∗
                ptsTo e1Base .full e1Bs ∗ F) false
          hLowBs1Len hCst1 (by rw [List.length_take, hPrfILen]; decide) hOutBs1Len fun lowBs2 outBs2 hL2 hO2 hT2 hC2 hM0 _ => ?_)
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine AtomSep.Entails.trans (by sep_perm)
        (phase4_cbd2_e1_half_ok (bs64 := prfI.drop 64)
          (F := ptsTo polyInPtr .full (prfI.take 64) ∗
                ptsTo (ab 0 + 0x8b0#64) .full prePrf ∗ ptsTo (polyInPtr + 128#64) .full postPrf ∗
                ptsTo e1Base .full e1Bs ∗ F) true
          hL2 hC2 (by simp [hPrfILen]) hO2 fun lowBs3 outBs3 hL3 hO3 hT3 hC3 hM1 hKeep => ?_)
      simp only [↓reduceIte]
      have hM0' : ∀ m : Fin 16, (outBs3.drop (16 * m.val)).take 16 = leBytes128 (hwCbd2OutVec (prfI.take 64) m) := by
        intro m
        have hEq : (outBs3.drop (16 * m.val)).take 16 = ((outBs3.take 256).drop (16 * m.val)).take 16 := by
          rw [List.drop_take, List.take_take]; congr 1; omega
        have hEq1 : (outBs2.drop (16 * m.val)).take 16 = ((outBs2.take 256).drop (16 * m.val)).take 16 := by
          rw [List.drop_take, List.take_take]; congr 1; omega
        rw [hEq, hKeep rfl, ← hEq1]; simpa [cbd2HalfOff] using hM0 m
      have hOutEq : outBs3 = poly16VecBytes (neonCbd2Poly16 prfI) :=
        cbd2_two_halves_eq_poly16VecBytes hO3 hM0' (by simpa [cbd2HalfOff] using hM1)
      -- Reassemble low2 := lowBs3 ++ midAll ++ outBs3 (length 0x12d0)
      let low2 : List (BitVec 8) := lowBs3 ++ midAll ++ outBs3
      have hLow2Len : low2.length = 0x12d0 := by simp [low2, hL3, hMidLen, hO3]
      have hJoinLow2 : ptsTo (ab 0) .full low2 =
          ((ptsTo (ab 0) .full lowBs3 ∗ ptsTo (ab 0 + 0x8b0#64) .full midAll) ∗ ptsTo outBase .full outBs3) := by
        have hA := ptsTo_split_at (ab 0) (bs := low2) 0x10d0 (by omega) (by omega)
        have hT1 : low2.take 0x10d0 = lowBs3 ++ midAll := by
          dsimp only [low2]; rw [List.take_append_of_le_length (by simp [hL3, hMidLen]), List.take_of_length_le (by simp [hL3, hMidLen])]
        have hD1 : low2.drop 0x10d0 = outBs3 := by
          dsimp only [low2]
          rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hL3, hMidLen]), List.nil_append,
            show 0x10d0 - (lowBs3 ++ midAll).length = 0 by simp [hL3, hMidLen], List.drop_zero]
        have hB := ptsTo_split_at (ab 0) (bs := lowBs3 ++ midAll) 0x8b0 (by simp [hL3, hMidLen]) (by simp [hL3, hMidLen])
        have hT2 : (lowBs3 ++ midAll).take 0x8b0 = lowBs3 := by
          rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        have hD2 : (lowBs3 ++ midAll).drop 0x8b0 = midAll := by
          rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
            show 0x8b0 - lowBs3.length = 0 by omega, List.drop_zero]
        rw [hA, hT1, hD1, hB, hT2, hD2]
      have hPerm183 :
          (ptsTo (ab 0) .full lowBs3 ∗ ptsTo (polyInPtr + 64#64) .full (prfI.drop 64) ∗
           ptsTo outBase .full outBs3 ∗ ptsTo polyInPtr .full (prfI.take 64) ∗
           ptsTo (ab 0 + 0x8b0#64) .full prePrf ∗ ptsTo (polyInPtr + 128#64) .full postPrf ∗
           ptsTo e1Base .full e1Bs ∗ F) ⊢
          (ptsTo (ab 0) .full low2 ∗ ptsTo e1Base .full e1Bs ∗ F) := by
        rw [hJoinLow2, hSplit3, hSplit4]; sep_perm
      refine AtomSep.Entails.trans hPerm183 ?_
      -- Step b183: copy outBs3 from low2[0x10d0..0x12d0) into e1Bs[512*i .. 512*(i+1))
      let low2Chunk : Nat → BitVec 128 := fun k => word128OfBytesLE low2 (16 * k)
      let e1Chunk : Nat → BitVec 128 := fun k => word128OfBytesLE e1Bs (16 * k)
      let s183_0' : SymBuf := { base := ab 0, len := 0x12d0, chunk16 := some low2Chunk }
      let s183_1 : SymBuf := { base := e1Base, len := 1536, dq := .full, chunk16 := some e1Chunk }
      let s183_1' := { s183_1 with cache16 := (List.range 32).reverse.map fun k => (512 * i.val + 16 * k, low2Chunk (269 + k)) }
      let bases183 := symBases [s183_0', s183_1]
      have hBases183 : ∀ idx sb, ([s183_0', s183_1] : List SymBuf)[idx]? = some sb → sb.base = bases183 idx :=
        symBases_agree [s183_0', s183_1]
      have hSym183 : ∀ s sv, cbd2SymMap s = some sv → sv.eval bases183 = .int .w64 (envCtx.symAddr s) := fun _ _ h => nomatch h
      have hAlloca183 : ∀ slot sv, cbd2AllocaMap slot = some sv → sv.eval bases183 = .int .w64 (ab slot) := by
        intro slot sv h; simp only [cbd2AllocaMap] at h; split at h
        · rename_i hs; cases h; have : slot = 0 := beq_iff_eq.mp hs; subst this; rfl
        · cases h
      have hM183_0 : s183_0'.Matches (.init (ab 0) .full low2) :=
        symBuf_init_chunk16_noConst hLow2Len (by omega) (fun k hk => slice16_word128 hk)
      have hM183_1 : s183_1.Matches (.init e1Base .full e1Bs) :=
        symBuf_init_chunk16_noConst hE1Len (by omega) (fun k hk => slice16_word128 hk)
      let nextBlk183 : BlockId := if i.val + 1 ≠ 3 then 176 else 184
      let nextArgs183 : List Val :=
        if i.val + 1 ≠ 3 then
          [.int .w64 e1Base, .int .w64 outBase, .int .w64 (BitVec.ofNat 64 (i.val + 1)),
           .int .w64 zetasPtr, .int .w64 (polyInPtr + 128#64)]
        else [.int .w64 zetasPtr]
      let Stop183 : StepOutcome → BufMem → Prop := fun out m'' =>
        out = .jump nextBlk183 nextArgs183 [] ∧ SymBufsMatch [s183_0', s183_1'] m''
      have hReach183 : BufReaches (promoteFn mlkemV5Encaps1_l1 Mem2RegPlan.empty) envCtx.symAddr ab cfg.tlsBase Stop183
          183 ([.ptr 1 0, .ptr 0 0x10d0, .val (.int .w64 (BitVec.ofNat 64 i.val)),
                .val (.int .w64 zetasPtr), .val (.int .w64 polyInPtr),
                .val (.int .w64 (BitVec.ofNat 64 (i.val + 1)))].map (SymVal.eval bases183))
          [] [.init (ab 0) .full low2, .init e1Base .full e1Bs] arm64BufRawSem := by
        have h183 := step_b183_exact (ab 0) e1Base polyInPtr zetasPtr i low2Chunk e1Chunk
        cases hBlk183 : mlkemV5Encaps1_l1.blocks[183]? with
        | none => rw [hBlk183] at h183; exact False.elim h183
        | some blk183 =>
            rw [hBlk183] at h183
            rcases h183 with ⟨hTerm183, senv', hStep183, hCond183, hTArgs, hEArgs⟩
            refine bufReaches_condBr_of_stepMlKemOpsFast hBlk183 hTerm183 hBases183 hSym183 hAlloca183 hStep183
              (by rw [hCond183]; rfl) (symBufsMatch_cons hM183_0 (symBufsMatch_cons hM183_1 symBufsMatch_nil))
              fun m2 hM2' => ?_
            fin_cases i
            · rw [ite_eq_left (by decide), hTArgs]
              exact BufReaches.done _ _ _ _ ⟨by simp [nextBlk183, nextArgs183, outBase, e1Base, SymVal.eval, bases183, symBases, s183_0', s183_1], hM2'⟩
            · rw [ite_eq_left (by decide), hTArgs]
              exact BufReaches.done _ _ _ _ ⟨by simp [nextBlk183, nextArgs183, outBase, e1Base, SymVal.eval, bases183, symBases, s183_0', s183_1], hM2'⟩
            · rw [ite_eq_right (by decide), hEArgs]
              exact BufReaches.done _ _ _ _ ⟨by simp [nextBlk183, nextArgs183, SymVal.eval, bases183], hM2'⟩
      have hWp183 := arm64WpPromotedBlock_of_bufReaches (envCtx := envCtx) (cfg := cfg) (onExit := onExit)
        (post := post) (tailPost := tailPost) (F := F) encaps1V5_keptPlan_valid
        (bufReaches_keptAllocaPlan (sz := 16896) hReach183)
        (fun nb' nvs' nrs' m'' hStop' => by
          rcases hStop' with ⟨hJ', hM''⟩; cases hJ'
          rcases symBufsMatch_cons_elim hM'' with ⟨c0', r1'', rfl, hc0', h1''⟩
          rcases symBufsMatch_cons_elim h1'' with ⟨c1', r2'', rfl, hc1', h2''⟩
          rw [MlKemV5BufSim.symBufsMatch_nil_elim h2'']
          rcases hc0' with ⟨low2', rfl, hL2'Val, _, _, _, _, hCh2'⟩
          rcases hc1' with ⟨e1Bs', rfl, hE1'Val, _, _, hC16_e1, _, hCh_e1⟩
          have hLow2Eq : low2' = low2 := by
            apply list_eq_of_chunks16 (n := 301) (by simpa [s183_0'] using hL2'Val) (by omega)
            intro k hk
            have h1 := hCh2' low2Chunk k rfl rfl (by dsimp [s183_0']; omega)
            rw [h1, ← slice16_word128 (by omega)]
          have hTakeLow' : low2'.take 0x5c0 = lowFull.take 0x5c0 := by
            rw [hLow2Eq]
            have h1 : low2.take 0x5c0 = lowBs3.take 0x5c0 := by
              dsimp only [low2]; rw [List.take_append_of_le_length (by simp [hL3]; omega),
                List.take_append_of_le_length (by omega)]
            have h2 : lowBs1.take 0x5c0 = lowFull.take 0x5c0 := by
              rw [hLowBs1Eq, List.take_take]; congr 1
            rw [h1, hT3, hT2, h2]
          have hCst' : (low2'.drop 0x750).take 352 = cbd2CstBytes := by
            rw [hLow2Eq]
            have h1 : (low2.drop 0x750).take 352 = (lowBs3.drop 0x750).take 352 := by
              dsimp only [low2]
              rw [List.append_assoc, List.drop_append_of_le_length (by omega),
                List.take_append_of_le_length (by simp [hL3])]
            rw [h1, hC3]
          have hMid' : (low2'.drop 0x8b0).take 0x820 = (lowFull.drop 0x8b0).take 0x820 := by
            rw [hLow2Eq, ← hMidAllEq]
            dsimp only [low2]
            rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
              show 0x8b0 - lowBs3.length = 0 by omega, List.drop_zero,
              List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
          have hSliceI : (e1Bs'.drop (512 * i.val)).take 512 =
              poly16VecBytes (neonCbd2Poly16 ((lowFull.drop (0x8b0 + 128 * i.val)).take 128)) := by
            rw [← hPrfIEq, ← hOutEq]
            apply list_eq_of_chunks16 (n := 32) (by simp [hE1'Val, s183_1', s183_1]; omega) (by omega)
            intro k hk
            have hMem : k ∈ (List.range 32).reverse := by simp [List.mem_range, hk]
            have hLk := lookupNat_map_mem (xs := (List.range 32).reverse)
              (g := fun m => 512 * i.val + 16 * m) (f := fun m => low2Chunk (269 + m))
              (fun a _ b _ h => by omega) hMem
            have hEq := (hC16_e1 _ _ hLk).2.2
            have hL : (((e1Bs'.drop (512 * i.val)).take 512).drop (16 * k)).take 16 =
                (e1Bs'.drop (512 * i.val + 16 * k)).take 16 := by
              rw [List.drop_take, List.take_take, List.drop_drop]; congr 1; omega
            have hR : (low2.drop (16 * (269 + k))).take 16 = (outBs3.drop (16 * k)).take 16 := by
              dsimp only [low2]
              rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hL3, hMidLen]; omega), List.nil_append,
                show 16 * (269 + k) - (lowBs3 ++ midAll).length = 16 * k by simp [hL3, hMidLen]; omega]
            rw [hL, hEq, ← slice16_word128 (by omega), hR]
          have hSliceOther : ∀ j : Fin 3, j ≠ i →
              (e1Bs'.drop (512 * j.val)).take 512 = (e1Bs.drop (512 * j.val)).take 512 := by
            intro j hne
            apply list_eq_of_chunks16 (n := 32) (by simp [hE1'Val, s183_1', s183_1]; omega) (by simp [hE1Len]; omega)
            intro k hk
            have hMiss : lookupNat s183_1'.cache16 (16 * (32 * j.val + k)) = none :=
              lookupNat_map_not_mem (fun a ha => by
                simp [List.mem_range] at ha
                have hji : j.val ≠ i.val := fun h => hne (Fin.ext h)
                omega)
            have h1 := hCh_e1 e1Chunk (32 * j.val + k) rfl hMiss (by dsimp [s183_1', s183_1]; omega)
            have hL : (((e1Bs'.drop (512 * j.val)).take 512).drop (16 * k)).take 16 =
                (e1Bs'.drop (16 * (32 * j.val + k))).take 16 := by
              rw [List.drop_take, List.take_take, List.drop_drop]
              have ha : 512 * j.val + 16 * k = 16 * (32 * j.val + k) := by omega
              have hb : min 16 (512 - 16 * k) = 16 := by omega
              rw [ha, hb]
            have hR : (((e1Bs.drop (512 * j.val)).take 512).drop (16 * k)).take 16 =
                (e1Bs.drop (16 * (32 * j.val + k))).take 16 := by
              rw [List.drop_take, List.take_take, List.drop_drop]
              have ha : 512 * j.val + 16 * k = 16 * (32 * j.val + k) := by omega
              have hb : min 16 (512 - 16 * k) = 16 := by omega
              rw [ha, hb]
            rw [hL, hR, h1, ← slice16_word128 (by omega)]
          have hC := hCont low2' e1Bs' hL2'Val hE1'Val hTakeLow' hCst' hMid' hSliceI hSliceOther
          simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, s183_0', s183_1', s183_1, e1Base]
          refine AtomSep.Entails.trans (by sep_perm) ?_
          by_cases hLt : i.val + 1 ≠ 3
          · dsimp only [nextBlk183, nextArgs183, e1Base, outBase, polyInPtr]
            rw [ite_eq_left hLt, ite_eq_left hLt]
            rw [ite_eq_left hLt] at hC
            exact hC
          · dsimp only [nextBlk183, nextArgs183]
            rw [ite_eq_right hLt, ite_eq_right hLt]
            rw [ite_eq_right hLt] at hC
            exact hC)
        (fun _ _ _ hStop' => nomatch hStop'.1)
      simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, SymVal.eval, bases183, symBases,
        s183_0', s183_1, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ] at hWp183
      exact AtomSep.Entails.trans (by sep_perm) hWp183)
    (fun _ _ _ hStop => nomatch hStop.1)
  simp only [interpBufMem_arm64_init, interpBufMem_arm64_nil, SymVal.eval, bases, symBases, sbuf0,
    List.map, List.getElem?_cons_zero] at hWp176
  exact AtomSep.Entails.trans (by sep_perm) hWp176

/-- Full 3-polynomial `e1` CBD2 loop (`b176..b183` × 3 → `b184`). -/
private theorem phase4_e1_cbd2_loop_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {zetasPtr : BitVec 64}
    {lowFull e1Bs : List (BitVec 8)}
    (hLowLen : lowFull.length = 0x12d0)
    (hCst : (lowFull.drop 0x750).take 352 = cbd2CstBytes)
    (hE1Len : e1Bs.length = 1536)
    (hCont : ∀ lowFull' e1Bs' : List (BitVec 8),
      lowFull'.length = 0x12d0 →
      e1Bs'.length = 1536 →
      lowFull'.take 0x5c0 = lowFull.take 0x5c0 →
      (lowFull'.drop 0x750).take 352 = cbd2CstBytes →
      (lowFull'.drop 0x8b0).take 0x820 = (lowFull.drop 0x8b0).take 0x820 →
      (∀ i : Fin 3, (e1Bs'.drop (512 * i.val)).take 512 =
        poly16VecBytes (neonCbd2Poly16 ((lowFull.drop (0x8b0 + 128 * i.val)).take 128))) →
      (ptsTo (ab 0) .full lowFull' ∗ ptsTo (ab 0 + 0x36c0#64) .full e1Bs' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 184 [.int .w64 zetasPtr] []) :
    (ptsTo (ab 0) .full lowFull ∗ ptsTo (ab 0 + 0x36c0#64) .full e1Bs ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 176
        [.int .w64 (ab 0 + 0x36c0#64), .int .w64 (ab 0 + 0x10d0#64),
         .int .w64 0#64, .int .w64 zetasPtr, .int .w64 (ab 0 + 0x8b0#64)] [] := by
  have hSub : ∀ (l1 l2 : List (BitVec 8)) (i : Fin 3),
      (l1.drop 0x8b0).take 0x820 = (l2.drop 0x8b0).take 0x820 →
      (l1.drop (0x8b0 + 128 * i.val)).take 128 = (l2.drop (0x8b0 + 128 * i.val)).take 128 := by
    intro l1 l2 i hEq
    have hA : (l1.drop (0x8b0 + 128 * i.val)).take 128 = (((l1.drop 0x8b0).take 0x820).drop (128 * i.val)).take 128 := by
      rw [List.drop_take, List.drop_drop, List.take_take]; congr 1; omega
    have hB : (l2.drop (0x8b0 + 128 * i.val)).take 128 = (((l2.drop 0x8b0).take 0x820).drop (128 * i.val)).take 128 := by
      rw [List.drop_take, List.drop_drop, List.take_take]; congr 1; omega
    rw [hA, hB, hEq]
  refine phase4_e1_poly_ok (i := ⟨0, by decide⟩) hLowLen hCst hE1Len
    fun low1 e1_1 hL1 hE1 hT1 hC1 hM1 hS0 _ => ?_
  dsimp only; rw [ite_eq_left (by decide)]
  have hP1 : ab 0 + BitVec.ofNat 64 (0x8b0 + 128 * 0) + 128#64 = ab 0 + BitVec.ofNat 64 (0x8b0 + 128 * 1) := by
    rw [BitVec.add_assoc]; rfl
  rw [hP1]
  refine phase4_e1_poly_ok (i := ⟨1, by decide⟩) hL1 hC1 hE1
    fun low2 e1_2 hL2 hE2 hT2 hC2 hM2 hS1 hO1 => ?_
  dsimp only; rw [ite_eq_left (by decide)]
  have hP2 : ab 0 + BitVec.ofNat 64 (0x8b0 + 128 * 1) + 128#64 = ab 0 + BitVec.ofNat 64 (0x8b0 + 128 * 2) := by
    rw [BitVec.add_assoc]; rfl
  rw [hP2]
  refine phase4_e1_poly_ok (i := ⟨2, by decide⟩) hL2 hC2 hE2
    fun low3 e1_3 hL3 hE3 hT3 hC3 hM3 hS2 hO2 => ?_
  dsimp only; rw [ite_eq_right (by decide)]
  refine hCont low3 e1_3 hL3 hE3 (hT3.trans (hT2.trans hT1)) hC3 (hM3.trans (hM2.trans hM1)) fun i => ?_
  fin_cases i
  · rw [hO2 ⟨0, by decide⟩ (by decide), hO1 ⟨0, by decide⟩ (by decide), hS0]
  · rw [hO2 ⟨1, by decide⟩ (by decide), hS1, hSub low1 lowFull ⟨1, by decide⟩ hM1]
  · rw [hS2, hSub low2 lowFull ⟨2, by decide⟩ (hM2.trans hM1)]

/-! ## 5. Keccak & Memset Setup Blocks (`b173..b175` → `b176`, `b184..b185` → `b186`) -/

private abbrev LogEntry := Nat × Nat × List (BitVec 8)

private def applyWritesRev (bs : List (BitVec 8)) : List LogEntry → List (BitVec 8)
  | [] => bs
  | (off, _, val) :: rest => AtomSep.Pure.writeSlice (applyWritesRev bs rest) off val

private def logValid (limit : Nat) (ws : List LogEntry) : Bool :=
  ws.all fun p => Nat.ble (p.1 + p.2.1) limit

private def logLensOk (ws : List LogEntry) : Prop :=
  ∀ p ∈ ws, p.2.2.length = p.2.1

private def logRangeDisjoint (rOff rLen : Nat) (ws : List LogEntry) : Bool :=
  ws.all fun p => MlKemV5BufSim.disjointRange p.1 p.2.1 rOff rLen

private def lookupLogSlice (ws : List LogEntry) (rOff rLen : Nat) : Option (List (BitVec 8)) :=
  match ws with
  | [] => none
  | (off, len, val) :: rest =>
      if Nat.beq off rOff && Nat.beq len rLen then some val
      else if MlKemV5BufSim.disjointRange off len rOff rLen then lookupLogSlice rest rOff rLen
      else none

private theorem disjointRange_iff (a la b lb : Nat) :
    MlKemV5BufSim.disjointRange a la b lb = true ↔ (a + la ≤ b ∨ b + lb ≤ a) := by
  simp [MlKemV5BufSim.disjointRange, Nat.ble_eq]

private theorem applyWritesRev_length {bs : List (BitVec 8)} {ws : List LogEntry}
    (hLen : bs.length = 16896) (hVal : logValid 16896 ws = true) (hL : logLensOk ws) :
    (applyWritesRev bs ws).length = 16896 := by
  induction ws with
  | nil => exact hLen
  | cons p rest ih =>
      rcases p with ⟨off, len, val⟩
      simp only [logValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      have hVL : val.length = len := hL _ (List.mem_cons_self ..)
      have hRest : (applyWritesRev bs rest).length = 16896 :=
        ih hVal.2 (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      dsimp only [applyWritesRev]
      rw [AtomSep.Pure.writeSlice_length (by omega), hRest]

private theorem applyWritesRev_disjoint {bs : List (BitVec 8)} {ws : List LogEntry} {rOff rLen : Nat}
    (hLen : bs.length = 16896) (hVal : logValid 16896 ws = true) (hL : logLensOk ws)
    (hDisj : logRangeDisjoint rOff rLen ws = true) :
    AtomSep.Pure.readSlice (applyWritesRev bs ws) rOff rLen = AtomSep.Pure.readSlice bs rOff rLen := by
  induction ws with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨off, len, val⟩
      simp only [logValid, logRangeDisjoint, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal hDisj
      have hVL : val.length = len := hL _ (List.mem_cons_self ..)
      have hRL : logLensOk rest := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hRestLen := applyWritesRev_length hLen hVal.2 hRL
      have hD := (disjointRange_iff off len rOff rLen).mp hDisj.1
      dsimp only [applyWritesRev]
      rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega)]
      exact ih hVal.2 hRL hDisj.2

private theorem applyWritesRev_lookup {bs val : List (BitVec 8)} {ws : List LogEntry} {rOff rLen : Nat}
    (hLen : bs.length = 16896) (hVal : logValid 16896 ws = true) (hL : logLensOk ws)
    (hLk : lookupLogSlice ws rOff rLen = some val) :
    AtomSep.Pure.readSlice (applyWritesRev bs ws) rOff rLen = val := by
  induction ws with
  | nil => cases hLk
  | cons p rest ih =>
      rcases p with ⟨off, len, v⟩
      simp only [logValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq] at hVal
      have hVL : v.length = len := hL _ (List.mem_cons_self ..)
      have hRL : logLensOk rest := fun q hq => hL q (List.mem_cons_of_mem _ hq)
      have hRestLen := applyWritesRev_length hLen hVal.2 hRL
      simp only [lookupLogSlice] at hLk
      split at hLk
      · rename_i hHit
        cases hLk
        simp only [Bool.and_eq_true, Nat.beq_eq] at hHit
        rcases hHit with ⟨rfl, rfl⟩
        dsimp only [applyWritesRev]
        simpa [hVL] using AtomSep.Pure.readSlice_writeSlice_same (bs := applyWritesRev bs rest)
          (off := off) (patch := val) (by omega)
      · split at hLk
        · rename_i hD
          have hDisj := (disjointRange_iff off len rOff rLen).mp hD
          dsimp only [applyWritesRev]
          rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega)]
          exact ih hVal.2 hRL hLk
        · cases hLk

private def stepLogPure (p : CorePureOp) (sargs : List SymVal) : Option SymVal :=
  match p, sargs with
  | .allocaAddr 0 (.ofNat off), [] => some (.ptr 0 off)
  | .const .w32 c, [] => some (.val (.int .w32 c))
  | .const .w64 c, [] => some (.val (.int .w64 c))
  | .const128 c, [] => some (.val (.v128 c))
  | .zext .w32 .w64, [.val (.int .w32 c)] => some (.val (.int .w64 (BitVec.zeroExtend 64 c)))
  | .trunc .w64 .w8, [.val (.int .w64 c)] => some (.val (.int .w8 (BitVec.truncate 8 c)))
  | .bin .or .w32, [.val (.int .w32 a), .val (.int .w32 b)] => some (.val (.int .w32 (a ||| b)))
  | .bin .or .w64, [.val (.int .w64 a), .val (.int .w64 b)] => some (.val (.int .w64 (a ||| b)))
  | .bin .add .w64, [.ptr 0 off, .val (.int .w64 k)] => some (.ptr 0 (off + k.toNat))
  | _, _ => none

private def stepLogOp (ab0 : BitVec 64) (r128 : Nat → BitVec 128)
    (op : Op) (senv : List SymVal) (ws : List LogEntry) : Option (List SymVal × List LogEntry) :=
  match op with
  | .pure p argVars =>
      (stepLogPure p (argVars.map (symEnvGet senv))).map fun v => (v :: senv, ws)
  | .load .w128 addrVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          if Nat.ble (off + 16) 16896 && logRangeDisjoint off 16 ws then
            some (.val (.v128 (r128 off)) :: senv, ws)
          else none
      | _ => none
  | .store w addrVar valVar =>
      match symEnvGet senv addrVar with
      | .ptr 0 off =>
          if Nat.ble (off + w.bytes) 16896 then
            let v := (symEnvGet senv valVar).eval (fun _ => ab0)
            some (senv, (off, w.bytes, Val.encodeLE w v) :: ws)
          else none
      | _ => none
  | _ => none

private def stepLogOps (ab0 : BitVec 64) (r128 : Nat → BitVec 128) :
    List Op → List SymVal → List LogEntry → Option (List SymVal × List LogEntry)
  | [], senv, ws => some (senv, ws)
  | op :: rest, senv, ws =>
      (stepLogOp ab0 r128 op senv ws).bind fun (senv', ws') => stepLogOps ab0 r128 rest senv' ws'

private theorem stepLogPure_sound (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) {p : CorePureOp} {sargs : List SymVal} {sv : SymVal}
    (h : stepLogPure p sargs = some sv) :
    evalCorePureOp symAddr ab tls p (sargs.map (SymVal.eval (fun _ => ab 0))) =
      sv.eval (fun _ => ab 0) := by
  unfold stepLogPure at h
  split at h <;> cases h
  · rename_i off
    cases off with
    | zero => simp [evalCorePureOp, SymVal.eval]
    | succ m =>
        change Val.int .w64 (ab 0 + BitVec.ofInt 64 (Int.ofNat (m + 1))) = Val.int .w64 (ab 0 + BitVec.ofNat 64 (m + 1))
        rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i off0 k
    have hEval0 : ∀ n, (SymVal.ptr 0 n).eval (fun _ => ab 0) = .int .w64 (ab 0 + BitVec.ofNat 64 n) :=
      fun n => by cases n <;> simp [SymVal.eval]
    rw [List.map, List.map, List.map, hEval0, hEval0]
    simp only [SymVal.eval, evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD,
      List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, dite_true]
    congr 1
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]

private theorem symVal_ptr0_as64 (ab0 : BitVec 64) (off : Nat) :
    ((SymVal.ptr 0 off).eval (fun _ => ab0)).as64 = ab0 + BitVec.ofNat 64 off := by
  cases off with
  | zero => simp [SymVal.eval, Val.as64]
  | succ n => simp [SymVal.eval, Val.as64]

private theorem ptsTo_split3 {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hBnd : off + len ≤ bs.length) (hB64 : bs.length ≤ 2 ^ 64) :
    ptsTo base .full bs =
      ((ptsTo base .full (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 off) .full (AtomSep.Pure.readSlice bs off len)) ∗
       ptsTo (base + BitVec.ofNat 64 (off + len)) .full (bs.drop (off + len))) := by
  have h1 := ptsTo_split_at base (bs := bs) (off + len) hBnd hB64
  have h2 := ptsTo_split_at base (bs := bs.take (off + len)) off (by simp; omega) (by simp; omega)
  have hT : (bs.take (off + len)).take off = bs.take off := by rw [List.take_take]; congr 1; omega
  have hD : (bs.take (off + len)).drop off = AtomSep.Pure.readSlice bs off len := by
    rw [List.drop_take]; simp [AtomSep.Pure.readSlice]
  rw [h1, h2, hT, hD]

private theorem ptsTo_join_writeSlice {base : BitVec 64} {bs patch : List (BitVec 8)} {off : Nat}
    (hBnd : off + patch.length ≤ bs.length) (hB64 : bs.length ≤ 2 ^ 64) :
    ((ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 off) .full patch) ∗
     ptsTo (base + BitVec.ofNat 64 (off + patch.length)) .full (bs.drop (off + patch.length))) =
    ptsTo base .full (AtomSep.Pure.writeSlice bs off patch) := by
  have hLen := AtomSep.Pure.writeSlice_length hBnd
  have hS := ptsTo_split3 (base := base) (bs := AtomSep.Pure.writeSlice bs off patch)
    (off := off) (len := patch.length) (by omega) (by omega)
  have hT : (AtomSep.Pure.writeSlice bs off patch).take off = bs.take off := by
    rw [AtomSep.Solvers.writeSlice_eq_append, List.take_append_of_le_length (by simp; omega),
      List.take_take, Nat.min_self]
  have hM : AtomSep.Pure.readSlice (AtomSep.Pure.writeSlice bs off patch) off patch.length = patch :=
    AtomSep.Pure.readSlice_writeSlice_same hBnd
  have hD : (AtomSep.Pure.writeSlice bs off patch).drop (off + patch.length) = bs.drop (off + patch.length) := by
    rw [AtomSep.Solvers.writeSlice_eq_append, ← List.append_assoc, List.drop_append]
    have hL : (bs.take off ++ patch).length = off + patch.length := by simp; omega
    rw [List.drop_eq_nil_of_le (by rw [hL]), List.nil_append, hL, Nat.sub_self, List.drop_zero]
  rw [hS, hT, hM, hD]

private theorem funcm_store_slice_full
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : MemW} {v : Val}
    {k : Unit → FuncM α}
    (hBnd : off + w.bytes ≤ bs.length) (hB64 : bs.length ≤ 2 ^ 64)
    (hK : (ptsTo base .full (AtomSep.Pure.writeSlice bs off (Val.encodeLE w v)) ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (k ())) :
    (ptsTo base .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail (.store w (base + BitVec.ofNat 64 off) v k) := by
  have hS := ptsTo_split3 (base := base) (bs := bs) (off := off) (len := w.bytes) hBnd hB64
  have hPull : (ptsTo base .full bs ∗ F) =
      (ptsTo (base + BitVec.ofNat 64 off) .full (AtomSep.Pure.readSlice bs off w.bytes) ∗
        (ptsTo base .full (bs.take off) ∗ ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) .full (bs.drop (off + w.bytes)) ∗ F)) := by
    rw [hS]; exact AtomSep.Entails.antisymm (by sep_perm) (by sep_perm)
  refine funcm_store_full_pulled (A := arm64V4Arch) hPull (by simp [AtomSep.Pure.readSlice]; omega) ?_
  have hELen : (Val.encodeLE w v).length = w.bytes := Val.encodeLE_length w v
  have hJ := ptsTo_join_writeSlice (base := base) (bs := bs) (patch := Val.encodeLE w v) (off := off)
    (by omega) hB64
  rw [hELen] at hJ
  have hPerm :
      ((ptsTo base .full (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 (off + w.bytes)) .full (bs.drop (off + w.bytes)) ∗ F) ∗
       ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE w v)) ⊢
      (ptsTo base .full (AtomSep.Pure.writeSlice bs off (Val.encodeLE w v)) ∗ F) := by
    rw [← hJ]; sep_perm
  exact AtomSep.Entails.trans hPerm hK

private theorem arm64WpFuncM_of_stepLogOps
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {orig : List (BitVec 8)} {rest : List PromotedOp}
    {k : List Val → RegEnv → FuncM α}
    (hOrigLen : orig.length = 16896) :
    ∀ (ops : List Op) (senv senv' : List SymVal) (ws ws' : List LogEntry),
      stepLogOps (ab 0) (fun off => word128OfBytesLE orig off) ops senv ws = some (senv', ws') →
      logValid 16896 ws = true →
      logLensOk ws →
      ((ptsTo (ab 0) .full (applyWritesRev orig ws') ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval (fun _ => ab 0))) [] k)) →
      (ptsTo (ab 0) .full (applyWritesRev orig ws) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail
          (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest)
            (senv.map (SymVal.eval (fun _ => ab 0))) [] k)
  | [], senv, senv', ws, ws', hStep, _, _, hCont => by
      cases hStep; exact hCont
  | op :: opsTail, senv, senv', ws, ws', hStep, hVal, hL, hCont => by
      simp only [stepLogOps, Option.bind_eq_some_iff] at hStep
      rcases hStep with ⟨⟨senv1, ws1⟩, hOp, hTail⟩
      simp only [List.map_cons, List.cons_append]
      cases op with
      | pure p argVars =>
          simp only [stepLogOp, Option.map_eq_some_iff] at hOp
          rcases hOp with ⟨sv, hP, hEq⟩
          cases hEq
          have hEval := stepLogPure_sound envCtx.symAddr ab cfg.tlsBase hP
          have hArgs : envGetList (senv.map (SymVal.eval (fun _ => ab 0))) argVars =
              (argVars.map (symEnvGet senv)).map (SymVal.eval (fun _ => ab 0)) :=
            MlKemV5BufSim.envGetList_map_symVal (fun _ => ab 0) senv argVars
          dsimp only [evalPromotedOps]
          rw [hArgs, hEval]
          exact arm64WpFuncM_of_stepLogOps hOrigLen opsTail (sv :: senv) senv' ws ws' hTail hVal hL hCont
      | load w addrVar =>
          cases w <;> simp only [stepLogOp] at hOp <;> try cases hOp
          cases hPtr : symEnvGet senv addrVar with
          | ptr idx off =>
              cases idx with
              | zero =>
                  rw [hPtr] at hOp
                  simp only [Bool.and_eq_true, Nat.ble_eq] at hOp
                  split at hOp
                  · rename_i hCond
                    cases hOp
                    have hCurLen := applyWritesRev_length hOrigLen hVal hL
                    have hAddr : (envGet (senv.map (SymVal.eval (fun _ => ab 0))) addrVar).as64 =
                        ab 0 + BitVec.ofNat 64 off := by
                      rw [MlKemV5BufSim.envGet_map_symVal, hPtr, symVal_ptr0_as64]
                    have hSlice : ((applyWritesRev orig ws).drop off).take 16 =
                        Val.encodeLE .w128 (.v128 (word128OfBytesLE orig off)) := by
                      have hD := applyWritesRev_disjoint hOrigLen hVal hL hCond.2
                      change AtomSep.Pure.readSlice (applyWritesRev orig ws) off 16 = _
                      rw [hD]; exact slice16_word128 (by omega)
                    have hDec : Val.decodeLE .w128 (((applyWritesRev orig ws).drop off).take 16) =
                        .v128 (word128OfBytesLE orig off) := by
                      rw [hSlice, encodeLE_w128_eq]
                      simp [Val.decodeLE, AtomSep.Pure.word128OfBytesLE_leBytes128]
                    dsimp only [evalPromotedOps]
                    refine funcm_load_slice_pulled (A := arm64V4Arch) rfl hAddr (by dsimp [MemW.bytes]; omega) ?_
                    rw [hDec]
                    exact arm64WpFuncM_of_stepLogOps hOrigLen opsTail
                      (.val (.v128 (word128OfBytesLE orig off)) :: senv) senv' ws ws' hTail hVal hL hCont
                  · cases hOp
              | succ _ => rw [hPtr] at hOp; cases hOp
          | _ => rw [hPtr] at hOp; cases hOp
      | store w addrVar valVar =>
          simp only [stepLogOp] at hOp
          cases hPtr : symEnvGet senv addrVar with
          | ptr idx off =>
              cases idx with
              | zero =>
                  rw [hPtr] at hOp; simp only at hOp
                  split at hOp
                  · rename_i hBnd
                    have hSome := Option.some.inj hOp
                    have hE : senv = senv1 := congrArg Prod.fst hSome
                    have hW : (off, w.bytes, Val.encodeLE w ((symEnvGet senv valVar).eval (fun _ => ab 0))) :: ws = ws1 :=
                      congrArg Prod.snd hSome
                    subst hE; subst hW
                    simp only [Nat.ble_eq] at hBnd
                    have hCurLen := applyWritesRev_length hOrigLen hVal hL
                    have hAddr : (envGet (senv.map (SymVal.eval (fun _ => ab 0))) addrVar).as64 =
                        ab 0 + BitVec.ofNat 64 off := by
                      rw [MlKemV5BufSim.envGet_map_symVal, hPtr, symVal_ptr0_as64]
                    have hValEq : envGet (senv.map (SymVal.eval (fun _ => ab 0))) valVar =
                        (symEnvGet senv valVar).eval (fun _ => ab 0) :=
                      MlKemV5BufSim.envGet_map_symVal (fun _ => ab 0) senv valVar
                    dsimp only [evalPromotedOps]
                    rw [hAddr, hValEq]
                    refine funcm_store_slice_full (by omega) (by omega) ?_
                    have hVal' : logValid 16896 ((off, w.bytes, Val.encodeLE w ((symEnvGet senv valVar).eval (fun _ => ab 0))) :: ws) = true := by
                      simp only [logValid, List.all_cons, Bool.and_eq_true, Nat.ble_eq]
                      exact ⟨hBnd, hVal⟩
                    have hL' : logLensOk ((off, w.bytes, Val.encodeLE w ((symEnvGet senv valVar).eval (fun _ => ab 0))) :: ws) := by
                      intro q hq
                      rcases List.mem_cons.mp hq with rfl | hq'
                      · exact Val.encodeLE_length w _
                      · exact hL q hq'
                    exact arm64WpFuncM_of_stepLogOps hOrigLen opsTail senv senv' _ ws' hTail hVal' hL' hCont
                  · cases hOp
              | succ _ => rw [hPtr] at hOp; cases hOp
          | _ => rw [hPtr] at hOp; cases hOp
      | _ => simp [stepLogOp] at hOp

private theorem arm64WpFuncM_of_stepLogOps_nil
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {orig : List (BitVec 8)} {rest : List PromotedOp}
    {k : List Val → RegEnv → FuncM α}
    (hOrigLen : orig.length = 16896)
    (ops : List Op) (senv senv' : List SymVal) (ws' : List LogEntry)
    (hStep : stepLogOps (ab 0) (fun off => word128OfBytesLE orig off) ops senv [] = some (senv', ws'))
    (hCont : (ptsTo (ab 0) .full (applyWritesRev orig ws') ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase rest (senv'.map (SymVal.eval (fun _ => ab 0))) [] k)) :
    (ptsTo (ab 0) .full orig ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (evalPromotedOps envCtx.symAddr ab cfg.tlsBase (ops.map .orig ++ rest) (senv.map (SymVal.eval (fun _ => ab 0))) [] k) :=
  arm64WpFuncM_of_stepLogOps hOrigLen ops senv senv' [] ws' hStep rfl (fun _ h => nomatch h) hCont

private theorem logLensOk_of_stepLogOps (ab0 : BitVec 64) (r128 : Nat → BitVec 128) :
    ∀ (ops : List Op) (senv senv' : List SymVal) (ws ws' : List LogEntry),
      stepLogOps ab0 r128 ops senv ws = some (senv', ws') →
      logValid 16896 ws = true → logLensOk ws →
      logValid 16896 ws' = true ∧ logLensOk ws'
  | [], _, _, _, _, h, hV, hL => by cases h; exact ⟨hV, hL⟩
  | op :: rest, senv, senv', ws, ws', h, hV, hL => by
      simp only [stepLogOps, Option.bind_eq_some_iff] at h
      rcases h with ⟨⟨s1, w1⟩, hOp, hRest⟩
      have h1 : logValid 16896 w1 = true ∧ logLensOk w1 := by
        cases op with
        | pure _ _ => simp only [stepLogOp, Option.map_eq_some_iff] at hOp; rcases hOp with ⟨_, _, hEq⟩; cases hEq; exact ⟨hV, hL⟩
        | load w addrVar =>
            cases w <;> simp only [stepLogOp] at hOp <;> try cases hOp
            cases hPtr : symEnvGet senv addrVar <;> rw [hPtr] at hOp <;> try cases hOp
            rename_i idx off
            cases idx <;> try cases hOp
            simp only at hOp
            split at hOp
            · have hW : ws = w1 := congrArg Prod.snd (Option.some.inj hOp)
              subst hW; exact ⟨hV, hL⟩
            · cases hOp
        | store w addrVar _ =>
            simp only [stepLogOp] at hOp
            cases hPtr : symEnvGet senv addrVar <;> rw [hPtr] at hOp <;> try cases hOp
            rename_i idx off
            cases idx <;> try cases hOp
            simp only at hOp
            split at hOp
            · rename_i hBnd
              have hW : (off, w.bytes, Val.encodeLE w ((symEnvGet senv _).eval (fun _ => ab0))) :: ws = w1 :=
                congrArg Prod.snd (Option.some.inj hOp)
              subst hW
              refine ⟨by simp only [logValid, List.all_cons, hBnd, Bool.true_and]; exact hV, fun q hq => ?_⟩
              rcases List.mem_cons.mp hq with rfl | hq'
              · exact Val.encodeLE_length w _
              · exact hL q hq'
            · cases hOp
        | _ => simp [stepLogOp] at hOp
      exact logLensOk_of_stepLogOps ab0 r128 rest s1 senv' w1 ws' hRest h1.1 h1.2

private theorem sep_elim_pure_end {φ : Prop} {R P Q : SepProp} (h : φ → ((R ∗ P) ⊢ Q)) :
    (R ∗ P ∗ ⌜φ⌝) ⊢ Q :=
  AtomSep.Entails.trans (by sep_perm) (AtomSep.pure_sepConj_elim_left h)

private theorem bitvec_add_toNat_le (a : BitVec 64) (off len : Nat)
    (h : a.toNat + (off + len) ≤ 2 ^ 64) : (a + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have h1 : (a + BitVec.ofNat 64 off).toNat = (a.toNat + off % 2 ^ 64) % 2 ^ 64 := rfl
  have h2 : (a.toNat + off % 2 ^ 64) % 2 ^ 64 ≤ a.toNat + off % 2 ^ 64 := Nat.mod_le _ _
  have h3 : off % 2 ^ 64 ≤ off := Nat.mod_le _ _
  omega

/-- Step `Op.call 1 1` (`memset(ab 0 + 0x36c0, 0, 1536)`) inside `ptsTo (ab 0) .full bs`. -/
private theorem funcm_call_memset_1536_slice
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {ab0 : BitVec 64} {bs : List (BitVec 8)} {k : List Val → FuncM α}
    (hAb : ab0.toNat + 16896 ≤ 2 ^ 64) (hLen : bs.length = 16896)
    (hMemset : Encaps1Memset1536Ok envCtx)
    (hCont : ∀ rv : Val,
      (ptsTo ab0 .full (AtomSep.Pure.writeSlice bs 0x36c0 (List.replicate 1536 0#8)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo ab0 .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 1 1 [.int .w64 (ab0 + 0x36c0#64), .int .w64 0#64, .int .w64 1536#64] k) := by
  have hS := ptsTo_split3 (base := ab0) (bs := bs) (off := 0x36c0) (len := 1536) (by omega) (by omega)
  have hRlen : (AtomSep.Pure.readSlice bs 0x36c0 1536).length = 1536 := by simp [AtomSep.Pure.readSlice, hLen]
  rcases hMemset (AtomSep.Pure.readSlice bs 0x36c0 1536) hRlen with ⟨spec, hCall, hPre, hPost⟩
  refine arm64WpFuncM_call spec hCall
    (F := ptsTo ab0 .full (bs.take 0x36c0) ∗ ptsTo (ab0 + 0x3cc0#64) .full (bs.drop 0x3cc0) ∗ F) ?_ fun rets => ?_
  · rw [hS]
    exact AtomSep.Entails.trans (by sep_perm)
      (AtomSep.sepConj_mono (hPre (ab0 + 0x36c0#64) (bitvec_add_toNat_le ab0 0x36c0 1536 (by omega))) (AtomSep.Entails.refl _))
  · refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.Entails.refl _) (hPost (ab0 + 0x36c0#64) rets)) ?_
    refine sep_elim_pure_end fun hR => ?_
    rcases hR with ⟨rv, rfl⟩
    have hJ := ptsTo_join_writeSlice (base := ab0) (bs := bs) (patch := List.replicate 1536 0#8)
      (off := 0x36c0) (by rw [List.length_replicate, hLen]; omega) (by omega)
    simp only [List.length_replicate] at hJ
    exact AtomSep.Entails.trans (by rw [← hJ]; sep_perm) (hCont rv)

private theorem writeSlice_take_comm {bs patch : List (BitVec 8)} {off n : Nat}
    (hBnd : off + patch.length ≤ n) (hN : n ≤ bs.length) :
    AtomSep.Pure.writeSlice (bs.take n) off patch = (AtomSep.Pure.writeSlice bs off patch).take n := by
  rw [AtomSep.Solvers.writeSlice_eq_append, AtomSep.Solvers.writeSlice_eq_append,
    List.take_append, List.take_append, List.take_take, List.take_take,
    show min off n = off by omega, show min n off = off by omega,
    show (bs.take off).length = off by simp; omega,
    List.take_of_length_le (by omega : patch.length ≤ n - off), List.drop_take, Nat.sub_add_eq]

/-- Split `bs` at 5 sorted disjoint regions `(o1,l1), ..., (o5,l5)` inside `ptsTo ab0 .full bs`,
    focusing all 5 slices, and returning a rejoining identity for updating regions 4 & 5. -/
private theorem funcm_call_keccak2_call1_slice
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {ab0 : BitVec 64} {bs msg0 msg1 : List (BitVec 8)} {k : List Val → FuncM α}
    (hAb : ab0.toNat + 16896 ≤ 2 ^ 64) (hLen : bs.length = 16896)
    (hM0Len : msg0.length = 33) (hM1Len : msg1.length = 33)
    (hDesc : AtomSep.Pure.readSlice bs 4304 32 =
      leBytes64 (ab0 + 15552#64) ++ leBytes64 33#64 ++ leBytes64 (ab0 + 15585#64) ++ leBytes64 33#64)
    (hM0 : AtomSep.Pure.readSlice bs 15552 33 = msg0)
    (hM1 : AtomSep.Pure.readSlice bs 15585 33 = msg1)
    (hKeccak : Encaps1Keccak136_1fOk envCtx)
    (hCont : ∀ rv : Val,
      (ptsTo ab0 .full (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice bs 16240 (shake256List 128 msg0)) 16560 (shake256List 128 msg1)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo ab0 .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 7 2 [.int .w64 (ab0 + 4304#64), .int .w64 (ab0 + 16240#64), .int .w64 128#64,
                    .int .w64 (ab0 + 16560#64), .int .w64 128#64] k) := by
  let o0 := AtomSep.Pure.readSlice bs 16240 128
  let o1 := AtomSep.Pure.readSlice bs 16560 128
  have hO0Len : o0.length = 128 := by simp [o0, AtomSep.Pure.readSlice, hLen]
  have hO1Len : o1.length = 128 := by simp [o1, AtomSep.Pure.readSlice, hLen]
  rcases hKeccak .full .full (ab0 + 15552#64) (ab0 + 15585#64) msg0 msg1 o0 o1
    hM0Len hM1Len hO0Len hO1Len
    (bitvec_add_toNat_le ab0 15552 33 (by omega))
    (bitvec_add_toNat_le ab0 15585 33 (by omega)) with ⟨spec, hCall, hPre, hPost⟩
  -- Split bs at 16560 (for o1), then 16240 (for o0), then 15585 (for m1), 15552 (for m0), 4304 (for desc)
  have hS5 := ptsTo_split3 (base := ab0) (bs := bs) (off := 16560) (len := 128) (by omega) (by omega)
  have hS4 := ptsTo_split3 (base := ab0) (bs := bs.take 16560) (off := 16240) (len := 128) (by simp [hLen]) (by simp [hLen])
  have hS3 := ptsTo_split3 (base := ab0) (bs := bs.take 16240) (off := 15585) (len := 33) (by simp [hLen]) (by simp [hLen])
  have hS2 := ptsTo_split3 (base := ab0) (bs := bs.take 15585) (off := 15552) (len := 33) (by simp [hLen]) (by simp [hLen])
  have hS1 := ptsTo_split3 (base := ab0) (bs := bs.take 15552) (off := 4304) (len := 32) (by simp [hLen]) (by simp [hLen])
  have hT4 : (bs.take 16560).take 16240 = bs.take 16240 := by rw [List.take_take]; rfl
  have hT3 : (bs.take 16240).take 15585 = bs.take 15585 := by rw [List.take_take]; rfl
  have hT2 : (bs.take 15585).take 15552 = bs.take 15552 := by rw [List.take_take]; rfl
  have hR4 : AtomSep.Pure.readSlice (bs.take 16560) 16240 128 = o0 := by
    simp [o0, AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  have hR3 : AtomSep.Pure.readSlice (bs.take 16240) 15585 33 = msg1 := by
    rw [← hM1]; simp [AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  have hR2 : AtomSep.Pure.readSlice (bs.take 15585) 15552 33 = msg0 := by
    rw [← hM0]; simp [AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  have hR1 : AtomSep.Pure.readSlice (bs.take 15552) 4304 32 =
      leBytes64 (ab0 + 15552#64) ++ leBytes64 33#64 ++ leBytes64 (ab0 + 15585#64) ++ leBytes64 33#64 := by
    rw [← hDesc]; simp [AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  have hD2 : (bs.take 15585).drop (15552 + 33) = [] := by simp
  rw [hT4, hR4] at hS4; rw [hT3, hR3] at hS3; rw [hT2, hR2, hD2] at hS2; rw [hR1] at hS1
  let Frest : SepProp :=
    ptsTo ab0 .full ((bs.take 15552).take 4304) ∗
    ptsTo (ab0 + 4336#64) .full ((bs.take 15552).drop 4336) ∗
    ptsTo (ab0 + 15585#64) .full [] ∗
    ptsTo (ab0 + 15618#64) .full ((bs.take 16240).drop 15618) ∗
    ptsTo (ab0 + 16368#64) .full ((bs.take 16560).drop 16368) ∗
    ptsTo (ab0 + 16688#64) .full (bs.drop 16688) ∗ F
  refine arm64WpFuncM_call spec hCall (F := Frest) ?_ fun rets => ?_
  · rw [hS5, hS4, hS3, hS2, hS1]
    exact AtomSep.Entails.trans (by dsimp only [Frest]; sep_perm)
      (AtomSep.sepConj_mono (hPre (ab0 + 4304#64) (ab0 + 16240#64) (ab0 + 16560#64)
        (bitvec_add_toNat_le ab0 4304 32 (by omega))
        (bitvec_add_toNat_le ab0 16240 128 (by omega))
        (bitvec_add_toNat_le ab0 16560 128 (by omega))) (AtomSep.Entails.refl Frest))
  · refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.Entails.refl Frest) (hPost (ab0 + 4304#64) (ab0 + 16240#64) (ab0 + 16560#64) rets)) ?_
    refine AtomSep.Entails.trans (by sep_perm) (sep_elim_pure_end (φ := ∃ rv, rets = [rv]) (R := Frest) (P :=
      ptsTo (ab0 + 4304#64) .full (leBytes64 (ab0 + 15552#64) ++ leBytes64 33#64 ++ leBytes64 (ab0 + 15585#64) ++ leBytes64 33#64) ∗
      ptsTo (ab0 + 15552#64) .full msg0 ∗ ptsTo (ab0 + 15585#64) .full msg1 ∗
      ptsTo (ab0 + 16240#64) .full (shake256List 128 msg0) ∗ ptsTo (ab0 + 16560#64) .full (shake256List 128 msg1)) fun hR => ?_)
    rcases hR with ⟨rv, rfl⟩
    let p0 := shake256List 128 msg0
    let p1 := shake256List 128 msg1
    have hP0Len : p0.length = 128 := shake256List_length 128 msg0
    have hP1Len : p1.length = 128 := shake256List_length 128 msg1
    let bs1 := AtomSep.Pure.writeSlice bs 16240 p0
    have hBs1Len : bs1.length = 16896 := (AtomSep.Pure.writeSlice_length (by omega)).trans hLen
    have hJ4 := ptsTo_join_writeSlice (base := ab0) (bs := bs.take 16560) (patch := p0) (off := 16240)
      (by simp [hLen, hP0Len]) (by simp [hLen])
    have hJ4Eq : AtomSep.Pure.writeSlice (bs.take 16560) 16240 p0 = bs1.take 16560 :=
      writeSlice_take_comm (by omega) (by omega)
    rw [hP0Len, hJ4Eq] at hJ4
    have hJ5 := ptsTo_join_writeSlice (base := ab0) (bs := bs1) (patch := p1) (off := 16560)
      (by omega) (by omega)
    have hBs1Drop : bs1.drop 16688 = bs.drop 16688 := by
      dsimp only [bs1]
      rw [AtomSep.Solvers.writeSlice_eq_append, ← List.append_assoc, List.drop_append,
        List.drop_eq_nil_of_le (by simp [hLen, hP0Len]), List.nil_append, List.drop_drop]
      congr 1; simp [hLen, hP0Len]
    rw [hP1Len, hBs1Drop] at hJ5
    refine AtomSep.Entails.trans (by
      dsimp only [Frest]
      rw [← hJ5, ← hJ4, hT4, hS3, hS2, hS1]; sep_perm) (hCont rv)

/-- Generic aliased Keccak2 call wrapper for 4 strictly increasing disjoint slices
    `(a0,l0) < (a1,l1) < (a2,l2) < (a3,l3)` inside `bs` (`16896` B), used for Calls 2 & 3. -/
private theorem funcm_call_keccak2_call2_slice
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {ab0 : BitVec 64} {bs msg : List (BitVec 8)} {k : List Val → FuncM α}
    (hAb : ab0.toNat + 16896 ≤ 2 ^ 64) (hLen : bs.length = 16896) (hMLen : msg.length = 33)
    (hDesc : AtomSep.Pure.readSlice bs 2224 32 =
      leBytes64 (ab0 + 15618#64) ++ leBytes64 33#64 ++ leBytes64 (ab0 + 15618#64) ++ leBytes64 33#64)
    (hMsg : AtomSep.Pure.readSlice bs 15618 33 = msg)
    (hKeccak : Encaps1Keccak136_1fOk envCtx)
    (hCont : ∀ rv : Val,
      (ptsTo ab0 .full (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice bs 4304 (shake256List 128 msg)) 15712 (shake256List 128 msg)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo ab0 .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 7 2 [.int .w64 (ab0 + 2224#64), .int .w64 (ab0 + 15712#64), .int .w64 128#64,
                    .int .w64 (ab0 + 4304#64), .int .w64 128#64] k) := by
  let o0 := AtomSep.Pure.readSlice bs 15712 128
  let o1 := AtomSep.Pure.readSlice bs 4304 128
  have hO0Len : o0.length = 128 := by simp [o0, AtomSep.Pure.readSlice, hLen]
  have hO1Len : o1.length = 128 := by simp [o1, AtomSep.Pure.readSlice, hLen]
  rcases hKeccak (.own Qp.full.div2) (.own Qp.full.div2) (ab0 + 15618#64) (ab0 + 15618#64) msg msg o0 o1
    hMLen hMLen hO0Len hO1Len
    (bitvec_add_toNat_le ab0 15618 33 (by omega))
    (bitvec_add_toNat_le ab0 15618 33 (by omega)) with ⟨spec, hCall, hPre, hPost⟩
  -- Sorted order: desc=2224 (32B), o1=4304 (128B), msg=15618 (33B), o0=15712 (128B)
  have hS4 := ptsTo_split3 (base := ab0) (bs := bs) (off := 15712) (len := 128) (by omega) (by omega)
  have hS3 := ptsTo_split3 (base := ab0) (bs := bs.take 15712) (off := 15618) (len := 33) (by simp [hLen]) (by simp [hLen])
  have hS2 := ptsTo_split3 (base := ab0) (bs := bs.take 15618) (off := 4304) (len := 128) (by simp [hLen]) (by simp [hLen])
  have hS1 := ptsTo_split3 (base := ab0) (bs := bs.take 4304) (off := 2224) (len := 32) (by simp [hLen]) (by simp [hLen])
  have hT3 : (bs.take 15712).take 15618 = bs.take 15618 := by rw [List.take_take]; rfl
  have hT2 : (bs.take 15618).take 4304 = bs.take 4304 := by rw [List.take_take]; rfl
  have hR3 : AtomSep.Pure.readSlice (bs.take 15712) 15618 33 = msg := by
    rw [← hMsg]; simp [AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  have hR2 : AtomSep.Pure.readSlice (bs.take 15618) 4304 128 = o1 := by
    simp [o1, AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  have hR1 : AtomSep.Pure.readSlice (bs.take 4304) 2224 32 =
      leBytes64 (ab0 + 15618#64) ++ leBytes64 33#64 ++ leBytes64 (ab0 + 15618#64) ++ leBytes64 33#64 := by
    rw [← hDesc]; simp [AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  rw [hT3, hR3] at hS3; rw [hT2, hR2] at hS2; rw [hR1] at hS1
  have hHalve : ptsTo (ab0 + 15618#64) .full msg =
      (ptsTo (ab0 + 15618#64) (.own Qp.full.div2) msg ∗ ptsTo (ab0 + 15618#64) (.own Qp.full.div2) msg) :=
    AtomSep.ptsTo_halve (ab0 + 15618#64) Qp.full msg
  let Frest : SepProp :=
    ptsTo ab0 .full ((bs.take 4304).take 2224) ∗
    ptsTo (ab0 + 2256#64) .full ((bs.take 4304).drop 2256) ∗
    ptsTo (ab0 + 4432#64) .full ((bs.take 15618).drop 4432) ∗
    ptsTo (ab0 + 15651#64) .full ((bs.take 15712).drop 15651) ∗
    ptsTo (ab0 + 15840#64) .full (bs.drop 15840) ∗ F
  refine arm64WpFuncM_call spec hCall (F := Frest) ?_ fun rets => ?_
  · rw [hS4, hS3, hS2, hS1, hHalve]
    exact AtomSep.Entails.trans (by dsimp only [Frest]; sep_perm)
      (AtomSep.sepConj_mono (hPre (ab0 + 2224#64) (ab0 + 15712#64) (ab0 + 4304#64)
        (bitvec_add_toNat_le ab0 2224 32 (by omega))
        (bitvec_add_toNat_le ab0 15712 128 (by omega))
        (bitvec_add_toNat_le ab0 4304 128 (by omega))) (AtomSep.Entails.refl Frest))
  · refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.Entails.refl Frest) (hPost (ab0 + 2224#64) (ab0 + 15712#64) (ab0 + 4304#64) rets)) ?_
    refine AtomSep.Entails.trans (by sep_perm) (sep_elim_pure_end (φ := ∃ rv, rets = [rv]) (R := Frest) (P :=
      ptsTo (ab0 + 2224#64) .full (leBytes64 (ab0 + 15618#64) ++ leBytes64 33#64 ++ leBytes64 (ab0 + 15618#64) ++ leBytes64 33#64) ∗
      ptsTo (ab0 + 15618#64) (.own Qp.full.div2) msg ∗ ptsTo (ab0 + 15618#64) (.own Qp.full.div2) msg ∗
      ptsTo (ab0 + 15712#64) .full (shake256List 128 msg) ∗ ptsTo (ab0 + 4304#64) .full (shake256List 128 msg)) fun hR => ?_)
    rcases hR with ⟨rv, rfl⟩
    let p := shake256List 128 msg
    have hPLen : p.length = 128 := shake256List_length 128 msg
    let bs1 := AtomSep.Pure.writeSlice bs 4304 p
    have hBs1Len : bs1.length = 16896 := (AtomSep.Pure.writeSlice_length (by omega)).trans hLen
    have hJ2 := ptsTo_join_writeSlice (base := ab0) (bs := bs.take 15618) (patch := p) (off := 4304)
      (by simp [hLen, hPLen]) (by simp [hLen])
    have hJ2Eq : AtomSep.Pure.writeSlice (bs.take 15618) 4304 p = bs1.take 15618 :=
      writeSlice_take_comm (by omega) (by omega)
    rw [hPLen, hJ2Eq] at hJ2
    have hS3' := ptsTo_split3 (base := ab0) (bs := bs1.take 15712) (off := 15618) (len := 33) (by simp [hBs1Len]) (by simp [hBs1Len])
    have hT3' : (bs1.take 15712).take 15618 = bs1.take 15618 := by rw [List.take_take]; rfl
    have hR3' : AtomSep.Pure.readSlice (bs1.take 15712) 15618 33 = msg := by
      have h1 : AtomSep.Pure.readSlice (bs1.take 15712) 15618 33 = AtomSep.Pure.readSlice bs1 15618 33 := by
        simp [AtomSep.Pure.readSlice, List.drop_take, List.take_take]
      rw [h1, AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega), hMsg]
    have hD3' : (bs1.take 15712).drop 15651 = (bs.take 15712).drop 15651 := by
      have h1 : (bs1.take 15712).drop 15651 = AtomSep.Pure.readSlice bs1 15651 61 := by
        rw [List.drop_take]; rfl
      have h2 : (bs.take 15712).drop 15651 = AtomSep.Pure.readSlice bs 15651 61 := by
        rw [List.drop_take]; rfl
      rw [h1, h2, AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega)]
    rw [hT3', hR3', hD3'] at hS3'
    have hJ4 := ptsTo_join_writeSlice (base := ab0) (bs := bs1) (patch := p) (off := 15712) (by omega) (by omega)
    have hBs1Drop : bs1.drop 15840 = bs.drop 15840 := by
      dsimp only [bs1]
      rw [AtomSep.Solvers.writeSlice_eq_append, ← List.append_assoc, List.drop_append,
        List.drop_eq_nil_of_le (by simp [hLen, hPLen]), List.nil_append, List.drop_drop]
      congr 1; simp [hLen, hPLen]
    rw [hPLen, hBs1Drop] at hJ4
    refine AtomSep.Entails.trans (by
      dsimp only [Frest]
      rw [← hJ4, hS3', hHalve, ← hJ2, hT2, hS1]; sep_perm) (hCont rv)

private theorem funcm_call_keccak2_call3_slice
    {α : Type} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {onExit : ProcessOutcome → Prop} {Q : α → SepProp} {Qtail : List Val → SepProp}
    {F : SepProp} {ab0 : BitVec 64} {bs msg : List (BitVec 8)} {k : List Val → FuncM α}
    (hAb : ab0.toNat + 16896 ≤ 2 ^ 64) (hLen : bs.length = 16896) (hMLen : msg.length = 33)
    (hDesc : AtomSep.Pure.readSlice bs 15712 32 =
      leBytes64 (ab0 + 12432#64) ++ leBytes64 33#64 ++ leBytes64 (ab0 + 12432#64) ++ leBytes64 33#64)
    (hMsg : AtomSep.Pure.readSlice bs 12432 33 = msg)
    (hKeccak : Encaps1Keccak136_1fOk envCtx)
    (hCont : ∀ rv : Val,
      (ptsTo ab0 .full (AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice bs 2224 (shake256List 128 msg)) 4304 (shake256List 128 msg)) ∗ F) ⊢
        arm64WpFuncM envCtx cfg onExit Q Qtail (k [rv])) :
    (ptsTo ab0 .full bs ∗ F) ⊢
      arm64WpFuncM envCtx cfg onExit Q Qtail
        (.call 7 2 [.int .w64 (ab0 + 15712#64), .int .w64 (ab0 + 2224#64), .int .w64 128#64,
                    .int .w64 (ab0 + 4304#64), .int .w64 128#64] k) := by
  let o0 := AtomSep.Pure.readSlice bs 2224 128
  let o1 := AtomSep.Pure.readSlice bs 4304 128
  have hO0Len : o0.length = 128 := by simp [o0, AtomSep.Pure.readSlice, hLen]
  have hO1Len : o1.length = 128 := by simp [o1, AtomSep.Pure.readSlice, hLen]
  rcases hKeccak (.own Qp.full.div2) (.own Qp.full.div2) (ab0 + 12432#64) (ab0 + 12432#64) msg msg o0 o1
    hMLen hMLen hO0Len hO1Len
    (bitvec_add_toNat_le ab0 12432 33 (by omega))
    (bitvec_add_toNat_le ab0 12432 33 (by omega)) with ⟨spec, hCall, hPre, hPost⟩
  -- Sorted order: o0=2224 (128B), o1=4304 (128B), msg=12432 (33B), desc=15712 (32B)
  have hS4 := ptsTo_split3 (base := ab0) (bs := bs) (off := 15712) (len := 32) (by omega) (by omega)
  have hS3 := ptsTo_split3 (base := ab0) (bs := bs.take 15712) (off := 12432) (len := 33) (by simp [hLen]) (by simp [hLen])
  have hS2 := ptsTo_split3 (base := ab0) (bs := bs.take 12432) (off := 4304) (len := 128) (by simp [hLen]) (by simp [hLen])
  have hS1 := ptsTo_split3 (base := ab0) (bs := bs.take 4304) (off := 2224) (len := 128) (by simp [hLen]) (by simp [hLen])
  have hT3 : (bs.take 15712).take 12432 = bs.take 12432 := by rw [List.take_take]; rfl
  have hT2 : (bs.take 12432).take 4304 = bs.take 4304 := by rw [List.take_take]; rfl
  have hR3 : AtomSep.Pure.readSlice (bs.take 15712) 12432 33 = msg := by
    rw [← hMsg]; simp [AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  have hR2 : AtomSep.Pure.readSlice (bs.take 12432) 4304 128 = o1 := by
    simp [o1, AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  have hR1 : AtomSep.Pure.readSlice (bs.take 4304) 2224 128 = o0 := by
    simp [o0, AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  rw [hDesc] at hS4; rw [hT3, hR3] at hS3; rw [hT2, hR2] at hS2; rw [hR1] at hS1
  have hHalve : ptsTo (ab0 + 12432#64) .full msg =
      (ptsTo (ab0 + 12432#64) (.own Qp.full.div2) msg ∗ ptsTo (ab0 + 12432#64) (.own Qp.full.div2) msg) :=
    AtomSep.ptsTo_halve (ab0 + 12432#64) Qp.full msg
  let Frest : SepProp :=
    ptsTo ab0 .full ((bs.take 4304).take 2224) ∗
    ptsTo (ab0 + 2352#64) .full ((bs.take 4304).drop 2352) ∗
    ptsTo (ab0 + 4432#64) .full ((bs.take 12432).drop 4432) ∗
    ptsTo (ab0 + 12465#64) .full ((bs.take 15712).drop 12465) ∗
    ptsTo (ab0 + 15744#64) .full (bs.drop 15744) ∗ F
  refine arm64WpFuncM_call spec hCall (F := Frest) ?_ fun rets => ?_
  · rw [hS4, hS3, hS2, hS1, hHalve]
    exact AtomSep.Entails.trans (by dsimp only [Frest]; sep_perm)
      (AtomSep.sepConj_mono (hPre (ab0 + 15712#64) (ab0 + 2224#64) (ab0 + 4304#64)
        (bitvec_add_toNat_le ab0 15712 32 (by omega))
        (bitvec_add_toNat_le ab0 2224 128 (by omega))
        (bitvec_add_toNat_le ab0 4304 128 (by omega))) (AtomSep.Entails.refl Frest))
  · refine AtomSep.Entails.trans (AtomSep.sepConj_mono (AtomSep.Entails.refl Frest) (hPost (ab0 + 15712#64) (ab0 + 2224#64) (ab0 + 4304#64) rets)) ?_
    refine AtomSep.Entails.trans (by sep_perm) (sep_elim_pure_end (φ := ∃ rv, rets = [rv]) (R := Frest) (P :=
      ptsTo (ab0 + 15712#64) .full (leBytes64 (ab0 + 12432#64) ++ leBytes64 33#64 ++ leBytes64 (ab0 + 12432#64) ++ leBytes64 33#64) ∗
      ptsTo (ab0 + 12432#64) (.own Qp.full.div2) msg ∗ ptsTo (ab0 + 12432#64) (.own Qp.full.div2) msg ∗
      ptsTo (ab0 + 2224#64) .full (shake256List 128 msg) ∗ ptsTo (ab0 + 4304#64) .full (shake256List 128 msg)) fun hR => ?_)
    rcases hR with ⟨rv, rfl⟩
    let p := shake256List 128 msg
    have hPLen : p.length = 128 := shake256List_length 128 msg
    let bs1 := AtomSep.Pure.writeSlice bs 2224 p
    let bs2 := AtomSep.Pure.writeSlice bs1 4304 p
    have hBs1Len : bs1.length = 16896 := (AtomSep.Pure.writeSlice_length (by omega)).trans hLen
    have hBs2Len : bs2.length = 16896 := (AtomSep.Pure.writeSlice_length (by omega)).trans hBs1Len
    have hJ1 := ptsTo_join_writeSlice (base := ab0) (bs := bs.take 4304) (patch := p) (off := 2224)
      (by simp [hLen, hPLen]) (by simp [hLen])
    have hJ1Eq : AtomSep.Pure.writeSlice (bs.take 4304) 2224 p = bs1.take 4304 :=
      writeSlice_take_comm (by omega) (by omega)
    rw [hPLen, hJ1Eq] at hJ1
    have hJ2 := ptsTo_join_writeSlice (base := ab0) (bs := bs1.take 12432) (patch := p) (off := 4304)
      (by simp [hBs1Len, hPLen]) (by simp [hBs1Len])
    have hJ2Eq : AtomSep.Pure.writeSlice (bs1.take 12432) 4304 p = bs2.take 12432 :=
      writeSlice_take_comm (by omega) (by omega)
    have hT2' : (bs1.take 12432).take 4304 = bs1.take 4304 := by rw [List.take_take]; rfl
    have hD2' : (bs1.take 12432).drop 4432 = (bs.take 12432).drop 4432 := by
      have h1 : (bs1.take 12432).drop 4432 = AtomSep.Pure.readSlice bs1 4432 8000 := by rw [List.drop_take]; rfl
      have h2 : (bs.take 12432).drop 4432 = AtomSep.Pure.readSlice bs 4432 8000 := by rw [List.drop_take]; rfl
      rw [h1, h2, AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega)]
    rw [hPLen, hT2', hD2', hJ2Eq] at hJ2
    have hS3' := ptsTo_split3 (base := ab0) (bs := bs2.take 15712) (off := 12432) (len := 33) (by simp [hBs2Len]) (by simp [hBs2Len])
    have hT3' : (bs2.take 15712).take 12432 = bs2.take 12432 := by rw [List.take_take]; rfl
    have hR3' : AtomSep.Pure.readSlice (bs2.take 15712) 12432 33 = msg := by
      have h1 : AtomSep.Pure.readSlice (bs2.take 15712) 12432 33 = AtomSep.Pure.readSlice bs2 12432 33 := by
        simp [AtomSep.Pure.readSlice, List.drop_take, List.take_take]
      rw [h1, AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
        AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega), hMsg]
    have hD3' : (bs2.take 15712).drop 12465 = (bs.take 15712).drop 12465 := by
      have h1 : (bs2.take 15712).drop 12465 = AtomSep.Pure.readSlice bs2 12465 3247 := by rw [List.drop_take]; rfl
      have h2 : (bs.take 15712).drop 12465 = AtomSep.Pure.readSlice bs 12465 3247 := by rw [List.drop_take]; rfl
      rw [h1, h2, AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
        AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega)]
    rw [hT3', hR3', hD3'] at hS3'
    have hS4' := ptsTo_split3 (base := ab0) (bs := bs2) (off := 15712) (len := 32) (by omega) (by omega)
    have hR4' : AtomSep.Pure.readSlice bs2 15712 32 =
        leBytes64 (ab0 + 12432#64) ++ leBytes64 33#64 ++ leBytes64 (ab0 + 12432#64) ++ leBytes64 33#64 := by
      rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
        AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega), hDesc]
    have hD4' : bs2.drop 15744 = bs.drop 15744 := by
      have h1 : bs2.drop 15744 = AtomSep.Pure.readSlice bs2 15744 1152 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le (by simp [hBs2Len] : (bs2.drop 15744).length ≤ 1152)]
      have h2 : bs.drop 15744 = AtomSep.Pure.readSlice bs 15744 1152 := by
        simp [AtomSep.Pure.readSlice, List.take_of_length_le (by simp [hLen] : (bs.drop 15744).length ≤ 1152)]
      rw [h1, h2, AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
        AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega)]
    rw [hR4', hD4'] at hS4'
    refine AtomSep.Entails.trans (by
      dsimp only [Frest]
      rw [hS4', hS3', hHalve, ← hJ2, ← hJ1]; sep_perm) (hCont rv)

/-! ### Exact `stepLogOps` Certificates for `b173`, `b174..b175`, `b184..b185` -/

private def b173PostWrites (ab0 : BitVec 64) (r128 : Nat → BitVec 128) : List LogEntry := [
  (4304, 8, leBytes64 (ab0 + 15552#64)),
  (15712, 16, leBytes128 0#128), (15728, 16, leBytes128 0#128),
  (15744, 16, leBytes128 0#128), (15760, 16, leBytes128 0#128),
  (15776, 16, leBytes128 0#128), (15792, 16, leBytes128 0#128),
  (15808, 16, leBytes128 0#128), (15824, 16, leBytes128 0#128),
  (16560, 16, leBytes128 0#128), (16576, 16, leBytes128 0#128),
  (16592, 16, leBytes128 0#128), (16608, 16, leBytes128 0#128),
  (16624, 16, leBytes128 0#128), (16640, 16, leBytes128 0#128),
  (16656, 16, leBytes128 0#128), (16672, 16, leBytes128 0#128),
  (16240, 16, leBytes128 0#128), (16256, 16, leBytes128 0#128),
  (16272, 16, leBytes128 0#128), (16288, 16, leBytes128 0#128),
  (16304, 16, leBytes128 0#128), (16320, 16, leBytes128 0#128),
  (16336, 16, leBytes128 0#128), (16352, 16, leBytes128 0#128),
  (15568, 16, leBytes128 (r128 12448)), (15634, 16, leBytes128 (r128 12448)),
  (15601, 16, leBytes128 (r128 12448)), (15650, 1, [5#8]), (15617, 1, [4#8]),
  (15618, 16, leBytes128 (r128 12432)), (15585, 16, leBytes128 (r128 12432)),
  (15552, 16, leBytes128 (r128 12432)), (15584, 1, [3#8])
]

private def b174aWrites (ab0 : BitVec 64) : List LogEntry := [
  (4328, 8, leBytes64 33#64), (4320, 8, leBytes64 (ab0 + 15585#64)), (4312, 8, leBytes64 33#64)
]

private def b174bWrites (ab0 : BitVec 64) : List LogEntry := [
  (2248, 8, leBytes64 33#64), (2240, 8, leBytes64 (ab0 + 15618#64)),
  (2232, 8, leBytes64 33#64), (2224, 8, leBytes64 (ab0 + 15618#64))
]

private def b174cWrites (r128 : Nat → BitVec 128) : List LogEntry := [
  (2576, 16, leBytes128 (r128 15808)), (2480, 16, leBytes128 (r128 15712)),
  (2592, 16, leBytes128 (r128 15824)), (2512, 16, leBytes128 (r128 15744)),
  (2528, 16, leBytes128 (r128 15760)), (2496, 16, leBytes128 (r128 15728)),
  (2384, 16, leBytes128 (r128 16592)), (2400, 16, leBytes128 (r128 16608)),
  (2352, 16, leBytes128 (r128 16560)), (2368, 16, leBytes128 (r128 16576)),
  (2448, 16, leBytes128 (r128 16656)), (2464, 16, leBytes128 (r128 16672)),
  (2416, 16, leBytes128 (r128 16624)), (2432, 16, leBytes128 (r128 16640)),
  (2256, 16, leBytes128 (r128 16272)), (2272, 16, leBytes128 (r128 16288)),
  (2224, 16, leBytes128 (r128 16240)), (2240, 16, leBytes128 (r128 16256)),
  (2336, 16, leBytes128 (r128 16352)), (2320, 16, leBytes128 (r128 16336)),
  (2304, 16, leBytes128 (r128 16320)), (2288, 16, leBytes128 (r128 16304))
]

private def b175Writes (r128 : Nat → BitVec 128) : List LogEntry := [
  (2544, 16, leBytes128 (r128 15776)), (2560, 16, leBytes128 (r128 15792))
]

private def b184aWrites (ab0 : BitVec 64) : List LogEntry := [
  (15736, 8, leBytes64 33#64), (15728, 8, leBytes64 (ab0 + 12432#64)),
  (15720, 8, leBytes64 33#64), (15712, 8, leBytes64 (ab0 + 12432#64)),
  (2224, 16, leBytes128 0#128), (2240, 16, leBytes128 0#128),
  (2256, 16, leBytes128 0#128), (2272, 16, leBytes128 0#128),
  (2288, 16, leBytes128 0#128), (2304, 16, leBytes128 0#128),
  (2320, 16, leBytes128 0#128), (2336, 16, leBytes128 0#128),
  (12464, 1, [6#8])
]

private def b184bWrites (r128 : Nat → BitVec 128) : List LogEntry := [
  (4592, 16, leBytes128 0#128), (4608, 16, leBytes128 0#128),
  (4624, 16, leBytes128 0#128), (4640, 16, leBytes128 0#128),
  (4656, 16, leBytes128 0#128), (4672, 16, leBytes128 0#128),
  (4688, 16, leBytes128 0#128), (4704, 16, leBytes128 0#128),
  (4720, 16, leBytes128 0#128), (4736, 16, leBytes128 0#128),
  (4752, 16, leBytes128 0#128), (4768, 16, leBytes128 0#128),
  (4784, 16, leBytes128 0#128), (4800, 16, leBytes128 0#128),
  (15584, 16, leBytes128 (r128 2256)), (15600, 16, leBytes128 (r128 2272)),
  (15552, 16, leBytes128 (r128 2224)), (15568, 16, leBytes128 (r128 2240)),
  (15664, 16, leBytes128 (r128 2336)), (15648, 16, leBytes128 (r128 2320)),
  (15632, 16, leBytes128 (r128 2304)), (15616, 16, leBytes128 (r128 2288))
]

private def b185Writes : List LogEntry := [
  (4304, 16, leBytes128 0#128), (4320, 16, leBytes128 0#128),
  (4336, 16, leBytes128 0#128), (4352, 16, leBytes128 0#128),
  (4368, 16, leBytes128 0#128), (4384, 16, leBytes128 0#128),
  (4400, 16, leBytes128 0#128), (4416, 16, leBytes128 0#128),
  (4432, 16, leBytes128 0#128), (4448, 16, leBytes128 0#128),
  (4464, 16, leBytes128 0#128), (4480, 16, leBytes128 0#128),
  (4496, 16, leBytes128 0#128), (4512, 16, leBytes128 0#128),
  (4528, 16, leBytes128 0#128), (4544, 16, leBytes128 0#128),
  (4560, 16, leBytes128 0#128), (4576, 16, leBytes128 0#128)
]

private theorem step_b173_log (ab0 zetasPtr : BitVec 64) :
    match mlkemV5Encaps1_l1.blocks[173]? with
    | some blk =>
        (promoteBlock (keptAllocaPlan 16896) 173 blk).ops =
          (blk.ops.take 12).map .orig ++ (.orig (.call 1 1 [3, 7, 5])) :: (blk.ops.drop 13).map .orig ∧
        blk.term = .br 174 [59, 57, 45, 52, 39, 84, 25, 63, 28, 96, 30] ∧
        ∃ senv1,
          (∀ r128a, stepLogOps ab0 r128a (blk.ops.take 12) [.val (.int .w64 zetasPtr)] [] = some (senv1, [])) ∧
          ([3, 7, 5].map (symEnvGet senv1)) = [.ptr 0 0x36c0, .val (.int .w64 0#64), .val (.int .w64 1536#64)] ∧
          ∀ rv0 r128b, ∃ senv2,
            stepLogOps ab0 r128b (blk.ops.drop 13) (.val rv0 :: senv1) [] = some (senv2, b173PostWrites ab0 r128b) ∧
            ([59, 57, 45, 52, 39, 84, 25, 63, 28, 96, 30].map (symEnvGet senv2)) =
              [.ptr 0 4304, .ptr 0 16240, .val (.int .w64 128#64), .ptr 0 16560, .val (.int .w64 128#64),
               .ptr 0 14016, .ptr 0 4304, .val (.int .w64 33#64), .ptr 0 15618,
               .val (.int .w64 zetasPtr), .ptr 0 15585]
    | none => False :=
  ⟨rfl, rfl, _, fun _ => rfl, rfl, fun _ _ => ⟨_, rfl, rfl⟩⟩

private theorem step_b174_b175_log (ab0 zetasPtr : BitVec 64) :
    match mlkemV5Encaps1_l1.blocks[174]?, mlkemV5Encaps1_l1.blocks[175]? with
    | some blk174, some blk175 =>
        (promoteBlock (keptAllocaPlan 16896) 174 blk174).ops =
          (blk174.ops.take 6).map .orig ++ (.orig (.call 7 2 [13, 12, 11, 10, 9])) ::
            (((blk174.ops.drop 7).take 19).map .orig ++ (.orig (.call 7 2 [12, 10, 6, 8, 4])) ::
              (blk174.ops.drop 27).map .orig) ∧
        (promoteBlock (keptAllocaPlan 16896) 175 blk175).ops = blk175.ops.map .orig ++ [] ∧
        blk174.term = .br 175 [99, 98, 2, 67, 95, 62, 63] ∧
        blk175.term = .br 176 [8, 7, 5, 4, 3] ∧
        let args174 : List SymVal :=
          [.ptr 0 4304, .ptr 0 16240, .val (.int .w64 128#64), .ptr 0 16560, .val (.int .w64 128#64),
           .ptr 0 14016, .ptr 0 4304, .val (.int .w64 33#64), .ptr 0 15618,
           .val (.int .w64 zetasPtr), .ptr 0 15585]
        ∃ senv1,
          (∀ r128a, stepLogOps ab0 r128a (blk174.ops.take 6) args174.reverse [] = some (senv1, b174aWrites ab0)) ∧
          ([13, 12, 11, 10, 9].map (symEnvGet senv1)) =
            [.ptr 0 4304, .ptr 0 16240, .val (.int .w64 128#64), .ptr 0 16560, .val (.int .w64 128#64)] ∧
          ∀ rv1, ∃ senv2,
            (∀ r128b, stepLogOps ab0 r128b ((blk174.ops.drop 7).take 19) (.val rv1 :: senv1) [] = some (senv2, b174bWrites ab0)) ∧
            ([12, 10, 6, 8, 4].map (symEnvGet senv2)) =
              [.ptr 0 2224, .ptr 0 15712, .val (.int .w64 128#64), .ptr 0 4304, .val (.int .w64 128#64)] ∧
            ∀ rv2 r128c, ∃ senv3 senv4,
              stepLogOps ab0 r128c (blk174.ops.drop 27) (.val rv2 :: senv2) [] = some (senv3, b174cWrites r128c) ∧
              ([99, 98, 2, 67, 95, 62, 63].map (symEnvGet senv3)) =
                [.ptr 0 14016, .ptr 0 4304, .val (.v128 (r128c 15792)), .val (.int .w64 0#64),
                 .val (.int .w64 zetasPtr), .ptr 0 2224, .val (.v128 (r128c 15776))] ∧
              (∀ r128d, stepLogOps ab0 r128d blk175.ops
                ([.ptr 0 14016, .ptr 0 4304, .val (.v128 (r128c 15792)), .val (.int .w64 0#64),
                  .val (.int .w64 zetasPtr), .ptr 0 2224, .val (.v128 (r128c 15776))] : List SymVal).reverse [] =
                some (senv4, b175Writes r128c)) ∧
              ([8, 7, 5, 4, 3].map (symEnvGet senv4)) =
                [.ptr 0 14016, .ptr 0 4304, .val (.int .w64 0#64), .val (.int .w64 zetasPtr), .ptr 0 2224]
    | _, _ => False :=
  ⟨rfl, rfl, rfl, rfl, _, fun _ => rfl, rfl,
    fun _ => ⟨_, fun _ => rfl, rfl,
      fun _ _ => ⟨_, _, rfl, rfl, fun _ => rfl, rfl⟩⟩⟩

private theorem step_b184_b185_log (ab0 zetasPtr : BitVec 64) :
    match mlkemV5Encaps1_l1.blocks[184]?, mlkemV5Encaps1_l1.blocks[185]? with
    | some blk184, some blk185 =>
        (promoteBlock (keptAllocaPlan 16896) 184 blk184).ops =
          (blk184.ops.take 53).map .orig ++ (.orig (.call 7 2 [22, 21, 17, 19, 15])) :: (blk184.ops.drop 54).map .orig ∧
        (promoteBlock (keptAllocaPlan 16896) 185 blk185).ops = blk185.ops.map .orig ++ [] ∧
        blk184.term = .br 185 [56, 15, 35, 86, 33] ∧
        blk185.term = .br 186 [22, 20, 19, 18] ∧
        ∃ senv1,
          (∀ r128a, stepLogOps ab0 r128a (blk184.ops.take 53) [.val (.int .w64 zetasPtr)] [] = some (senv1, b184aWrites ab0)) ∧
          ([22, 21, 17, 19, 15].map (symEnvGet senv1)) =
            [.ptr 0 15712, .ptr 0 2224, .val (.int .w64 128#64), .ptr 0 4304, .val (.int .w64 128#64)] ∧
          ∀ rv3 r128b, ∃ senv2 senv3,
            stepLogOps ab0 r128b (blk184.ops.drop 54) (.val rv3 :: senv1) [] = some (senv2, b184bWrites r128b) ∧
            ([56, 15, 35, 86, 33].map (symEnvGet senv2)) =
              [.ptr 0 4304, .val (.v128 0#128), .val (.int .w64 0#64), .val (.int .w64 zetasPtr), .ptr 0 15552] ∧
            (∀ r128c, stepLogOps ab0 r128c blk185.ops
              ([.ptr 0 4304, .val (.v128 0#128), .val (.int .w64 0#64), .val (.int .w64 zetasPtr), .ptr 0 15552] : List SymVal).reverse [] =
              some (senv3, b185Writes)) ∧
            ([22, 20, 19, 18].map (symEnvGet senv3)) =
              [.ptr 0 4304, .val (.int .w64 0#64), .val (.int .w64 zetasPtr), .ptr 0 15552]
    | _, _ => False :=
  ⟨rfl, rfl, rfl, rfl, _, fun _ => rfl, rfl,
    fun _ _ => ⟨_, _, rfl, rfl, fun _ => rfl, rfl⟩⟩

private theorem readSlice_split_append (bs : List (BitVec 8)) (off n m : Nat) :
    AtomSep.Pure.readSlice bs off (n + m) =
      AtomSep.Pure.readSlice bs off n ++ AtomSep.Pure.readSlice bs (off + n) m := by
  simp only [AtomSep.Pure.readSlice, ← List.drop_drop, List.take_add]

private theorem slice128_chunk16_eq (bs : List (BitVec 8)) (off k : Nat) (hk : k < 8) :
    (((bs.drop off).take 128).drop (16 * k)).take 16 = AtomSep.Pure.readSlice bs (off + 16 * k) 16 := by
  simp only [AtomSep.Pure.readSlice, List.drop_take, List.drop_drop, List.take_take]
  rw [show min 16 (128 - 16 * k) = 16 by omega]

private theorem coins_eq_leBytes128_pair {bs coins : List (BitVec 8)}
    (hLen : bs.length = 16896)
    (hCoins : (bs.drop 12432).take 32 = coins) :
    leBytes128 (word128OfBytesLE bs 12432) ++ leBytes128 (word128OfBytesLE bs 12448) = coins := by
  have h1 : leBytes128 (word128OfBytesLE bs 12432) = (bs.drop 12432).take 16 := by
    rw [← encodeLE_w128_eq, ← slice16_word128 (by omega)]
  have h2 : leBytes128 (word128OfBytesLE bs 12448) = (bs.drop 12448).take 16 := by
    rw [← encodeLE_w128_eq, ← slice16_word128 (by omega)]
  rw [h1, h2]
  have h3 := readSlice_split_append bs 12432 16 16
  simpa [AtomSep.Pure.readSlice, hCoins] using h3.symm

/-- Stage A (`b173..b175` → `b176`): zero `e1[0..2]`, compute `prf3, prf4, prf5` via `2× keccak2`,
    and stage `prf3 ‖ prf4 ‖ prf5` into `ab 0 + [0x8b0..0xa30)`. -/
private theorem phase4_b173_to_b176_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {zetasPtr : BitVec 64} {stack coins : List (BitVec 8)}
    (hAb : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hMemset : Encaps1Memset1536Ok envCtx)
    (hKeccak : Encaps1Keccak136_1fOk envCtx)
    (hStackLen : stack.length = 16896)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 0x3090).take 32 = coins)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      (∀ i : Fin 3, (stack'.drop (0x8b0 + 128 * i.val)).take 128 =
        shake256List 128 (coins ++ [BitVec.ofNat 8 (3 + i.val)])) →
      stack'.take 0x5c0 = stack.take 0x5c0 →
      (stack'.drop 0x750).take 352 = (stack.drop 0x750).take 352 →
      (stack'.drop 0xa30).take 0x6a0 = (stack.drop 0xa30).take 0x6a0 →
      (stack'.drop 0x12d0).take 0x1de0 = (stack.drop 0x12d0).take 0x1de0 →
      (stack'.drop 0x30b1).take 0x60f = (stack.drop 0x30b1).take 0x60f →
      stack'.drop 0x4130 = stack.drop 0x4130 →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 176
          [.int .w64 (ab 0 + 0x36c0#64), .int .w64 (ab 0 + 0x10d0#64),
           .int .w64 0#64, .int .w64 zetasPtr, .int .w64 (ab 0 + 0x8b0#64)] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 173 [.int .w64 zetasPtr] [] := by
  -- Step b173
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step encaps1V5_keptPlan_valid)
  cases hBlk173 : mlkemV5Encaps1_l1.blocks[173]? with
  | none =>
      have hF := step_b173_log (ab 0) zetasPtr
      rw [hBlk173] at hF; exact False.elim hF
  | some blk173 =>
      rw [evalPromotedBlockStep_of_eq (hBlk := hBlk173)]
      have h173 := step_b173_log (ab 0) zetasPtr
      rw [hBlk173] at h173
      rcases h173 with ⟨hOps173, hTerm173, senv1, hPre173All, hCall0Args, hPost173All⟩
      have hPre173 := hPre173All (fun off => word128OfBytesLE stack off)
      rw [hOps173]
      refine arm64WpFuncM_of_stepLogOps_nil hStackLen (blk173.ops.take 12) [.val (.int .w64 zetasPtr)] senv1 [] hPre173 ?_
      dsimp only [applyWritesRev, evalPromotedOps]
      rw [MlKemV5BufSim.envGetList_map_symVal, hCall0Args]
      simp only [List.map, SymVal.eval]
      refine funcm_call_memset_1536_slice hAb hStackLen hMemset fun rv0 => ?_
      set s1 := AtomSep.Pure.writeSlice stack 0x36c0 (List.replicate 1536 0#8)
      have hS1Len : s1.length = 16896 := by
        dsimp only [s1]; rw [AtomSep.Pure.writeSlice_length (by rw [List.length_replicate]; omega), hStackLen]
      rcases hPost173All rv0 (fun off => word128OfBytesLE s1 off) with ⟨senv2, hPost173, hArgs174⟩
      have h173PostOk := logLensOk_of_stepLogOps (ab 0) (fun off => word128OfBytesLE s1 off)
        (blk173.ops.drop 13) (.val rv0 :: senv1) senv2 [] _ hPost173 rfl (fun _ h => nomatch h)
      have hAppendNil : (blk173.ops.drop 13).map PromotedOp.orig = (blk173.ops.drop 13).map PromotedOp.orig ++ [] := by simp
      rw [hAppendNil]
      refine arm64WpFuncM_of_stepLogOps_nil hS1Len (blk173.ops.drop 13) (.val rv0 :: senv1) senv2 _ hPost173 ?_
      dsimp only [evalPromotedOps]
      rw [hTerm173]; dsimp only [evalPromotedTerm]
      rw [MlKemV5BufSim.envGetList_map_symVal, hArgs174, arm64WpFuncM_ret]
      set s2 := applyWritesRev s1 (b173PostWrites (ab 0) (fun off => word128OfBytesLE s1 off))
      have hS2Len : s2.length = 16896 := applyWritesRev_length hS1Len h173PostOk.1 h173PostOk.2
      -- Step b174..b175
      refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step encaps1V5_keptPlan_valid)
      cases hBlk174 : mlkemV5Encaps1_l1.blocks[174]? with
      | none =>
          have hF := step_b174_b175_log (ab 0) zetasPtr
          rw [hBlk174] at hF; exact False.elim hF
      | some blk174 =>
      cases hBlk175 : mlkemV5Encaps1_l1.blocks[175]? with
      | none =>
          have hF := step_b174_b175_log (ab 0) zetasPtr
          rw [hBlk174, hBlk175] at hF; exact False.elim hF
      | some blk175 =>
      rw [evalPromotedBlockStep_of_eq (hBlk := hBlk174)]
      have h174 := step_b174_b175_log (ab 0) zetasPtr
      rw [hBlk174, hBlk175] at h174
      rcases h174 with ⟨hOps174, hOps175, hTerm174, hTerm175, sv1, h174aAll, hC1Args, h174bCont⟩
      have h174a := h174aAll (fun off => word128OfBytesLE s2 off)
      rw [hOps174]
      have h174aOk := logLensOk_of_stepLogOps (ab 0) (fun off => word128OfBytesLE s2 off)
        (blk174.ops.take 6) _ sv1 [] _ h174a rfl (fun _ h => nomatch h)
      rw [← List.map_reverse]
      refine arm64WpFuncM_of_stepLogOps_nil hS2Len (blk174.ops.take 6) _ sv1 _ h174a ?_
      dsimp only [evalPromotedOps]
      rw [MlKemV5BufSim.envGetList_map_symVal, hC1Args]
      simp only [List.map, SymVal.eval]
      set s3 := applyWritesRev s2 (b174aWrites (ab 0))
      have hS3Len : s3.length = 16896 := applyWritesRev_length hS2Len h174aOk.1 h174aOk.2
      have hCoinsS1 : (s1.drop 12432).take 32 = coins := by
        dsimp only [s1]
        have hD := AtomSep.Pure.readSlice_writeSlice_disjoint (bs := stack) (wOff := 0x36c0)
          (patch := List.replicate 1536 0#8) (rOff := 12432) (rLen := 32)
          (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
        simpa [AtomSep.Pure.readSlice, hCoins] using hD
      have hCoinsPair := coins_eq_leBytes128_pair hS1Len hCoinsS1
      have hDesc1 : AtomSep.Pure.readSlice s3 4304 32 =
          leBytes64 (ab 0 + 15552#64) ++ leBytes64 33#64 ++ leBytes64 (ab 0 + 15585#64) ++ leBytes64 33#64 := by
        have hSp : AtomSep.Pure.readSlice s3 4304 32 =
            AtomSep.Pure.readSlice s3 4304 8 ++ AtomSep.Pure.readSlice s3 4312 8 ++
            AtomSep.Pure.readSlice s3 4320 8 ++ AtomSep.Pure.readSlice s3 4328 8 := by
          rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by decide, readSlice_split_append, readSlice_split_append,
            readSlice_split_append, List.append_assoc, List.append_assoc]
        rw [hSp]
        have h0 : AtomSep.Pure.readSlice s3 4304 8 = leBytes64 (ab 0 + 15552#64) := by
          rw [applyWritesRev_disjoint hS2Len h174aOk.1 h174aOk.2 rfl]
          exact applyWritesRev_lookup hS1Len h173PostOk.1 h173PostOk.2 rfl
        have h1 : AtomSep.Pure.readSlice s3 4312 8 = leBytes64 33#64 :=
          applyWritesRev_lookup hS2Len h174aOk.1 h174aOk.2 rfl
        have h2 : AtomSep.Pure.readSlice s3 4320 8 = leBytes64 (ab 0 + 15585#64) :=
          applyWritesRev_lookup hS2Len h174aOk.1 h174aOk.2 rfl
        have h3 : AtomSep.Pure.readSlice s3 4328 8 = leBytes64 33#64 :=
          applyWritesRev_lookup hS2Len h174aOk.1 h174aOk.2 rfl
        rw [h0, h1, h2, h3]
      have hMsg3 : AtomSep.Pure.readSlice s3 15552 33 = coins ++ [3#8] := by
        rw [applyWritesRev_disjoint hS2Len h174aOk.1 h174aOk.2 rfl,
          show (33 : Nat) = 16 + (16 + 1) by decide, readSlice_split_append, readSlice_split_append, ← List.append_assoc,
          applyWritesRev_lookup hS1Len h173PostOk.1 h173PostOk.2 (rOff := 15552) (rLen := 16) rfl,
          applyWritesRev_lookup hS1Len h173PostOk.1 h173PostOk.2 (rOff := 15568) (rLen := 16) rfl,
          applyWritesRev_lookup hS1Len h173PostOk.1 h173PostOk.2 (rOff := 15584) (rLen := 1) rfl, hCoinsPair]
      have hMsg4 : AtomSep.Pure.readSlice s3 15585 33 = coins ++ [4#8] := by
        rw [applyWritesRev_disjoint hS2Len h174aOk.1 h174aOk.2 rfl,
          show (33 : Nat) = 16 + (16 + 1) by decide, readSlice_split_append, readSlice_split_append, ← List.append_assoc,
          applyWritesRev_lookup hS1Len h173PostOk.1 h173PostOk.2 (rOff := 15585) (rLen := 16) rfl,
          applyWritesRev_lookup hS1Len h173PostOk.1 h173PostOk.2 (rOff := 15601) (rLen := 16) rfl,
          applyWritesRev_lookup hS1Len h173PostOk.1 h173PostOk.2 (rOff := 15617) (rLen := 1) rfl, hCoinsPair]
      have hMsg5_s3 : AtomSep.Pure.readSlice s3 15618 33 = coins ++ [5#8] := by
        rw [applyWritesRev_disjoint hS2Len h174aOk.1 h174aOk.2 rfl,
          show (33 : Nat) = 16 + (16 + 1) by decide, readSlice_split_append, readSlice_split_append, ← List.append_assoc,
          applyWritesRev_lookup hS1Len h173PostOk.1 h173PostOk.2 (rOff := 15618) (rLen := 16) rfl,
          applyWritesRev_lookup hS1Len h173PostOk.1 h173PostOk.2 (rOff := 15634) (rLen := 16) rfl,
          applyWritesRev_lookup hS1Len h173PostOk.1 h173PostOk.2 (rOff := 15650) (rLen := 1) rfl, hCoinsPair]
      -- Call 1: keccak2(msg3, msg4) -> prf3 @ 16240, prf4 @ 16560
      refine funcm_call_keccak2_call1_slice hAb hS3Len (by simp [hCoinsLen]) (by simp [hCoinsLen])
        hDesc1 hMsg3 hMsg4 hKeccak fun rv1 => ?_
      let prf3 := shake256List 128 (coins ++ [3#8])
      let prf4 := shake256List 128 (coins ++ [4#8])
      let prf5 := shake256List 128 (coins ++ [5#8])
      have hP3Len : prf3.length = 128 := shake256List_length 128 _
      have hP4Len : prf4.length = 128 := shake256List_length 128 _
      have hP5Len : prf5.length = 128 := shake256List_length 128 _
      set s4 := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice s3 16240 prf3) 16560 prf4
      have hS4aLen : (AtomSep.Pure.writeSlice s3 16240 prf3).length = 16896 :=
        (AtomSep.Pure.writeSlice_length (by omega)).trans hS3Len
      have hS4Len : s4.length = 16896 := (AtomSep.Pure.writeSlice_length (by omega)).trans hS4aLen
      -- b174 ops 7..25
      rcases h174bCont rv1 with ⟨sv2, h174bAll, hC2Args, h174cCont⟩
      have h174b := h174bAll (fun off => word128OfBytesLE s4 off)
      have h174bOk := logLensOk_of_stepLogOps (ab 0) (fun off => word128OfBytesLE s4 off)
        ((blk174.ops.drop 7).take 19) (.val rv1 :: sv1) sv2 [] _ h174b rfl (fun _ h => nomatch h)
      refine arm64WpFuncM_of_stepLogOps_nil hS4Len ((blk174.ops.drop 7).take 19) (.val rv1 :: sv1) sv2 _ h174b ?_
      dsimp only [evalPromotedOps]
      rw [MlKemV5BufSim.envGetList_map_symVal, hC2Args]
      simp only [List.map, SymVal.eval]
      set s5 := applyWritesRev s4 (b174bWrites (ab 0))
      have hS5Len : s5.length = 16896 := applyWritesRev_length hS4Len h174bOk.1 h174bOk.2
      have hDesc2 : AtomSep.Pure.readSlice s5 2224 32 =
          leBytes64 (ab 0 + 15618#64) ++ leBytes64 33#64 ++ leBytes64 (ab 0 + 15618#64) ++ leBytes64 33#64 := by
        rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by decide, readSlice_split_append, readSlice_split_append,
          readSlice_split_append,
          applyWritesRev_lookup hS4Len h174bOk.1 h174bOk.2 (rOff := 2224) (rLen := 8) rfl,
          applyWritesRev_lookup hS4Len h174bOk.1 h174bOk.2 (rOff := 2232) (rLen := 8) rfl,
          applyWritesRev_lookup hS4Len h174bOk.1 h174bOk.2 (rOff := 2240) (rLen := 8) rfl,
          applyWritesRev_lookup hS4Len h174bOk.1 h174bOk.2 (rOff := 2248) (rLen := 8) rfl,
          List.append_assoc, List.append_assoc]
      have hMsg5 : AtomSep.Pure.readSlice s5 15618 33 = coins ++ [5#8] := by
        rw [applyWritesRev_disjoint hS4Len h174bOk.1 h174bOk.2 rfl]
        dsimp only [s4]
        rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
          AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega), hMsg5_s3]
      -- Call 2: keccak2(msg5, msg5) -> prf5 @ 15712
      refine funcm_call_keccak2_call2_slice hAb hS5Len (by simp [hCoinsLen]) hDesc2 hMsg5 hKeccak fun rv2 => ?_
      set s6 := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice s5 4304 prf5) 15712 prf5
      have hS6aLen : (AtomSep.Pure.writeSlice s5 4304 prf5).length = 16896 :=
        (AtomSep.Pure.writeSlice_length (by omega)).trans hS5Len
      have hS6Len : s6.length = 16896 := (AtomSep.Pure.writeSlice_length (by omega)).trans hS6aLen
      -- b174 ops 27..122 + b175
      rcases h174cCont rv2 (fun off => word128OfBytesLE s6 off) with ⟨sv3, sv4, h174c, hArgs175, h175All, hArgs176⟩
      have h174cOk := logLensOk_of_stepLogOps (ab 0) (fun off => word128OfBytesLE s6 off)
        (blk174.ops.drop 27) (.val rv2 :: sv2) sv3 [] _ h174c rfl (fun _ h => nomatch h)
      have hAppendNil2 : (blk174.ops.drop 27).map PromotedOp.orig = (blk174.ops.drop 27).map PromotedOp.orig ++ [] := by simp
      rw [hAppendNil2]
      refine arm64WpFuncM_of_stepLogOps_nil hS6Len (blk174.ops.drop 27) (.val rv2 :: sv2) sv3 _ h174c ?_
      dsimp only [evalPromotedOps]
      rw [hTerm174]; dsimp only [evalPromotedTerm]
      rw [MlKemV5BufSim.envGetList_map_symVal, hArgs175, arm64WpFuncM_ret]
      set s7 := applyWritesRev s6 (b174cWrites (fun off => word128OfBytesLE s6 off))
      have hS7Len : s7.length = 16896 := applyWritesRev_length hS6Len h174cOk.1 h174cOk.2
      -- Step b175
      refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step encaps1V5_keptPlan_valid)
      rw [evalPromotedBlockStep_of_eq (hBlk := hBlk175), hOps175, ← List.map_reverse]
      have h175_s7 := h175All (fun off => word128OfBytesLE s7 off)
      have h175Ok := logLensOk_of_stepLogOps (ab 0) (fun off => word128OfBytesLE s7 off)
        blk175.ops _ sv4 [] _ h175_s7 rfl (fun _ h => nomatch h)
      refine arm64WpFuncM_of_stepLogOps_nil hS7Len blk175.ops _ sv4 _ h175_s7 ?_
      dsimp only [evalPromotedOps]
      rw [hTerm175]; dsimp only [evalPromotedTerm]
      rw [MlKemV5BufSim.envGetList_map_symVal, hArgs176, arm64WpFuncM_ret]
      simp only [List.map, SymVal.eval]
      set s8 := applyWritesRev s7 (b175Writes (fun off => word128OfBytesLE s6 off))
      have hS8Len : s8.length = 16896 := applyWritesRev_length hS7Len h175Ok.1 h175Ok.2
      -- Helper: any slice disjoint from all 6 write logs & 5 writeSlice calls is preserved verbatim
      have hPres : ∀ (rOff rLen : Nat),
          logRangeDisjoint rOff rLen (b173PostWrites (ab 0) (fun off => word128OfBytesLE s1 off)) = true →
          logRangeDisjoint rOff rLen (b174aWrites (ab 0)) = true →
          logRangeDisjoint rOff rLen (b174bWrites (ab 0)) = true →
          logRangeDisjoint rOff rLen (b174cWrites (fun off => word128OfBytesLE s6 off)) = true →
          logRangeDisjoint rOff rLen (b175Writes (fun off => word128OfBytesLE s6 off)) = true →
          (rOff + rLen ≤ 0x36c0 ∨ 0x3cc0 ≤ rOff) →
          (rOff + rLen ≤ 16240 ∨ 16368 ≤ rOff) →
          (rOff + rLen ≤ 16560 ∨ 16688 ≤ rOff) →
          (rOff + rLen ≤ 4304 ∨ 4432 ≤ rOff) →
          (rOff + rLen ≤ 15712 ∨ 15840 ≤ rOff) →
          AtomSep.Pure.readSlice s8 rOff rLen = AtomSep.Pure.readSlice stack rOff rLen := by
        intro rOff rLen d2 d3 d5 d7 d8 hM hP3 hP4 hD4 hP5
        rw [applyWritesRev_disjoint hS7Len h175Ok.1 h175Ok.2 d8,
          applyWritesRev_disjoint hS6Len h174cOk.1 h174cOk.2 d7]
        dsimp only [s6]
        rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
          AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
          applyWritesRev_disjoint hS4Len h174bOk.1 h174bOk.2 d5]
        dsimp only [s4]
        rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
          AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
          applyWritesRev_disjoint hS2Len h174aOk.1 h174aOk.2 d3,
          applyWritesRev_disjoint hS1Len h173PostOk.1 h173PostOk.2 d2]
        dsimp only [s1]
        exact AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [List.length_replicate]; omega) (by rw [List.length_replicate]; omega)
      -- Verify prf3, prf4, prf5 in s8[0x8b0..0xa30)
      have hPrf3_s6 : AtomSep.Pure.readSlice s6 16240 128 = prf3 := by
        dsimp only [s6]
        rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
          AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
          applyWritesRev_disjoint hS4Len h174bOk.1 h174bOk.2 rfl]
        dsimp only [s4]
        rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega)]
        simpa [hP3Len] using AtomSep.Pure.readSlice_writeSlice_same (bs := s3) (off := 16240) (patch := prf3) (by omega)
      have hPrf4_s6 : AtomSep.Pure.readSlice s6 16560 128 = prf4 := by
        dsimp only [s6]
        rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
          AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
          applyWritesRev_disjoint hS4Len h174bOk.1 h174bOk.2 rfl]
        dsimp only [s4]
        simpa [hP4Len] using AtomSep.Pure.readSlice_writeSlice_same (bs := AtomSep.Pure.writeSlice s3 16240 prf3) (off := 16560) (patch := prf4) (by omega)
      have hPrf5_s6 : AtomSep.Pure.readSlice s6 15712 128 = prf5 := by
        dsimp only [s6]
        simpa [hP5Len] using AtomSep.Pure.readSlice_writeSlice_same (bs := AtomSep.Pure.writeSlice s5 4304 prf5) (off := 15712) (patch := prf5) (by omega)
      have hChunkFromS6 : ∀ (src dst : Nat) (prf : List (BitVec 8)),
          src + 128 ≤ 16896 → dst + 128 ≤ 16896 → prf.length = 128 →
          AtomSep.Pure.readSlice s6 src 128 = prf →
          (∀ k : Fin 8, AtomSep.Pure.readSlice s8 (dst + 16 * k.val) 16 = leBytes128 (word128OfBytesLE s6 (src + 16 * k.val))) →
          (s8.drop dst).take 128 = prf := by
        intro src dst prf hSrc hDst hPrfL hS6Eq hCks
        apply list_eq_of_chunks16 (n := 8) (by simp [hS8Len]; omega) (by omega)
        intro k hk
        have hL := slice128_chunk16_eq s8 dst k hk
        have hR : (prf.drop (16 * k)).take 16 = (s6.drop (src + 16 * k)).take 16 := by
          rw [← hS6Eq]; exact slice128_chunk16_eq s6 src k hk
        rw [hL, hR, hCks ⟨k, hk⟩, ← encodeLE_w128_eq, ← slice16_word128 (by omega)]
      have hPrfs : ∀ i : Fin 3, (s8.drop (0x8b0 + 128 * i.val)).take 128 =
          shake256List 128 (coins ++ [BitVec.ofNat 8 (3 + i.val)]) := by
        intro i; fin_cases i
        · exact hChunkFromS6 16240 2224 prf3 (by omega) (by omega) hP3Len hPrf3_s6 fun k => by
            fin_cases k <;>
              (rw [applyWritesRev_disjoint hS7Len h175Ok.1 h175Ok.2 rfl];
               exact applyWritesRev_lookup hS6Len h174cOk.1 h174cOk.2 rfl)
        · exact hChunkFromS6 16560 2352 prf4 (by omega) (by omega) hP4Len hPrf4_s6 fun k => by
            fin_cases k <;>
              (rw [applyWritesRev_disjoint hS7Len h175Ok.1 h175Ok.2 rfl];
               exact applyWritesRev_lookup hS6Len h174cOk.1 h174cOk.2 rfl)
        · exact hChunkFromS6 15712 2480 prf5 (by omega) (by omega) hP5Len hPrf5_s6 fun k => by
            fin_cases k
            · rw [applyWritesRev_disjoint hS7Len h175Ok.1 h175Ok.2 rfl]; exact applyWritesRev_lookup hS6Len h174cOk.1 h174cOk.2 rfl
            · rw [applyWritesRev_disjoint hS7Len h175Ok.1 h175Ok.2 rfl]; exact applyWritesRev_lookup hS6Len h174cOk.1 h174cOk.2 rfl
            · rw [applyWritesRev_disjoint hS7Len h175Ok.1 h175Ok.2 rfl]; exact applyWritesRev_lookup hS6Len h174cOk.1 h174cOk.2 rfl
            · rw [applyWritesRev_disjoint hS7Len h175Ok.1 h175Ok.2 rfl]; exact applyWritesRev_lookup hS6Len h174cOk.1 h174cOk.2 rfl
            · exact applyWritesRev_lookup hS7Len h175Ok.1 h175Ok.2 rfl
            · exact applyWritesRev_lookup hS7Len h175Ok.1 h175Ok.2 rfl
            · rw [applyWritesRev_disjoint hS7Len h175Ok.1 h175Ok.2 rfl]; exact applyWritesRev_lookup hS6Len h174cOk.1 h174cOk.2 rfl
            · rw [applyWritesRev_disjoint hS7Len h175Ok.1 h175Ok.2 rfl]; exact applyWritesRev_lookup hS6Len h174cOk.1 h174cOk.2 rfl
      refine hCont s8 hS8Len hPrfs
        (by simpa [AtomSep.Pure.readSlice] using hPres 0 0x5c0 rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega))
        (hPres 0x750 352 rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega))
        (hPres 0xa30 0x6a0 rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega))
        (hPres 0x12d0 0x1de0 rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega))
        (hPres 0x30b1 0x60f rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega))
        (by
          have h := hPres 0x4130 208 rfl rfl rfl rfl rfl (by omega) (by omega) (by omega) (by omega) (by omega)
          simpa [AtomSep.Pure.readSlice, List.take_of_length_le (by simp [hS8Len] : (s8.drop 0x4130).length ≤ 208),
            List.take_of_length_le (by simp [hStackLen] : (stack.drop 0x4130).length ≤ 208)] using h)

/-- Stage C (`b184..b185` → `b186`): append `6#8` after `coins`, run `keccak2` for `coins ‖ 6`,
    copy `prf6` to `ab 0 + [0x3cc0..0x3d40)`, and zero `ab 0 + [0x10d0..0x12d0)`. -/
private theorem phase4_b184_to_b186_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {zetasPtr : BitVec 64} {stack coins : List (BitVec 8)}
    (hAb : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hKeccak : Encaps1Keccak136_1fOk envCtx)
    (hStackLen : stack.length = 16896)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 0x3090).take 32 = coins)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      (stack'.drop 0x3cc0).take 128 = shake256List 128 (coins ++ [6#8]) →
      stack'.take 0x5c0 = stack.take 0x5c0 →
      (stack'.drop 0x750).take 352 = (stack.drop 0x750).take 352 →
      (stack'.drop 0xa30).take 0x6a0 = (stack.drop 0xa30).take 0x6a0 →
      (stack'.drop 0x12d0).take 0x1de0 = (stack.drop 0x12d0).take 0x1de0 →
      (stack'.drop 0x30b1).take 0x60f = (stack.drop 0x30b1).take 0x60f →
      (stack'.drop 0x36c0).take 1536 = (stack.drop 0x36c0).take 1536 →
      stack'.drop 0x4130 = stack.drop 0x4130 →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 186
          [.int .w64 (ab 0 + 0x10d0#64), .int .w64 0#64, .int .w64 zetasPtr, .int .w64 (ab 0 + 0x3cc0#64)] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 184 [.int .w64 zetasPtr] [] := by
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step encaps1V5_keptPlan_valid)
  cases hBlk184 : mlkemV5Encaps1_l1.blocks[184]? with
  | none =>
      have hF := step_b184_b185_log (ab 0) zetasPtr
      rw [hBlk184] at hF; exact False.elim hF
  | some blk184 =>
  cases hBlk185 : mlkemV5Encaps1_l1.blocks[185]? with
  | none =>
      have hF := step_b184_b185_log (ab 0) zetasPtr
      rw [hBlk184, hBlk185] at hF; exact False.elim hF
  | some blk185 =>
  rw [evalPromotedBlockStep_of_eq (hBlk := hBlk184)]
  have h184 := step_b184_b185_log (ab 0) zetasPtr
  rw [hBlk184, hBlk185] at h184
  rcases h184 with ⟨hOps184, hOps185, hTerm184, hTerm185, sv1, h184aAll, hC3Args, h184bCont⟩
  have h184a := h184aAll (fun off => word128OfBytesLE stack off)
  rw [hOps184]
  have h184aOk := logLensOk_of_stepLogOps (ab 0) (fun off => word128OfBytesLE stack off)
    (blk184.ops.take 53) [.val (.int .w64 zetasPtr)] sv1 [] _ h184a rfl (fun _ h => nomatch h)
  refine arm64WpFuncM_of_stepLogOps_nil hStackLen (blk184.ops.take 53) [.val (.int .w64 zetasPtr)] sv1 _ h184a ?_
  dsimp only [evalPromotedOps]
  rw [MlKemV5BufSim.envGetList_map_symVal, hC3Args]
  simp only [List.map, SymVal.eval]
  set s1 := applyWritesRev stack (b184aWrites (ab 0))
  have hS1Len : s1.length = 16896 := applyWritesRev_length hStackLen h184aOk.1 h184aOk.2
  have hDesc3 : AtomSep.Pure.readSlice s1 15712 32 =
      leBytes64 (ab 0 + 12432#64) ++ leBytes64 33#64 ++ leBytes64 (ab 0 + 12432#64) ++ leBytes64 33#64 := by
    rw [show (32 : Nat) = 8 + (8 + (8 + 8)) by decide, readSlice_split_append, readSlice_split_append,
      readSlice_split_append,
      applyWritesRev_lookup hStackLen h184aOk.1 h184aOk.2 (rOff := 15712) (rLen := 8) rfl,
      applyWritesRev_lookup hStackLen h184aOk.1 h184aOk.2 (rOff := 15720) (rLen := 8) rfl,
      applyWritesRev_lookup hStackLen h184aOk.1 h184aOk.2 (rOff := 15728) (rLen := 8) rfl,
      applyWritesRev_lookup hStackLen h184aOk.1 h184aOk.2 (rOff := 15736) (rLen := 8) rfl,
      List.append_assoc, List.append_assoc]
  have hMsg6 : AtomSep.Pure.readSlice s1 12432 33 = coins ++ [6#8] := by
    rw [show (33 : Nat) = 32 + 1 by decide, readSlice_split_append,
      applyWritesRev_disjoint hStackLen h184aOk.1 h184aOk.2 rfl,
      applyWritesRev_lookup hStackLen h184aOk.1 h184aOk.2 (rOff := 12464) (rLen := 1) rfl]
    simpa [AtomSep.Pure.readSlice] using congrArg (· ++ [6#8]) hCoins
  -- Call 3: keccak2(coins‖6, coins‖6) -> prf6 @ 2224
  refine funcm_call_keccak2_call3_slice hAb hS1Len (by simp [hCoinsLen]) hDesc3 hMsg6 hKeccak fun rv3 => ?_
  let prf6 := shake256List 128 (coins ++ [6#8])
  have hP6Len : prf6.length = 128 := shake256List_length 128 _
  set s2 := AtomSep.Pure.writeSlice (AtomSep.Pure.writeSlice s1 2224 prf6) 4304 prf6
  have hS2aLen : (AtomSep.Pure.writeSlice s1 2224 prf6).length = 16896 :=
    (AtomSep.Pure.writeSlice_length (by omega)).trans hS1Len
  have hS2Len : s2.length = 16896 := (AtomSep.Pure.writeSlice_length (by omega)).trans hS2aLen
  -- b184 ops 54..120 + b185
  rcases h184bCont rv3 (fun off => word128OfBytesLE s2 off) with ⟨sv2, sv3, h184b, hArgs185, h185All, hArgs186⟩
  have h184bOk := logLensOk_of_stepLogOps (ab 0) (fun off => word128OfBytesLE s2 off)
    (blk184.ops.drop 54) (.val rv3 :: sv1) sv2 [] _ h184b rfl (fun _ h => nomatch h)
  have hAppendNil : (blk184.ops.drop 54).map PromotedOp.orig = (blk184.ops.drop 54).map PromotedOp.orig ++ [] := by simp
  rw [hAppendNil]
  refine arm64WpFuncM_of_stepLogOps_nil hS2Len (blk184.ops.drop 54) (.val rv3 :: sv1) sv2 _ h184b ?_
  dsimp only [evalPromotedOps]
  rw [hTerm184]; dsimp only [evalPromotedTerm]
  rw [MlKemV5BufSim.envGetList_map_symVal, hArgs185, arm64WpFuncM_ret]
  set s3 := applyWritesRev s2 (b184bWrites (fun off => word128OfBytesLE s2 off))
  have hS3Len : s3.length = 16896 := applyWritesRev_length hS2Len h184bOk.1 h184bOk.2
  -- Step b185
  refine AtomSep.Entails.trans ?_ (arm64WpPromotedBlock_step encaps1V5_keptPlan_valid)
  rw [evalPromotedBlockStep_of_eq (hBlk := hBlk185), hOps185, ← List.map_reverse]
  have h185_s3 := h185All (fun off => word128OfBytesLE s3 off)
  have h185Ok := logLensOk_of_stepLogOps (ab 0) (fun off => word128OfBytesLE s3 off)
    blk185.ops _ sv3 [] _ h185_s3 rfl (fun _ h => nomatch h)
  refine arm64WpFuncM_of_stepLogOps_nil hS3Len blk185.ops _ sv3 _ h185_s3 ?_
  dsimp only [evalPromotedOps]
  rw [hTerm185]; dsimp only [evalPromotedTerm]
  rw [MlKemV5BufSim.envGetList_map_symVal, hArgs186, arm64WpFuncM_ret]
  simp only [List.map, SymVal.eval]
  set s4 := applyWritesRev s3 b185Writes
  have hS4Len : s4.length = 16896 := applyWritesRev_length hS3Len h185Ok.1 h185Ok.2
  have hPres : ∀ (rOff rLen : Nat),
      logRangeDisjoint rOff rLen (b184aWrites (ab 0)) = true →
      logRangeDisjoint rOff rLen (b184bWrites (fun off => word128OfBytesLE s2 off)) = true →
      logRangeDisjoint rOff rLen b185Writes = true →
      (rOff + rLen ≤ 2224 ∨ 2352 ≤ rOff) →
      (rOff + rLen ≤ 4304 ∨ 4432 ≤ rOff) →
      AtomSep.Pure.readSlice s4 rOff rLen = AtomSep.Pure.readSlice stack rOff rLen := by
    intro rOff rLen d1 d3 d4 hP6 hD6
    rw [applyWritesRev_disjoint hS3Len h185Ok.1 h185Ok.2 d4,
      applyWritesRev_disjoint hS2Len h184bOk.1 h184bOk.2 d3]
    dsimp only [s2]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
      AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega),
      applyWritesRev_disjoint hStackLen h184aOk.1 h184aOk.2 d1]
  have hPrf6_s2 : AtomSep.Pure.readSlice s2 2224 128 = prf6 := by
    dsimp only [s2]
    rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by omega) (by omega)]
    simpa [hP6Len] using AtomSep.Pure.readSlice_writeSlice_same (bs := s1) (off := 2224) (patch := prf6) (by omega)
  have hPrf6_s4 : (s4.drop 0x3cc0).take 128 = prf6 := by
    apply list_eq_of_chunks16 (n := 8) (by simp [hS4Len]) (by omega)
    intro k hk
    have hL := slice128_chunk16_eq s4 15552 k hk
    have hR : (prf6.drop (16 * k)).take 16 = (s2.drop (2224 + 16 * k)).take 16 := by
      rw [← hPrf6_s2]; exact slice128_chunk16_eq s2 2224 k hk
    have hCk : AtomSep.Pure.readSlice s4 (15552 + 16 * k) 16 = leBytes128 (word128OfBytesLE s2 (2224 + 16 * k)) := by
      have hkFin : ∃ f : Fin 8, f.val = k := ⟨⟨k, hk⟩, rfl⟩
      rcases hkFin with ⟨f, rfl⟩
      fin_cases f <;>
        (rw [applyWritesRev_disjoint hS3Len h185Ok.1 h185Ok.2 rfl];
         exact applyWritesRev_lookup hS2Len h184bOk.1 h184bOk.2 rfl)
    rw [hL, hR, hCk, ← encodeLE_w128_eq, ← slice16_word128 (by omega)]
  refine hCont s4 hS4Len hPrf6_s4
    (by simpa [AtomSep.Pure.readSlice] using hPres 0 0x5c0 rfl rfl rfl (by omega) (by omega))
    (hPres 0x750 352 rfl rfl rfl (by omega) (by omega))
    (hPres 0xa30 0x6a0 rfl rfl rfl (by omega) (by omega))
    (hPres 0x12d0 0x1de0 rfl rfl rfl (by omega) (by omega))
    (hPres 0x30b1 0x60f rfl rfl rfl (by omega) (by omega))
    (hPres 0x36c0 1536 rfl rfl rfl (by omega) (by omega))
    (by
      have h := hPres 0x4130 208 rfl rfl rfl (by omega) (by omega)
      simpa [AtomSep.Pure.readSlice, List.take_of_length_le (by simp [hS4Len] : (s4.drop 0x4130).length ≤ 208),
        List.take_of_length_le (by simp [hStackLen] : (stack.drop 0x4130).length ≤ 208)] using h)

public section

/-- **Wave 4A Phase 4 (`b173..b191` → `b192`)** of `mlkem768::incremental::encapsulate1_serialized`:
    - Entry `b173` takes `[.int .w64 zetasPtr]` and threads it unchanged to `b192`.
    - Zeroes `e1[0..2]` at `ab 0 + [0x36c0..0x3cc0)` via `memset` (`sym 1, ccId 1`).
    - Reads `coins` at `ab 0 + [0x3090..0x30b0)` and the 22 spilled CBD2 constants at
      `ab 0 + [0x750..0x8b0)`, runs `3× keccak2<136, 0x1f>` (`sym 7, ccId 2`) for
      `coins ‖ 3, 4, 5, 6`, and computes `e1[0..2]` at `[0x36c0..0x3cc0)` and `e2` at
      `[0x10d0..0x12d0)`.
    - Preserves byte-for-byte every unwritten range of the `16896`-byte `alloca 0` frame,
      including `[0x0000..0x05c0)` (saved args), `[0x0750..0x08b0)` (CBD2 constants),
      `[0x0a30..0x10d0)`, `[0x12d0..0x30b0)` (`ss`, `coins`, `A^T[0..2]`, `ct1`, `coins` copy),
      `[0x30b1..0x36c0)` (`rHat[0..2]`), and `[0x4130..0x4200)`. -/
theorem encaps1V5_phase4_ok
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → Prop} {post tailPost : List Val → SepProp}
    {F : SepProp} {zetasPtr : BitVec 64}
    {stack coins : List (BitVec 8)}
    (hAb : (ab 0).toNat + 16896 ≤ 2 ^ 64)
    (hMemset : Encaps1Memset1536Ok envCtx)
    (hKeccak : Encaps1Keccak136_1fOk envCtx)
    (hStackLen : stack.length = 16896)
    (hCoinsLen : coins.length = 32)
    (hCoins : (stack.drop 0x3090).take 32 = coins)
    (hCbdCst : (stack.drop 0x750).take 352 = cbd2CstBytes)
    (hCont : ∀ stack' : List (BitVec 8),
      stack'.length = 16896 →
      (∀ i : Fin 3,
        (stack'.drop (0x36c0 + 512 * i.val)).take 512 =
          poly16VecBytes (encaps1Phase4E1 coins i)) →
      (stack'.drop 0x10d0).take 512 = poly16VecBytes (encaps1Phase4E2 coins) →
      (∀ i : Fin 3,
        PolyBounded16 2 (encaps1Phase4E1 coins i) ∧
        PolyRepresents (encaps1Phase4E1 coins i) ((sampleVecCbd2 3 coins 3).getD i.val zeroPoly)) →
      PolyBounded16 2 (encaps1Phase4E2 coins) →
      PolyRepresents (encaps1Phase4E2 coins)
        (samplePolyCbd2 (shake256List 128 (coins ++ [6#8]))) →
      stack'.take 0x5c0 = stack.take 0x5c0 →
      (stack'.drop 0x750).take 352 = (stack.drop 0x750).take 352 →
      (stack'.drop 0xa30).take 0x6a0 = (stack.drop 0xa30).take 0x6a0 →
      (stack'.drop 0x12d0).take 0x1de0 = (stack.drop 0x12d0).take 0x1de0 →
      (stack'.drop 0x30b1).take 0x60f = (stack.drop 0x30b1).take 0x60f →
      stack'.drop 0x4130 = stack.drop 0x4130 →
      (ptsTo (ab 0) .full stack' ∗ F) ⊢
        arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
          post tailPost 192 [.int .w64 zetasPtr] []) :
    (ptsTo (ab 0) .full stack ∗ F) ⊢
      arm64WpPromotedBlock envCtx cfg ab onExit mlkemV5Encaps1_l1 (keptAllocaPlan 16896)
        post tailPost 173 [.int .w64 zetasPtr] [] := by
  -- Stage A: b173..b175 -> b176
  refine phase4_b173_to_b176_ok hAb hMemset hKeccak hStackLen hCoinsLen hCoins
    fun sA hALen hAPrfs hATake0 hACst hAMid0 hAMid1 hAMid2 hADrop => ?_
  -- Split sA at 0x12d0 (4816), 0x36c0 (14016), 0x3cc0 (15552) for Stage B (e1 CBD2 loop)
  have hSA3 := ptsTo_split3 (base := ab 0) (bs := sA) (off := 0x36c0) (len := 1536) (by omega) (by omega)
  have hSA1 := ptsTo_split_at (ab 0) (bs := sA.take 0x36c0) 0x12d0 (by simp [hALen]) (by simp [hALen])
  let lowA := sA.take 0x12d0
  let midA := (sA.take 0x36c0).drop 0x12d0
  let e1A := AtomSep.Pure.readSlice sA 0x36c0 1536
  let tailA := sA.drop 0x3cc0
  have hLowAEq : (sA.take 0x36c0).take 0x12d0 = lowA := by rw [List.take_take]; rfl
  have hLowALen : lowA.length = 0x12d0 := by simp [lowA, hALen]
  have hMidALen : midA.length = 0x23f0 := by simp [midA, hALen]
  have hE1ALen : e1A.length = 1536 := by simp [e1A, AtomSep.Pure.readSlice, hALen]
  have hTailALen : tailA.length = 1344 := by simp [tailA, hALen]
  have hLowACst : (lowA.drop 0x750).take 352 = cbd2CstBytes := by
    dsimp only [lowA]; rw [List.drop_take, List.take_take, show min 352 (0x12d0 - 0x750) = 352 by decide, hACst, hCbdCst]
  rw [hLowAEq] at hSA1
  rw [hSA3, hSA1]
  refine AtomSep.Entails.trans (by sep_perm)
    (phase4_e1_cbd2_loop_ok (F := ptsTo (ab 0 + 0x12d0#64) .full midA ∗ ptsTo (ab 0 + 0x3cc0#64) .full tailA ∗ F)
      hLowALen hLowACst hE1ALen fun lowB e1B hLowBLen hE1BLen hBTake0 hBCst hBMid0 hBE1 => ?_)
  -- Reassemble sB := lowB ++ midA ++ e1B ++ tailA
  let sB := lowB ++ midA ++ e1B ++ tailA
  have hSBLen : sB.length = 16896 := by simp [sB, hLowBLen, hMidALen, hE1BLen, hTailALen]
  have hJoinB : ptsTo (ab 0) .full sB =
      (((ptsTo (ab 0) .full lowB ∗ ptsTo (ab 0 + 0x12d0#64) .full midA) ∗
        ptsTo (ab 0 + 0x36c0#64) .full e1B) ∗ ptsTo (ab 0 + 0x3cc0#64) .full tailA) := by
    have h1 := ptsTo_split_at (ab 0) (bs := sB) 0x3cc0 (by omega) (by omega)
    have hT1 : sB.take 0x3cc0 = lowB ++ midA ++ e1B := by
      dsimp only [sB]; rw [List.take_append_of_le_length (by simp [hLowBLen, hMidALen, hE1BLen]),
        List.take_of_length_le (by simp [hLowBLen, hMidALen, hE1BLen])]
    have hD1 : sB.drop 0x3cc0 = tailA := by
      dsimp only [sB]; rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hLowBLen, hMidALen, hE1BLen]),
        List.nil_append, show 0x3cc0 - (lowB ++ midA ++ e1B).length = 0 by simp [hLowBLen, hMidALen, hE1BLen], List.drop_zero]
    have h2 := ptsTo_split_at (ab 0) (bs := lowB ++ midA ++ e1B) 0x36c0 (by simp [hLowBLen, hMidALen, hE1BLen]) (by simp [hLowBLen, hMidALen, hE1BLen])
    have hT2 : (lowB ++ midA ++ e1B).take 0x36c0 = lowB ++ midA := by
      rw [List.take_append_of_le_length (by simp [hLowBLen, hMidALen]), List.take_of_length_le (by simp [hLowBLen, hMidALen])]
    have hD2 : (lowB ++ midA ++ e1B).drop 0x36c0 = e1B := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hLowBLen, hMidALen]), List.nil_append,
        show 0x36c0 - (lowB ++ midA).length = 0 by simp [hLowBLen, hMidALen], List.drop_zero]
    have h3 := ptsTo_split_at (ab 0) (bs := lowB ++ midA) 0x12d0 (by simp [hLowBLen, hMidALen]) (by simp [hLowBLen, hMidALen])
    have hT3 : (lowB ++ midA).take 0x12d0 = lowB := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hD3 : (lowB ++ midA).drop 0x12d0 = midA := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 0x12d0 - lowB.length = 0 by omega, List.drop_zero]
    rw [h1, hT1, hD1, h2, hT2, hD2, h3, hT3, hD3]
  have hBCoins : (sB.drop 0x3090).take 32 = coins := by
    have hMidB : (sB.drop 0x12d0).take 0x23f0 = midA := by
      dsimp only [sB]
      rw [List.append_assoc, List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by omega),
        List.nil_append, show 0x12d0 - lowB.length = 0 by omega, List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hMidA_eq : midA = (sA.drop 0x12d0).take 0x23f0 := by dsimp only [midA]; rw [List.drop_take]
    have h1 : (sB.drop 0x3090).take 32 = (((sB.drop 0x12d0).take 0x23f0).drop 0x1dc0).take 32 := by
      rw [List.drop_take, List.drop_drop, List.take_take]; rfl
    have h2 : (((sA.drop 0x12d0).take 0x1de0).drop 0x1dc0).take 32 = (sA.drop 0x3090).take 32 := by
      rw [List.drop_take, List.drop_drop, List.take_take]; rfl
    have h3 : (((stack.drop 0x12d0).take 0x1de0).drop 0x1dc0).take 32 = (stack.drop 0x3090).take 32 := by
      rw [List.drop_take, List.drop_drop, List.take_take]; rfl
    rw [h1, hMidB, hMidA_eq, List.drop_take, List.drop_drop, List.take_take, show min 32 (0x23f0 - 0x1dc0) = 32 by decide,
      ← h2, hAMid1, h3, hCoins]
  -- Stage C: b184..b185 -> b186
  refine AtomSep.Entails.trans (by rw [hJoinB]; sep_perm)
    (phase4_b184_to_b186_ok hAb hKeccak hSBLen hCoinsLen hBCoins
      fun sC hCLen hCPrf6 hCTake0 hCCst hCMid0 hCMid1 hCMid2 hCE1 hCDrop => ?_)
  -- Split sC at 0x8b0 (2224), 0x10d0 (4304), 0x12d0 (4816), 0x3cc0 (15552), 0x3d40 (15680) for Stage D (e2 CBD2 loop)
  have hSC5 := ptsTo_split3 (base := ab 0) (bs := sC) (off := 0x3cc0) (len := 128) (by omega) (by omega)
  have hSC3 := ptsTo_split3 (base := ab 0) (bs := sC.take 0x3cc0) (off := 0x10d0) (len := 512) (by simp [hCLen]) (by simp [hCLen])
  have hSC1 := ptsTo_split_at (ab 0) (bs := (sC.take 0x3cc0).take 0x10d0) 0x8b0 (by simp [hCLen]) (by simp [hCLen])
  let lowC := sC.take 0x8b0
  let gap1C := (sC.take 0x10d0).drop 0x8b0
  let outC := (sC.drop 0x10d0).take 512
  let midC := (sC.take 0x3cc0).drop 0x12d0
  let prf6C := shake256List 128 (coins ++ [6#8])
  let tailC := sC.drop 0x3d40
  have hSC_t1 : (sC.take 0x3cc0).take 0x10d0 = sC.take 0x10d0 := by rw [List.take_take]; rfl
  have hSC_t2 : (sC.take 0x10d0).take 0x8b0 = lowC := by rw [List.take_take]; rfl
  have hSC_out : AtomSep.Pure.readSlice (sC.take 0x3cc0) 0x10d0 512 = outC := by
    simp [outC, AtomSep.Pure.readSlice, List.drop_take, List.take_take]
  have hSC_prf : AtomSep.Pure.readSlice sC 0x3cc0 128 = prf6C := hCPrf6
  rw [hSC_t1, hSC_t2] at hSC1
  rw [hSC_t1, hSC_out] at hSC3
  rw [hSC_prf] at hSC5
  have hLowCLen : lowC.length = 0x8b0 := by simp [lowC, hCLen]
  have hGap1CLen : gap1C.length = 0x820 := by simp [gap1C, hCLen]
  have hOutCLen : outC.length = 512 := by simp [outC, hCLen]
  have hMidCLen : midC.length = 0x29f0 := by simp [midC, hCLen]
  have hPrf6CLen : prf6C.length = 128 := shake256List_length 128 _
  have hTailCLen : tailC.length = 1216 := by simp [tailC, hCLen]
  have hLowCCst : (lowC.drop 0x750).take 352 = cbd2CstBytes := by
    dsimp only [lowC]
    rw [List.drop_take, List.take_take, show min 352 (0x8b0 - 0x750) = 352 by decide, hCCst]
    have hBC : (sB.drop 0x750).take 352 = cbd2CstBytes := by
      dsimp only [sB]
      rw [List.append_assoc, List.append_assoc, List.drop_append_of_le_length (by omega),
        List.take_append_of_le_length (by simp [hLowBLen]), hBCst]
    exact hBC
  rw [hSC5, hSC3, hSC1]
  refine AtomSep.Entails.trans (by sep_perm)
    (phase4_e2_cbd2_loop_ok
      (F := ptsTo (ab 0 + 0x8b0#64) .full gap1C ∗ ptsTo (ab 0 + 0x12d0#64) .full midC ∗
            ptsTo (ab 0 + 0x3d40#64) .full tailC ∗ F)
      hLowCLen hLowCCst hPrf6CLen hOutCLen fun lowD hLowDLen hDTake0 hDCst => ?_)
  -- Reassemble final stack' := lowD ++ gap1C ++ e2Bytes ++ midC ++ prf6C ++ tailC
  let e2Bytes := poly16VecBytes (encaps1Phase4E2 coins)
  have hE2Len : e2Bytes.length = 512 := poly16VecBytes_length _
  let stack' := lowD ++ gap1C ++ e2Bytes ++ midC ++ prf6C ++ tailC
  have hStack'Len : stack'.length = 16896 := by
    simp [stack', hLowDLen, hGap1CLen, hE2Len, hMidCLen, hPrf6CLen, hTailCLen]
  have hJoinFinal : ptsTo (ab 0) .full stack' =
      (((((ptsTo (ab 0) .full lowD ∗ ptsTo (ab 0 + 0x8b0#64) .full gap1C) ∗
          ptsTo (ab 0 + 0x10d0#64) .full e2Bytes) ∗ ptsTo (ab 0 + 0x12d0#64) .full midC) ∗
        ptsTo (ab 0 + 0x3cc0#64) .full prf6C) ∗ ptsTo (ab 0 + 0x3d40#64) .full tailC) := by
    have h1 := ptsTo_split_at (ab 0) (bs := stack') 0x3d40 (by omega) (by omega)
    have hT1 : stack'.take 0x3d40 = lowD ++ gap1C ++ e2Bytes ++ midC ++ prf6C := by
      dsimp only [stack']; rw [List.take_append_of_le_length (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen, hPrf6CLen]),
        List.take_of_length_le (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen, hPrf6CLen])]
    have hD1 : stack'.drop 0x3d40 = tailC := by
      dsimp only [stack']; rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen, hPrf6CLen]),
        List.nil_append, show 0x3d40 - (lowD ++ gap1C ++ e2Bytes ++ midC ++ prf6C).length = 0 by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen, hPrf6CLen], List.drop_zero]
    have h2 := ptsTo_split_at (ab 0) (bs := lowD ++ gap1C ++ e2Bytes ++ midC ++ prf6C) 0x3cc0
      (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen, hPrf6CLen]) (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen, hPrf6CLen])
    have hT2 : (lowD ++ gap1C ++ e2Bytes ++ midC ++ prf6C).take 0x3cc0 = lowD ++ gap1C ++ e2Bytes ++ midC := by
      rw [List.take_append_of_le_length (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen]),
        List.take_of_length_le (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen])]
    have hD2 : (lowD ++ gap1C ++ e2Bytes ++ midC ++ prf6C).drop 0x3cc0 = prf6C := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen]),
        List.nil_append, show 0x3cc0 - (lowD ++ gap1C ++ e2Bytes ++ midC).length = 0 by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen], List.drop_zero]
    have h3 := ptsTo_split_at (ab 0) (bs := lowD ++ gap1C ++ e2Bytes ++ midC) 0x12d0
      (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen]) (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen])
    have hT3 : (lowD ++ gap1C ++ e2Bytes ++ midC).take 0x12d0 = lowD ++ gap1C ++ e2Bytes := by
      rw [List.take_append_of_le_length (by simp [hLowDLen, hGap1CLen, hE2Len]),
        List.take_of_length_le (by simp [hLowDLen, hGap1CLen, hE2Len])]
    have hD3 : (lowD ++ gap1C ++ e2Bytes ++ midC).drop 0x12d0 = midC := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hLowDLen, hGap1CLen, hE2Len]),
        List.nil_append, show 0x12d0 - (lowD ++ gap1C ++ e2Bytes).length = 0 by simp [hLowDLen, hGap1CLen, hE2Len], List.drop_zero]
    have h4 := ptsTo_split_at (ab 0) (bs := lowD ++ gap1C ++ e2Bytes) 0x10d0
      (by simp [hLowDLen, hGap1CLen, hE2Len]) (by simp [hLowDLen, hGap1CLen, hE2Len])
    have hT4 : (lowD ++ gap1C ++ e2Bytes).take 0x10d0 = lowD ++ gap1C := by
      rw [List.take_append_of_le_length (by simp [hLowDLen, hGap1CLen]),
        List.take_of_length_le (by simp [hLowDLen, hGap1CLen])]
    have hD4 : (lowD ++ gap1C ++ e2Bytes).drop 0x10d0 = e2Bytes := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hLowDLen, hGap1CLen]),
        List.nil_append, show 0x10d0 - (lowD ++ gap1C).length = 0 by simp [hLowDLen, hGap1CLen], List.drop_zero]
    have h5 := ptsTo_split_at (ab 0) (bs := lowD ++ gap1C) 0x8b0
      (by simp [hLowDLen, hGap1CLen]) (by simp [hLowDLen, hGap1CLen])
    have hT5 : (lowD ++ gap1C).take 0x8b0 = lowD := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hD5 : (lowD ++ gap1C).drop 0x8b0 = gap1C := by
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, show 0x8b0 - lowD.length = 0 by omega, List.drop_zero]
    rw [h1, hT1, hD1, h2, hT2, hD2, h3, hT3, hD3, h4, hT4, hD4, h5, hT5, hD5]
  -- Extract final postconditions on stack'
  have hSpec := encaps1Phase4E_spec hCoinsLen
  have hMidCEq : (stack'.drop 0x12d0).take 0x29f0 = (sC.drop 0x12d0).take 0x29f0 := by
    have hL : (stack'.drop 0x12d0).take 0x29f0 = midC := by
      dsimp only [stack']
      rw [List.append_assoc, List.append_assoc, List.drop_append,
        List.drop_eq_nil_of_le (by simp [hLowDLen, hGap1CLen, hE2Len]), List.nil_append,
        show 0x12d0 - (lowD ++ gap1C ++ e2Bytes).length = 0 by simp [hLowDLen, hGap1CLen, hE2Len], List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    rw [hL]; dsimp only [midC]; rw [List.drop_take]
  have hE1Final : ∀ i : Fin 3, (stack'.drop (0x36c0 + 512 * i.val)).take 512 = poly16VecBytes (encaps1Phase4E1 coins i) := by
    intro i
    have h1 : (stack'.drop (0x36c0 + 512 * i.val)).take 512 = (((stack'.drop 0x12d0).take 0x29f0).drop (0x23f0 + 512 * i.val)).take 512 := by
      rw [List.drop_take, List.drop_drop, List.take_take,
        show min 512 (0x29f0 - (0x23f0 + 512 * i.val)) = 512 by omega,
        show 0x12d0 + (0x23f0 + 512 * i.val) = 0x36c0 + 512 * i.val by omega]
    have h2 : (((sC.drop 0x12d0).take 0x29f0).drop (0x23f0 + 512 * i.val)).take 512 =
        (((sC.drop 0x36c0).take 1536).drop (512 * i.val)).take 512 := by
      rw [List.drop_take, List.drop_drop, List.take_take, List.drop_take, List.drop_drop, List.take_take]
      have ha : 0x12d0 + (0x23f0 + 512 * i.val) = 0x36c0 + 512 * i.val := by omega
      have hb : min 512 (0x29f0 - (0x23f0 + 512 * i.val)) = min 512 (1536 - 512 * i.val) := by omega
      rw [ha, hb]
    have h3 : (sB.drop 0x36c0).take 1536 = e1B := by
      dsimp only [sB]
      rw [List.append_assoc, List.drop_append, List.drop_eq_nil_of_le (by simp [hLowBLen, hMidALen]),
        List.nil_append, show 0x36c0 - (lowB ++ midA).length = 0 by simp [hLowBLen, hMidALen], List.drop_zero,
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have h4 : (lowA.drop (0x8b0 + 128 * i.val)).take 128 = shake256List 128 (coins ++ [BitVec.ofNat 8 (3 + i.val)]) := by
      dsimp only [lowA]
      rw [List.drop_take, List.take_take, show min 128 (0x12d0 - (0x8b0 + 128 * i.val)) = 128 by omega]
      exact hAPrfs i
    rw [h1, hMidCEq, h2, hCE1, h3, hBE1 i, h4]; rfl
  have hE2Final : (stack'.drop 0x10d0).take 512 = poly16VecBytes (encaps1Phase4E2 coins) := by
    dsimp only [stack']
    rw [List.append_assoc, List.append_assoc, List.append_assoc, List.drop_append,
      List.drop_eq_nil_of_le (by simp [hLowDLen, hGap1CLen]), List.nil_append,
      show 0x10d0 - (lowD ++ gap1C).length = 0 by simp [hLowDLen, hGap1CLen], List.drop_zero,
      List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hTake0Final : stack'.take 0x5c0 = stack.take 0x5c0 := by
    have h1 : stack'.take 0x5c0 = lowD.take 0x5c0 := by
      dsimp only [stack']; simp only [List.append_assoc]
      rw [List.take_append_of_le_length (by omega)]
    have h2 : lowC.take 0x5c0 = sC.take 0x5c0 := by dsimp only [lowC]; rw [List.take_take]; rfl
    have h3 : sB.take 0x5c0 = lowB.take 0x5c0 := by
      dsimp only [sB]; simp only [List.append_assoc]; rw [List.take_append_of_le_length (by omega)]
    have h4 : lowA.take 0x5c0 = sA.take 0x5c0 := by dsimp only [lowA]; rw [List.take_take]; rfl
    rw [h1, hDTake0, h2, hCTake0, h3, hBTake0, h4, hATake0]
  have hCstFinal : (stack'.drop 0x750).take 352 = (stack.drop 0x750).take 352 := by
    have h1 : (stack'.drop 0x750).take 352 = (lowD.drop 0x750).take 352 := by
      dsimp only [stack']; simp only [List.append_assoc]
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hLowDLen])]
    rw [h1, hDCst, hCbdCst]
  have hMid0Final : (stack'.drop 0xa30).take 0x6a0 = (stack.drop 0xa30).take 0x6a0 := by
    have h1 : (stack'.drop 0xa30).take 0x6a0 = (gap1C.drop 0x180).take 0x6a0 := by
      dsimp only [stack']; simp only [List.append_assoc]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show 0xa30 - lowD.length = 0x180 by omega,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hGap1CLen])]
    have h2 : (gap1C.drop 0x180).take 0x6a0 = (sC.drop 0xa30).take 0x6a0 := by
      dsimp only [gap1C]; rw [List.drop_drop, List.drop_take, List.take_take]; rfl
    have h3 : (sB.drop 0xa30).take 0x6a0 = (lowB.drop 0xa30).take 0x6a0 := by
      dsimp only [sB]; simp only [List.append_assoc]
      rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hLowBLen])]
    have h4 : (lowB.drop 0xa30).take 0x6a0 = (lowA.drop 0xa30).take 0x6a0 := by
      have hSub : ∀ l : List (BitVec 8), (l.drop 0xa30).take 0x6a0 = (((l.drop 0x8b0).take 0x820).drop 0x180).take 0x6a0 :=
        fun l => by rw [List.drop_take, List.drop_drop, List.take_take]; rfl
      rw [hSub lowB, hSub lowA, hBMid0]
    have h5 : (lowA.drop 0xa30).take 0x6a0 = (sA.drop 0xa30).take 0x6a0 := by
      dsimp only [lowA]; rw [List.drop_take, List.take_take]; rfl
    rw [h1, h2, hCMid0, h3, h4, h5, hAMid0]
  have hMid1Final : (stack'.drop 0x12d0).take 0x1de0 = (stack.drop 0x12d0).take 0x1de0 := by
    have h1 : (stack'.drop 0x12d0).take 0x1de0 = ((stack'.drop 0x12d0).take 0x29f0).take 0x1de0 := by
      rw [List.take_take]; rfl
    have h2 : ((sC.drop 0x12d0).take 0x29f0).take 0x1de0 = (sC.drop 0x12d0).take 0x1de0 := by
      rw [List.take_take]; rfl
    have h3 : (sB.drop 0x12d0).take 0x1de0 = midA.take 0x1de0 := by
      dsimp only [sB]; simp only [List.append_assoc]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show 0x12d0 - lowB.length = 0 by omega, List.drop_zero, List.take_append_of_le_length (by omega)]
    have h4 : midA.take 0x1de0 = (sA.drop 0x12d0).take 0x1de0 := by
      dsimp only [midA]; rw [List.drop_take, List.take_take]; rfl
    rw [h1, hMidCEq, h2, hCMid1, h3, h4, hAMid1]
  have hMid2Final : (stack'.drop 0x30b1).take 0x60f = (stack.drop 0x30b1).take 0x60f := by
    have h1 : (stack'.drop 0x30b1).take 0x60f = (((stack'.drop 0x12d0).take 0x29f0).drop 0x1de1).take 0x60f := by
      rw [List.drop_take, List.drop_drop, List.take_take]; rfl
    have h2 : (((sC.drop 0x12d0).take 0x29f0).drop 0x1de1).take 0x60f = (sC.drop 0x30b1).take 0x60f := by
      rw [List.drop_take, List.drop_drop, List.take_take]; rfl
    have h3 : (sB.drop 0x30b1).take 0x60f = (midA.drop 0x1de1).take 0x60f := by
      dsimp only [sB]; simp only [List.append_assoc]
      rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show 0x30b1 - lowB.length = 0x1de1 by omega,
        List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [hMidALen])]
    have h4 : (midA.drop 0x1de1).take 0x60f = (sA.drop 0x30b1).take 0x60f := by
      dsimp only [midA]; rw [List.drop_drop, List.drop_take, List.take_take]; rfl
    rw [h1, hMidCEq, h2, hCMid2, h3, h4, hAMid2]
  have hDropFinal : stack'.drop 0x4130 = stack.drop 0x4130 := by
    have h1 : stack'.drop 0x4130 = tailC.drop 0x3f0 := by
      dsimp only [stack']
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen, hPrf6CLen]),
        List.nil_append, show 0x4130 - (lowD ++ gap1C ++ e2Bytes ++ midC ++ prf6C).length = 0x3f0 by simp [hLowDLen, hGap1CLen, hE2Len, hMidCLen, hPrf6CLen]]
    have h2 : tailC.drop 0x3f0 = sC.drop 0x4130 := by dsimp only [tailC]; rw [List.drop_drop]
    have h3 : sB.drop 0x4130 = tailA.drop 0x470 := by
      dsimp only [sB]
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp [hLowBLen, hMidALen, hE1BLen]),
        List.nil_append, show 0x4130 - (lowB ++ midA ++ e1B).length = 0x470 by simp [hLowBLen, hMidALen, hE1BLen]]
    have h4 : tailA.drop 0x470 = sA.drop 0x4130 := by dsimp only [tailA]; rw [List.drop_drop]
    rw [h1, h2, hCDrop, h3, h4, hADrop]
  refine AtomSep.Entails.trans (by rw [hJoinFinal]; dsimp only [e2Bytes, encaps1Phase4E2, prf6C]; sep_perm)
    (hCont stack' hStack'Len hE1Final hE2Final hSpec.1 hSpec.2.1 hSpec.2.2
      hTake0Final hCstFinal hMid0Final hMid1Final hMid2Final hDropFinal)

end

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1V5NoiseE
