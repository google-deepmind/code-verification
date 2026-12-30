/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.Hash.Keccak
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import

/-!
# `SampleNTT` 4×4 Matrix Shared Invariants & Segment Seams (`KyberKeyGenSampleBase`)

Defines the column-major cut-point invariants and segment contracts for `+0x0044 .. +0x376c` of
`kyberKeyGenNeonAtom`, mirroring `KyberSampleDecaps*`, composing into `TrackASpec` in
`KyberKeyGenSampleTop`, and supplying the `onExit`-polymorphic two-point refill split
(`+0x240c → +0x2458 → (+0x31d0 | +0x240c)`) reused by `KyberKeyGenSampleDiv`:
- `KgSamplePrologueSpec` (`+0x0044 → +0x025c`): prologue, `kgHeaderSep`, `SHA3-512(d)`,
  and `.rodata`/`rho` spills (`kgRowConsts sp rho`).
- `KgSampleKeccak1Spec` (`+0x025c → +0x0a18`): column init, `memset(sp+0x950, 0, 0x880)`,
  dual-lane absorb + `kgK0..kgK1` + `memset` (`+0x0a14`), exiting with 0 live SIMD regs and
  `kgAfterK1Spills`.
- `KgSampleKeccak2Spec` (`+0x0a18 → +0x31d0 | +0x240c`): `kgK2..kgK5`, 3-block rate unpack,
  Rej1, and clamp1 branching to `+0x31d0` (done) or `+0x240c` (`kgExtraHdrVState`/`Spills`).
- `KgSampleKeccak3Spec` (`+0x240c → +0x2458 → (+0x31d0 | +0x240c)`): two-point refill
  step (`preK6` + `kgK6..kgK7` + 1-block unpack + Rej2 + clamp2).
- `KgSampleRej1Spec` (`+0x2034 → +0x2354`): 4-lane × 21-chunk Rej1 (byte-identical inner
  loop to `KyberSampleRej`).
- `KgSampleRej2Spec` (`+0x2dd4 → +0x30f4`): 4-lane × 7-chunk Rej2 (byte-identical inner
  loop to `KyberSampleRej`).
- `KgSampleRowSpec` (`+0x31d0 → +0x023c`): post-refill vector shift + 12×`memcpy`
  column write-back into `aColSep sp c`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase

open Arm64 (leBytes64 leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac Entails SepProp MachineRegs StackBelow Reaches regsOwn ptsTo ptsToUninit
  ptsToUninit_add ptsTo_uninit_of_full sepConj_mono_left sepConj_mono_right
  bupd_frame_l bupd_frame_r bupd_mono bupd_trans
)
open AtomSep.ObjLink (LinkPlacement)
open CryptoGames.SHA3 (sha3_512List)
open CryptoGames.MLKEM (
  Poly Poly16 zeroPoly Shake128SeedTerminates Shake128MatrixTerminates
  parseRej12Candidates shake128FirstBlocks sampleNtt sampleMatrixWith
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakAbsorb keccakPermuteN
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (
  rejChunksFoldPure RejSlotRawInv parseRej12Candidates_shake128_mono
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonSpec (KeccakNeonContracts)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (dup2x64)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak (shake128Seed)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej3 (cnts4 slots4 sqz4)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleRej4 (RejWrapKeep)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleBridge0 (RowClampedInv)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenDefs (
  kyberKeyGenNeonAtom KyberKeyGenPlacement KyberKeyGenLoadedCtx
  kgHeaderSep aMat16Sep Mat4Represents
)

/-! ## 1. Column-Major Termination & Column Buffer Partitions -/

/-- All 4 matrix entries `(r, c)` (`r = 0..3`, seed `rho.take 32 ++ [c, r]`, `transpose = true`)
in column `c < 4` terminate under `SHAKE-128`. -/
@[expose] def Col4Terminates (rho : List (BitVec 8)) (c : Nat) : Prop :=
  ∀ r : Nat, r < 4 →
    Shake128SeedTerminates (rho.take 32 ++ [BitVec.ofNat 8 c, BitVec.ofNat 8 r])

theorem col4Terminates_of_matrix {rho : List (BitVec 8)}
    (h : Shake128MatrixTerminates rho 4) (c : Nat) (hc : c < 4) :
    Col4Terminates rho c :=
  fun r hr => h c r hc hr

theorem col4_extra_budget_exists {rho : List (BitVec 8)} {c : Nat}
    (hcol : Col4Terminates rho c) (hrho : rho.length = 32) :
    ∃ W : Nat, ∀ r < 4,
      256 ≤ (parseRej12Candidates
        (shake128FirstBlocks (shake128Seed rho c r) (W + 3))).length := by
  have hs : ∀ r < 4, Shake128SeedTerminates (shake128Seed rho c r) := fun r hr => by
    have h := hcol r hr
    rwa [List.take_of_length_le (by omega)] at h
  obtain ⟨e0, he0⟩ := hs 0 (by decide)
  obtain ⟨e1, he1⟩ := hs 1 (by decide)
  obtain ⟨e2, he2⟩ := hs 2 (by decide)
  obtain ⟨e3, he3⟩ := hs 3 (by decide)
  refine ⟨max (max e0 e1) (max e2 e3), fun r hr => ?_⟩
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · exact Nat.le_trans he0 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans he1 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans he2 (parseRej12Candidates_shake128_mono (by omega))
  · exact Nat.le_trans he3 (parseRej12Candidates_shake128_mono (by omega))

/-- Pure mathematical representation of a single 4-polynomial column `c` (`r = 0..3`) of `aMat`. -/
@[expose] def Col4Represents (col16 : Fin 4 → Poly16) (aMat : Array (Array Poly)) (c : Fin 4) : Prop :=
  ∀ r : Fin 4,
    PolyBounded16 3328 (col16 r) ∧
    PolyRepresents (col16 r) ((aMat.getD r.val #[]).getD c.val zeroPoly)

/-- Strided `4 × 512`-byte matrix column `c : Fin 4` at
`sp + 0x29d0 + 0x0200 * c + {0x0000, 0x0800, 0x1000, 0x1800}`. -/
@[expose] def aColSep (sp : BitVec 64) (c : Fin 4) (dq : Dfrac) (col16 : Fin 4 → Poly16) : SepProp :=
  let base := sp + BitVec.ofNat 64 (0x29d0 + 0x0200 * c.val)
  ptsTo base dq (poly32Bytes (PolyVec128 (col16 0))) ∗
  ptsTo (base + 0x0800#64) dq (poly32Bytes (PolyVec128 (col16 1))) ∗
  ptsTo (base + 0x1000#64) dq (poly32Bytes (PolyVec128 (col16 2))) ∗
  ptsTo (base + 0x1800#64) dq (poly32Bytes (PolyVec128 (col16 3)))

/-- Uninitialized strided `4 × 512`-byte matrix column `c : Fin 4`. -/
@[expose] def aColUninit (sp : BitVec 64) (c : Fin 4) : SepProp :=
  let base := sp + BitVec.ofNat 64 (0x29d0 + 0x0200 * c.val)
  ptsToUninit base 512 ∗
  ptsToUninit (base + 0x0800#64) 512 ∗
  ptsToUninit (base + 0x1000#64) 512 ∗
  ptsToUninit (base + 0x1800#64) 512

theorem aMat16Sep_eq_cols (sp : BitVec 64) (dq : Dfrac) (aMat16 : Fin 4 → Fin 4 → Poly16) :
    (aMat16Sep sp dq aMat16 ⊢
      (aColSep sp 0 dq (fun r => aMat16 r 0) ∗ aColSep sp 1 dq (fun r => aMat16 r 1) ∗
       aColSep sp 2 dq (fun r => aMat16 r 2) ∗ aColSep sp 3 dq (fun r => aMat16 r 3))) ∧
    ((aColSep sp 0 dq (fun r => aMat16 r 0) ∗ aColSep sp 1 dq (fun r => aMat16 r 1) ∗
      aColSep sp 2 dq (fun r => aMat16 r 2) ∗ aColSep sp 3 dq (fun r => aMat16 r 3)) ⊢
      aMat16Sep sp dq aMat16) := by
  unfold aMat16Sep aColSep
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.mul_zero, Nat.add_zero, Nat.mul_one,
    BitVec.add_assoc]
  constructor <;> sep_perm

theorem aMatUninit_eq_cols (sp : BitVec 64) :
    (ptsToUninit (sp + 0x29d0#64) 0x2000 ⊢
      (aColUninit sp 0 ∗ aColUninit sp 1 ∗ aColUninit sp 2 ∗ aColUninit sp 3)) ∧
    ((aColUninit sp 0 ∗ aColUninit sp 1 ∗ aColUninit sp 2 ∗ aColUninit sp 3) ⊢
      ptsToUninit (sp + 0x29d0#64) 0x2000) := by
  have h16 :
      ptsToUninit (sp + 0x29d0#64) 0x2000 =
        (ptsToUninit (sp + 0x29d0#64) 512 ∗ ptsToUninit (sp + 0x2bd0#64) 512 ∗
         ptsToUninit (sp + 0x2dd0#64) 512 ∗ ptsToUninit (sp + 0x2fd0#64) 512 ∗
         ptsToUninit (sp + 0x31d0#64) 512 ∗ ptsToUninit (sp + 0x33d0#64) 512 ∗
         ptsToUninit (sp + 0x35d0#64) 512 ∗ ptsToUninit (sp + 0x37d0#64) 512 ∗
         ptsToUninit (sp + 0x39d0#64) 512 ∗ ptsToUninit (sp + 0x3bd0#64) 512 ∗
         ptsToUninit (sp + 0x3dd0#64) 512 ∗ ptsToUninit (sp + 0x3fd0#64) 512 ∗
         ptsToUninit (sp + 0x41d0#64) 512 ∗ ptsToUninit (sp + 0x43d0#64) 512 ∗
         ptsToUninit (sp + 0x45d0#64) 512 ∗ ptsToUninit (sp + 0x47d0#64) 512) := by
    rw [show (0x2000 : Nat) = 512 + (512 + (512 + (512 + (512 + (512 + (512 + (512 +
          (512 + (512 + (512 + (512 + (512 + (512 + (512 + 512)))))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [h16]
  unfold aColUninit
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.mul_zero, Nat.add_zero, Nat.mul_one,
    BitVec.add_assoc]
  constructor <;> sep_perm

/-! ## 2. Exact ELF Cut-Point Offsets & Register Invariants -/

/-- Outer column-loop back-edge header (`+0x023c`: reloads `x22/x26/x25/w28`, `cmp x1, #4; b.eq +0x376c`). -/
@[expose] def kgColHdrOff : BitVec 64 := 0x023c#64

/-- Outer column-loop body entry (`+0x025c`: `movi v0.2d, #0; mov x21, x1; ...`). -/
@[expose] def kgColBodyOff : BitVec 64 := 0x025c#64

/-- Offset right after `bl memset(x22 + 0x518, 0, 0x2c8)` (`+0x0a18`, 0 live SIMD regs). -/
@[expose] def kgPostK1Off : BitVec 64 := 0x0a18#64

/-- Entry of 4-lane × 21-chunk Rej1 (`+0x2034`). -/
@[expose] def kgRej1EntryOff : BitVec 64 := 0x2034#64

/-- Exit of 4-lane × 21-chunk Rej1 (`+0x2354`). -/
@[expose] def kgRej1ExitOff : BitVec 64 := 0x2354#64

/-- Entry of the extra-block `while !done` refill loop header (`+0x240c`). -/
@[expose] def kgRefillHdrOff : BitVec 64 := 0x240c#64

/-- Entry of `kgK6` inside the refill loop (`+0x2458`), used as the 2nd point for divergence. -/
@[expose] def kgRefillK6Off : BitVec 64 := 0x2458#64

/-- Entry of 4-lane × 7-chunk Rej2 (`+0x2dd4`). -/
@[expose] def kgRej2EntryOff : BitVec 64 := 0x2dd4#64

/-- Exit of 4-lane × 7-chunk Rej2 (`+0x30f4`). -/
@[expose] def kgRej2ExitOff : BitVec 64 := 0x30f4#64

/-- Entry of post-refill vector shift + 12×`memcpy` column write-back (`+0x31d0`). -/
@[expose] def kgPostRefillOff : BitVec 64 := 0x31d0#64

/-- GP register invariant at `+0x025c` (`kgColBodyOff`, entering column `c < 4`). -/
@[expose] def KgColRegs (pl : LinkPlacement) (sp : BitVec 64) (c : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧
  rb.x29 = sp + 0x63a0#64 ∧
  rb.x1 = BitVec.ofNat 64 c ∧
  rb.x19 = sp + 0x0950#64 ∧
  rb.x20 = pl.atomAddr keccakRcAtom.id ∧
  rb.x22 = sp + 0x5250#64 ∧
  rb.x23 = 544#64 ∧
  rb.x24 = sp + 0x61d0#64 ∧
  rb.x25 = sp + 0x5bd0#64 ∧
  rb.x26 = (sp + 0x5bd0#64) + 11#64 ∧
  rb.x27 = sp + 0x5cd8#64 ∧
  rb.x28 = 256#64

/-- Callee-saved GP register invariant at `+0x0a18` (`kgPostK1Off`, inside column `c < 4`). -/
@[expose] def KgMidRegs (pl : LinkPlacement) (sp : BitVec 64) (c : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧
  rb.x29 = sp + 0x63a0#64 ∧
  rb.x19 = sp + 0x0950#64 ∧
  rb.x20 = pl.atomAddr keccakRcAtom.id ∧
  rb.x21 = BitVec.ofNat 64 c ∧
  rb.x22 = sp + 0x5250#64 ∧
  rb.x23 = 544#64 ∧
  rb.x24 = sp + 0x61d0#64 ∧
  rb.x25 = sp + 0x5bd0#64 ∧
  rb.x26 = (sp + 0x5bd0#64) + 11#64 ∧
  rb.x27 = sp + 0x5cd8#64 ∧
  rb.x28 = 256#64

/-- GP register invariant at `+0x240c` (`kgRefillHdrOff`) and `+0x31d0` (`kgPostRefillOff`),
carrying `x1 = c + 1` in addition to `KgMidRegs`. -/
@[expose] def KgPostSqzRegs (pl : LinkPlacement) (sp : BitVec 64) (c : Nat) (rb : MachineRegs) : Prop :=
  KgMidRegs pl sp c rb ∧ rb.x1 = BitVec.ofNat 64 (c + 1)

/-- GP register invariant arriving at `+0x023c` (`kgColHdrOff`) after column write-back
(before `+0x023c..+0x0258` reloads `x22, x25, x26, x28`). -/
@[expose] def KgColEndRegs (pl : LinkPlacement) (sp : BitVec 64) (nextC : Nat) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧
  rb.x29 = sp + 0x63a0#64 ∧
  rb.x1 = BitVec.ofNat 64 nextC ∧
  rb.x19 = sp + 0x0950#64 ∧
  rb.x20 = pl.atomAddr keccakRcAtom.id ∧
  rb.x23 = 544#64 ∧
  rb.x24 = sp + 0x61d0#64 ∧
  rb.x27 = sp + 0x5cd8#64

/-! ## 3. Loop-Invariant Stack Spills (`[sp+0x0040..0x0110)`) & Exact Keccak Scratch Maps -/

/-- Exact loop-invariant `.rodata` vectors, pointer spills, scratch gaps (`[sp+0x0080..0x0088)` and
`[sp+0x00a0..0x00c0)`), and duplicated `rho` 64-bit lanes spanning `[sp + 0x0040 .. sp + 0x0110)`
(`0x00d0` B), established by the prologue and preserved across all 4 outer columns. -/
@[expose] def kgRowConsts (sp : BitVec 64) (rho : List (BitVec 8)) : SepProp :=
  ptsTo (sp + 0x0040#64) .full (leBytes128 0x00000000000000040000000000000000#128) ∗
  ptsTo (sp + 0x0050#64) .full (leBytes128 0x000000000000000000000000001f0300#128) ∗
  ptsTo (sp + 0x0060#64) .full (leBytes128 0x000000000000000000000000001f0200#128) ∗
  ptsTo (sp + 0x0070#64) .full (leBytes128 0x000000000000000000000000001f0100#128) ∗
  ptsToUninit (sp + 0x0080#64) 8 ∗
  ptsTo (sp + 0x0088#64) .full (leBytes64 ((sp + 0x5bd0#64) + 11#64)) ∗
  ptsTo (sp + 0x0090#64) .full (leBytes64 ((sp + 0x5250#64) + 11#64)) ∗
  ptsTo (sp + 0x0098#64) .full (leBytes64 (sp + 0x5358#64)) ∗
  ptsToUninit (sp + 0x00a0#64) 32 ∗
  ptsTo (sp + 0x00c0#64) .full (leBytes128 0xffffffffffffffffffffffffff0000ff#128) ∗
  ptsTo (sp + 0x00d0#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x00e0#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 16) ⟨0, by decide⟩))) ∗
  ptsTo (sp + 0x00f0#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨1, by decide⟩))) ∗
  ptsTo (sp + 0x0100#64) .full (leBytes128 (dup2x64 (lane64 (word128OfBytesLE rho 0) ⟨0, by decide⟩)))

private theorem bupd_ptsTo_leBytes128 (a : BitVec 64) (w : BitVec 128) :
    ptsTo a .full (leBytes128 w) ⊢ |==> ptsToUninit a 16 := by
  simpa using ptsTo_uninit_of_full a (leBytes128 w)

private theorem bupd_ptsTo_leBytes64 (a : BitVec 64) (w : BitVec 64) :
    ptsTo a .full (leBytes64 w) ⊢ |==> ptsToUninit a 8 := by
  simpa using ptsTo_uninit_of_full a (leBytes64 w)

private theorem bupd_sep_pair {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) := by
  have ha := Entails.trans (sepConj_mono_left P2 h1) (bupd_frame_r Q1 P2)
  have hb := Entails.trans (sepConj_mono_right Q1 h2) (bupd_frame_l Q1 Q2)
  have hc := Entails.trans ha (bupd_mono hb)
  rwa [bupd_trans] at hc

private theorem bupd_refl_sep (P : SepProp) : P ⊢ |==> P := AtomSep.bupd_intro P

/-- Demotes all loop-invariant spills in `kgRowConsts sp rho` to `ptsToUninit (sp + 0x0040#64) 0x00d0`. -/
theorem kgRowConsts_to_uninit (sp : BitVec 64) (rho : List (BitVec 8)) :
    kgRowConsts sp rho ⊢ |==> ptsToUninit (sp + 0x0040#64) 0x00d0 := by
  unfold kgRowConsts
  have hmerge :
      (ptsToUninit (sp + 0x0040#64) 16 ∗ ptsToUninit (sp + 0x0050#64) 16 ∗
       ptsToUninit (sp + 0x0060#64) 16 ∗ ptsToUninit (sp + 0x0070#64) 16 ∗
       ptsToUninit (sp + 0x0080#64) 8 ∗ ptsToUninit (sp + 0x0088#64) 8 ∗
       ptsToUninit (sp + 0x0090#64) 8 ∗ ptsToUninit (sp + 0x0098#64) 8 ∗
       ptsToUninit (sp + 0x00a0#64) 32 ∗ ptsToUninit (sp + 0x00c0#64) 16 ∗
       ptsToUninit (sp + 0x00d0#64) 16 ∗ ptsToUninit (sp + 0x00e0#64) 16 ∗
       ptsToUninit (sp + 0x00f0#64) 16 ∗ ptsToUninit (sp + 0x0100#64) 16) =
      ptsToUninit (sp + 0x0040#64) 0x00d0 := by
    rw [show (0x00d0 : Nat) = 16 + (16 + (16 + (16 + (8 + (8 + (8 + (8 + (32 + (16 + (16 + (16 + (16 + 16)))))))))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [← hmerge]
  exact bupd_sep_pair (bupd_ptsTo_leBytes128 _ _)
    (bupd_sep_pair (bupd_ptsTo_leBytes128 _ _)
    (bupd_sep_pair (bupd_ptsTo_leBytes128 _ _)
    (bupd_sep_pair (bupd_ptsTo_leBytes128 _ _)
    (bupd_sep_pair (bupd_refl_sep _)
    (bupd_sep_pair (bupd_ptsTo_leBytes64 _ _)
    (bupd_sep_pair (bupd_ptsTo_leBytes64 _ _)
    (bupd_sep_pair (bupd_ptsTo_leBytes64 _ _)
    (bupd_sep_pair (bupd_refl_sep _)
    (bupd_sep_pair (bupd_ptsTo_leBytes128 _ _)
    (bupd_sep_pair (bupd_ptsTo_leBytes128 _ _)
    (bupd_sep_pair (bupd_ptsTo_leBytes128 _ _)
    (bupd_sep_pair (bupd_ptsTo_leBytes128 _ _)
                   (bupd_ptsTo_leBytes128 _ _)))))))))))))

/-- Contiguous uninitialized Keccak spill window `[sp + 0x0110 .. sp + 0x0950)` (`132 × 16 = 0x0840` B). -/
@[expose] def kgScratchUninit (sp : BitVec 64) : SepProp :=
  ptsToUninit (sp + 0x0110#64) 0x0840

@[expose] def spDual (sp : BitVec 64) (off : Nat) (a b : KeccakState) (ln : Nat) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (dualLane a b ln))

@[expose] def spU16 (sp : BitVec 64) (off : Nat) : SepProp :=
  ptsToUninit (sp + BitVec.ofNat 64 off) 16

/-- Exact `132`-slot Keccak spill map at `+0x0a18` (`kgPostK1Off`, right after `bl memset`),
containing all `50` dual-lane outputs of `kgK0` (`s0_0, s1_0`) and `kgK1` (`s2_0, s3_0`) plus the
`82` uninitialized `16`-byte slots in `[sp + 0x0110 .. sp + 0x0950)`. -/
@[expose] def kgAfterK1Spills (sp : BitVec 64) (s0_0 s1_0 s2_0 s3_0 : KeccakState) : SepProp :=
  spDual sp 0x270 s2_0 s3_0 0 ∗ spDual sp 0x280 s2_0 s3_0 20 ∗ spDual sp 0x290 s2_0 s3_0 2 ∗ spDual sp 0x2a0 s2_0 s3_0 7 ∗
  spDual sp 0x2b0 s2_0 s3_0 3 ∗ spDual sp 0x2c0 s2_0 s3_0 9 ∗ spDual sp 0x2d0 s0_0 s1_0 0 ∗ spDual sp 0x2e0 s0_0 s1_0 18 ∗
  spDual sp 0x2f0 s0_0 s1_0 8 ∗ spDual sp 0x300 s0_0 s1_0 20 ∗ spDual sp 0x310 s2_0 s3_0 10 ∗ spDual sp 0x320 s2_0 s3_0 15 ∗
  spDual sp 0x330 s2_0 s3_0 11 ∗ spDual sp 0x340 s2_0 s3_0 17 ∗ spDual sp 0x350 s2_0 s3_0 12 ∗ spDual sp 0x360 s2_0 s3_0 18 ∗
  spDual sp 0x370 s2_0 s3_0 13 ∗ spDual sp 0x380 s0_0 s1_0 10 ∗ spDual sp 0x390 s0_0 s1_0 5 ∗ spDual sp 0x3a0 s0_0 s1_0 15 ∗
  spDual sp 0x3b0 s0_0 s1_0 16 ∗ spDual sp 0x3c0 s0_0 s1_0 11 ∗ spDual sp 0x3d0 s0_0 s1_0 17 ∗ spDual sp 0x3e0 s0_0 s1_0 2 ∗
  spDual sp 0x3f0 s0_0 s1_0 12 ∗ spDual sp 0x400 s0_0 s1_0 7 ∗ spDual sp 0x490 s2_0 s3_0 21 ∗ spDual sp 0x4a0 s0_0 s1_0 21 ∗
  spDual sp 0x510 s2_0 s3_0 5 ∗ spDual sp 0x520 s2_0 s3_0 6 ∗ spDual sp 0x5a0 s2_0 s3_0 1 ∗ spDual sp 0x5b0 s2_0 s3_0 8 ∗
  spDual sp 0x5c0 s0_0 s1_0 1 ∗ spDual sp 0x5d0 s0_0 s1_0 6 ∗ spDual sp 0x5e0 s0_0 s1_0 3 ∗ spDual sp 0x5f0 s0_0 s1_0 9 ∗
  spDual sp 0x620 s2_0 s3_0 16 ∗ spDual sp 0x630 s2_0 s3_0 19 ∗ spDual sp 0x640 s2_0 s3_0 14 ∗ spDual sp 0x650 s0_0 s1_0 13 ∗
  spDual sp 0x660 s0_0 s1_0 19 ∗ spDual sp 0x670 s0_0 s1_0 14 ∗ spDual sp 0x680 s2_0 s3_0 22 ∗ spDual sp 0x730 s2_0 s3_0 4 ∗
  spDual sp 0x7a0 s2_0 s3_0 23 ∗ spDual sp 0x7c0 s0_0 s1_0 23 ∗ spDual sp 0x7d0 s0_0 s1_0 4 ∗ spDual sp 0x860 s0_0 s1_0 22 ∗
  spDual sp 0x8e0 s2_0 s3_0 24 ∗ spDual sp 0x900 s0_0 s1_0 24 ∗ spU16 sp 0x110 ∗ spU16 sp 0x120 ∗
  spU16 sp 0x130 ∗ spU16 sp 0x140 ∗ spU16 sp 0x150 ∗ spU16 sp 0x160 ∗
  spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗ spU16 sp 0x1a0 ∗
  spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗ spU16 sp 0x1e0 ∗
  spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗ spU16 sp 0x210 ∗ spU16 sp 0x220 ∗
  spU16 sp 0x230 ∗ spU16 sp 0x240 ∗ spU16 sp 0x250 ∗ spU16 sp 0x260 ∗
  spU16 sp 0x410 ∗ spU16 sp 0x420 ∗ spU16 sp 0x430 ∗ spU16 sp 0x440 ∗
  spU16 sp 0x450 ∗ spU16 sp 0x460 ∗ spU16 sp 0x470 ∗ spU16 sp 0x480 ∗
  spU16 sp 0x4b0 ∗ spU16 sp 0x4c0 ∗ spU16 sp 0x4d0 ∗ spU16 sp 0x4e0 ∗
  spU16 sp 0x4f0 ∗ spU16 sp 0x500 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗
  spU16 sp 0x550 ∗ spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗
  spU16 sp 0x590 ∗ spU16 sp 0x600 ∗ spU16 sp 0x610 ∗ spU16 sp 0x690 ∗
  spU16 sp 0x6a0 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x6c0 ∗ spU16 sp 0x6d0 ∗
  spU16 sp 0x6e0 ∗ spU16 sp 0x6f0 ∗ spU16 sp 0x700 ∗ spU16 sp 0x710 ∗
  spU16 sp 0x720 ∗ spU16 sp 0x740 ∗ spU16 sp 0x750 ∗ spU16 sp 0x760 ∗
  spU16 sp 0x770 ∗ spU16 sp 0x780 ∗ spU16 sp 0x790 ∗ spU16 sp 0x7b0 ∗
  spU16 sp 0x7e0 ∗ spU16 sp 0x7f0 ∗ spU16 sp 0x800 ∗ spU16 sp 0x810 ∗
  spU16 sp 0x820 ∗ spU16 sp 0x830 ∗ spU16 sp 0x840 ∗ spU16 sp 0x850 ∗
  spU16 sp 0x870 ∗ spU16 sp 0x880 ∗ spU16 sp 0x890 ∗ spU16 sp 0x8a0 ∗
  spU16 sp 0x8b0 ∗ spU16 sp 0x8c0 ∗ spU16 sp 0x8d0 ∗ spU16 sp 0x8f0 ∗
  spU16 sp 0x910 ∗ spU16 sp 0x920 ∗ spU16 sp 0x930 ∗ spU16 sp 0x940

/-- Exact `27`-register SIMD state at the refill loop header `+0x240c` (`kgRefillHdrOff`). -/
@[expose] def kgExtraHdrVState (rb : MachineRegs) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : Prop :=
  rb.simd.v0 = dualLane p01_0 p01_1 22 ∧ rb.simd.v1 = dualLane p01_0 p01_1 0 ∧ rb.simd.v2 = dualLane p23_0 p23_1 12 ∧
  rb.simd.v3 = dualLane p01_0 p01_1 4 ∧ rb.simd.v4 = dualLane p01_0 p01_1 10 ∧ rb.simd.v5 = dualLane p01_0 p01_1 20 ∧
  rb.simd.v6 = dualLane p01_0 p01_1 23 ∧ rb.simd.v7 = dualLane p01_0 p01_1 9 ∧ rb.simd.v8 = dualLane p01_0 p01_1 1 ∧
  rb.simd.v9 = dualLane p01_0 p01_1 8 ∧ rb.simd.v11 = dualLane p23_0 p23_1 14 ∧ rb.simd.v13 = dualLane p01_0 p01_1 24 ∧
  rb.simd.v14 = dualLane p01_0 p01_1 13 ∧ rb.simd.v15 = dualLane p01_0 p01_1 2 ∧ rb.simd.v16 = dualLane p01_0 p01_1 17 ∧
  rb.simd.v17 = dualLane p01_0 p01_1 16 ∧ rb.simd.v18 = dualLane p23_0 p23_1 20 ∧ rb.simd.v20 = dualLane p23_0 p23_1 13 ∧
  rb.simd.v21 = dualLane p23_0 p23_1 19 ∧ rb.simd.v22 = dualLane p01_0 p01_1 7 ∧ rb.simd.v23 = dualLane p23_0 p23_1 22 ∧
  rb.simd.v25 = dualLane p01_0 p01_1 11 ∧ rb.simd.v26 = dualLane p01_0 p01_1 12 ∧ rb.simd.v28 = dualLane p01_0 p01_1 18 ∧
  rb.simd.v29 = dualLane p01_0 p01_1 21 ∧ rb.simd.v30 = dualLane p23_0 p23_1 6 ∧ rb.simd.v31 = dualLane p23_0 p23_1 21

/-- Exact `132`-slot Keccak spill map at the refill loop header `+0x240c` (`43` live `spDual` slots
plus `89` uninitialized `16`-byte slots in `[sp + 0x0110 .. sp + 0x0950)`). -/
@[expose] def kgExtraHdrSpills (sp : BitVec 64) (p01_0 p01_1 p23_0 p23_1 : KeccakState) : SepProp :=
  spDual sp 0x420 p01_0 p01_1 20 ∗ spDual sp 0x430 p01_0 p01_1 0 ∗ spDual sp 0x440 p01_0 p01_1 16 ∗ spDual sp 0x450 p23_0 p23_1 0 ∗
  spDual sp 0x460 p01_0 p01_1 10 ∗ spDual sp 0x470 p01_0 p01_1 11 ∗ spDual sp 0x480 p01_0 p01_1 8 ∗ spDual sp 0x4a0 p01_0 p01_1 21 ∗
  spDual sp 0x680 p23_0 p23_1 22 ∗ spDual sp 0x690 p01_0 p01_1 5 ∗ spDual sp 0x6a0 p23_0 p23_1 17 ∗ spDual sp 0x6c0 p23_0 p23_1 18 ∗
  spDual sp 0x6d0 p01_0 p01_1 17 ∗ spDual sp 0x6e0 p01_0 p01_1 6 ∗ spDual sp 0x6f0 p01_0 p01_1 12 ∗ spDual sp 0x700 p01_0 p01_1 18 ∗
  spDual sp 0x710 p01_0 p01_1 14 ∗ spDual sp 0x740 p23_0 p23_1 15 ∗ spDual sp 0x750 p23_0 p23_1 16 ∗ spDual sp 0x760 p23_0 p23_1 7 ∗
  spDual sp 0x770 p23_0 p23_1 8 ∗ spDual sp 0x790 p23_0 p23_1 11 ∗ spDual sp 0x7a0 p23_0 p23_1 23 ∗ spDual sp 0x7c0 p01_0 p01_1 23 ∗
  spDual sp 0x7e0 p23_0 p23_1 2 ∗ spDual sp 0x7f0 p01_0 p01_1 15 ∗ spDual sp 0x800 p01_0 p01_1 1 ∗ spDual sp 0x810 p23_0 p23_1 10 ∗
  spDual sp 0x820 p23_0 p23_1 1 ∗ spDual sp 0x830 p01_0 p01_1 19 ∗ spDual sp 0x840 p01_0 p01_1 7 ∗ spDual sp 0x850 p01_0 p01_1 13 ∗
  spDual sp 0x860 p01_0 p01_1 22 ∗ spDual sp 0x870 p23_0 p23_1 3 ∗ spDual sp 0x880 p23_0 p23_1 5 ∗ spDual sp 0x8d0 p01_0 p01_1 9 ∗
  spDual sp 0x8e0 p23_0 p23_1 24 ∗ spDual sp 0x8f0 p01_0 p01_1 3 ∗ spDual sp 0x900 p01_0 p01_1 24 ∗ spDual sp 0x910 p23_0 p23_1 9 ∗
  spDual sp 0x920 p23_0 p23_1 4 ∗ spDual sp 0x930 p01_0 p01_1 2 ∗ spDual sp 0x940 p01_0 p01_1 4 ∗ spU16 sp 0x110 ∗
  spU16 sp 0x120 ∗ spU16 sp 0x130 ∗ spU16 sp 0x140 ∗ spU16 sp 0x150 ∗
  spU16 sp 0x160 ∗ spU16 sp 0x170 ∗ spU16 sp 0x180 ∗ spU16 sp 0x190 ∗
  spU16 sp 0x1a0 ∗ spU16 sp 0x1b0 ∗ spU16 sp 0x1c0 ∗ spU16 sp 0x1d0 ∗
  spU16 sp 0x1e0 ∗ spU16 sp 0x1f0 ∗ spU16 sp 0x200 ∗ spU16 sp 0x210 ∗
  spU16 sp 0x220 ∗ spU16 sp 0x230 ∗ spU16 sp 0x240 ∗ spU16 sp 0x250 ∗
  spU16 sp 0x260 ∗ spU16 sp 0x270 ∗ spU16 sp 0x280 ∗ spU16 sp 0x290 ∗
  spU16 sp 0x2a0 ∗ spU16 sp 0x2b0 ∗ spU16 sp 0x2c0 ∗ spU16 sp 0x2d0 ∗
  spU16 sp 0x2e0 ∗ spU16 sp 0x2f0 ∗ spU16 sp 0x300 ∗ spU16 sp 0x310 ∗
  spU16 sp 0x320 ∗ spU16 sp 0x330 ∗ spU16 sp 0x340 ∗ spU16 sp 0x350 ∗
  spU16 sp 0x360 ∗ spU16 sp 0x370 ∗ spU16 sp 0x380 ∗ spU16 sp 0x390 ∗
  spU16 sp 0x3a0 ∗ spU16 sp 0x3b0 ∗ spU16 sp 0x3c0 ∗ spU16 sp 0x3d0 ∗
  spU16 sp 0x3e0 ∗ spU16 sp 0x3f0 ∗ spU16 sp 0x400 ∗ spU16 sp 0x410 ∗
  spU16 sp 0x490 ∗ spU16 sp 0x4b0 ∗ spU16 sp 0x4c0 ∗ spU16 sp 0x4d0 ∗
  spU16 sp 0x4e0 ∗ spU16 sp 0x4f0 ∗ spU16 sp 0x500 ∗ spU16 sp 0x510 ∗
  spU16 sp 0x520 ∗ spU16 sp 0x530 ∗ spU16 sp 0x540 ∗ spU16 sp 0x550 ∗
  spU16 sp 0x560 ∗ spU16 sp 0x570 ∗ spU16 sp 0x580 ∗ spU16 sp 0x590 ∗
  spU16 sp 0x5a0 ∗ spU16 sp 0x5b0 ∗ spU16 sp 0x5c0 ∗ spU16 sp 0x5d0 ∗
  spU16 sp 0x5e0 ∗ spU16 sp 0x5f0 ∗ spU16 sp 0x600 ∗ spU16 sp 0x610 ∗
  spU16 sp 0x620 ∗ spU16 sp 0x630 ∗ spU16 sp 0x640 ∗ spU16 sp 0x650 ∗
  spU16 sp 0x660 ∗ spU16 sp 0x670 ∗ spU16 sp 0x6b0 ∗ spU16 sp 0x720 ∗
  spU16 sp 0x730 ∗ spU16 sp 0x780 ∗ spU16 sp 0x7b0 ∗ spU16 sp 0x7d0 ∗
  spU16 sp 0x890 ∗ spU16 sp 0x8a0 ∗ spU16 sp 0x8b0 ∗ spU16 sp 0x8c0

/-! ## 4. Independent Segment Contracts -/

/-- `+0x0044 → +0x025c`: Header setup (`kgHeaderSep`), zero-init of `sHat`/`aMat`/`tHat`,
Round-3 `SHA3-512(d)`, loop-invariant `.rodata`/`rho` spills (`kgRowConsts sp rho`), and branch
directly to `kgColBodyOff` (`+0x025c`) with `KgColRegs pl sp 0 rb0`. No termination hypothesis. -/
structure KgSamplePrologueSpec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl) (_hk : KeccakNeonContracts pl)
      {dqSeed : Dfrac} {sp seedPtr outPtr : BitVec 64} {remCap : Nat}
      {seed : List.Vector (BitVec 8) 64}
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hrem : 1136 ≤ remCap)
      (_hrb_sp : rb.sp = sp) (_hrb_fp : rb.x29 = sp + 0x63a0#64)
      (_hrb_x0 : rb.x0 = outPtr) (_hrb_x1 : rb.x1 = seedPtr)
      (_hcont :
        let g := sha3_512List (seed.toList.take 32)
        let rho := g.take 32
        let sigma := (g.drop 32).take 32
        ∀ rb0 : MachineRegs,
          KgColRegs pl sp 0 rb0 →
          Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColBodyOff)
            (KyberKeyGenLoadedCtx pl ∗ regsOwn rb0 ∗ StackBelow sp remCap ∗
             ptsTo seedPtr dqSeed seed.toList ∗
             kgHeaderSep sp seedPtr outPtr rho ∗
             kgRowConsts sp rho ∗
             kgScratchUninit sp ∗
             ptsToUninit (sp + 0x0950#64) 0x0880 ∗
             ptsToUninit (sp + 0x11d0#64) 0x1800 ∗
             ptsToUninit (sp + 0x29d0#64) 0x2000 ∗
             ptsTo (sp + 0x49d0#64) .full (List.replicate 0x0800 0#8) ∗
             ptsToUninit (sp + 0x51d0#64) 0x0020 ∗
             ptsTo (sp + 0x51f0#64) .full sigma ∗
             ptsToUninit (sp + 0x5210#64) 0x1150 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + 0x0044#64)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp remCap ∗
         ptsTo seedPtr dqSeed seed.toList ∗ ptsToUninit sp 0x6360 ∗ R) post

/-- `+0x2034 → +0x2354`: Standalone 4-lane × 21-chunk (`504`-B/lane) vectorized rejection
sampling pass (Rej1), preserving `RejWrapKeep rb rb'`. -/
structure KgSampleRej1Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {sp : BitVec 64} {dq : Dfrac} {b0 b1 b2 b3 : List (BitVec 8)}
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hb0 : b0.length = 504) (_hb1 : b1.length = 504)
      (_hb2 : b2.length = 504) (_hb3 : b3.length = 504)
      (_hsp : rb.sp = sp) (_hx8 : rb.x8 = 0#64)
      (_hx9 : rb.x9 = (sp + 0x5250#64) + 11#64)
      (_hx19 : rb.x19 = sp + 0x0950#64) (_hx23 : rb.x23 = 544#64)
      (_hx24 : rb.x24 = sp + 0x61d0#64)
      (_hcont : ∀ rb' : MachineRegs,
        let r0 := rejChunksFoldPure b0 21 0 (List.replicate 272 0#16)
        let r1 := rejChunksFoldPure b1 21 0 (List.replicate 272 0#16)
        let r2 := rejChunksFoldPure b2 21 0 (List.replicate 272 0#16)
        let r3 := rejChunksFoldPure b3 21 0 (List.replicate 272 0#16)
        RejWrapKeep rb rb' →
        RejSlotRawInv (parseRej12Candidates b0) r0.1 r0.2 →
        RejSlotRawInv (parseRej12Candidates b1) r1.1 r1.2 →
        RejSlotRawInv (parseRej12Candidates b2) r2.1 r2.2 →
        RejSlotRawInv (parseRej12Candidates b3) r3.1 r3.2 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRej1ExitOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
           cnts4 (sp + 0x61d0#64) r0.1 r1.1 r2.1 r3.1 ∗
           sqz4 (sp + 0x5250#64) 504 dq b0 b1 b2 b3 ∗
           slots4 (sp + 0x0950#64) r0.2 r1.2 r2.2 r3.2 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRej1EntryOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
         cnts4 (sp + 0x61d0#64) 0 0 0 0 ∗
         sqz4 (sp + 0x5250#64) 504 dq b0 b1 b2 b3 ∗
         slots4 (sp + 0x0950#64)
           (List.replicate 272 0#16) (List.replicate 272 0#16)
           (List.replicate 272 0#16) (List.replicate 272 0#16) ∗ R) post

/-- `+0x2dd4 → +0x30f4`: Standalone 4-lane × 7-chunk (`168`-B/lane) incremental vectorized
rejection sampling pass (Rej2), preserving `RejWrapKeep rb rb'`. -/
structure KgSampleRej2Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      {sp : BitVec 64} {dq : Dfrac} {b0 b1 b2 b3 : List (BitVec 8)}
      {cands0 cands1 cands2 cands3 : List Nat}
      {s0 s1 s2 s3 : Nat} {hws0 hws1 hws2 hws3 : List (BitVec 16)}
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hb0 : b0.length = 168) (_hb1 : b1.length = 168)
      (_hb2 : b2.length = 168) (_hb3 : b3.length = 168)
      (_hs0 : s0 ≤ 256) (_hs1 : s1 ≤ 256) (_hs2 : s2 ≤ 256) (_hs3 : s3 ≤ 256)
      (_hi0 : RejSlotRawInv cands0 s0 hws0) (_hi1 : RejSlotRawInv cands1 s1 hws1)
      (_hi2 : RejSlotRawInv cands2 s2 hws2) (_hi3 : RejSlotRawInv cands3 s3 hws3)
      (_hsp : rb.sp = sp) (_hx10 : rb.x10 = 0#64)
      (_hx8 : rb.x8 = (sp + 0x5bd0#64) + 11#64)
      (_hx19 : rb.x19 = sp + 0x0950#64) (_hx23 : rb.x23 = 544#64)
      (_hx24 : rb.x24 = sp + 0x61d0#64)
      (_hcont : ∀ rb' : MachineRegs,
        let r0 := rejChunksFoldPure b0 7 s0 hws0
        let r1 := rejChunksFoldPure b1 7 s1 hws1
        let r2 := rejChunksFoldPure b2 7 s2 hws2
        let r3 := rejChunksFoldPure b3 7 s3 hws3
        RejWrapKeep rb rb' →
        RejSlotRawInv (cands0 ++ parseRej12Candidates b0) r0.1 r0.2 →
        RejSlotRawInv (cands1 ++ parseRej12Candidates b1) r1.1 r1.2 →
        RejSlotRawInv (cands2 ++ parseRej12Candidates b2) r2.1 r2.2 →
        RejSlotRawInv (cands3 ++ parseRej12Candidates b3) r3.1 r3.2 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRej2ExitOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
           cnts4 (sp + 0x61d0#64) r0.1 r1.1 r2.1 r3.1 ∗
           sqz4 (sp + 0x5bd0#64) 168 dq b0 b1 b2 b3 ∗
           slots4 (sp + 0x0950#64) r0.2 r1.2 r2.2 r3.2 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRej2EntryOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
         cnts4 (sp + 0x61d0#64) s0 s1 s2 s3 ∗
         sqz4 (sp + 0x5bd0#64) 168 dq b0 b1 b2 b3 ∗
         slots4 (sp + 0x0950#64) hws0 hws1 hws2 hws3 ∗ R) post

/-- `+0x025c → +0x0a18`: Column init (`cnts4 := 0`, `memset(sp+0x950, 0, 0x880)`), dual-lane
absorb for `(rho, c, 0..3)`, `kgK0` + `kgK1`, and `memset` (`+0x0a14`), exiting with `KgMidRegs` and
`kgAfterK1Spills`. -/
structure KgSampleKeccak1Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl)
      {sp : BitVec 64} {rho : List (BitVec 8)} {c : Nat}
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hc : c < 4) (_hrho : rho.length = 32)
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hcol : KgColRegs pl sp c rb)
      (_hcont :
        let s0_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0)
        let s1_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1)
        let s2_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2)
        let s3_0 := keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3)
        ∀ rb1 : MachineRegs,
          KgMidRegs pl sp c rb1 →
          Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostK1Off)
            (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗
             kgRowConsts sp rho ∗
             kgAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗
             ptsTo (sp + 0x0950#64) .full (List.replicate 0x0880 0#8) ∗
             ptsToUninit (sp + 0x5250#64) 2016 ∗
             cnts4 (sp + 0x61d0#64) 0 0 0 0 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColBodyOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
         kgRowConsts sp rho ∗
         kgScratchUninit sp ∗
         ptsToUninit (sp + 0x0950#64) 0x0880 ∗
         ptsToUninit (sp + 0x5250#64) 2016 ∗
         ptsToUninit (sp + 0x61d0#64) 32 ∗ R) post

/-- `+0x0a18 → +0x31d0 | +0x240c`: `kgK2..kgK5`, 3-block rate unpack (`4 × 504` B),
Rej1 (`_hrej1`), and clamp1/done check branching to `+0x31d0` (all 4 lanes ≥ 256) or `+0x240c`
(refill header with `kgExtraHdrVState`/`kgExtraHdrSpills`), preserving 8 initialized header bytes at
`sp + 0x5250` for the post-refill `520`-byte `memcpy`s. -/
structure KgSampleKeccak2Spec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl) (_hrej1 : KgSampleRej1Spec)
      {sp : BitVec 64} {rho : List (BitVec 8)} {c : Nat}
      {s0_0 s1_0 s2_0 s3_0 : KeccakState}
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hc : c < 4) (_hrho : rho.length = 32)
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0))
      (_hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1))
      (_hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2))
      (_hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3))
      (_hmid : KgMidRegs pl sp c rb)
      (_hcontDone : ∀ (rb' : MachineRegs) (hdr8 : List (BitVec 8))
          (h0 h1 h2 h3 : List (BitVec 16)),
        hdr8.length = 8 →
        KgPostSqzRegs pl sp c rb' →
        RowClampedInv rho c 0 256 256 256 256 h0 h1 h2 h3 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
           kgRowConsts sp rho ∗
           kgScratchUninit sp ∗
           slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗
           ptsToUninit (sp + 0x5258#64) 2008 ∗
           cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗ R) post)
      (_hcontMore : ∀ (rb' : MachineRegs) (hdr8 : List (BitVec 8))
          (d0 d1 d2 d3 : Nat) (h0 h1 h2 h3 : List (BitVec 16)),
        let p0 := keccakPermuteN 2 s0_0
        let p1 := keccakPermuteN 2 s1_0
        let p2 := keccakPermuteN 2 s2_0
        let p3 := keccakPermuteN 2 s3_0
        hdr8.length = 8 →
        KgPostSqzRegs pl sp c rb' →
        kgExtraHdrVState rb' p0 p1 p2 p3 →
        (d0 < 256 ∨ d1 < 256 ∨ d2 < 256 ∨ d3 < 256) →
        RowClampedInv rho c 0 d0 d1 d2 d3 h0 h1 h2 h3 →
        Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
          (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
           kgRowConsts sp rho ∗
           kgExtraHdrSpills sp p0 p1 p2 p3 ∗
           slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
           ptsTo (sp + 0x5250#64) .full hdr8 ∗
           ptsToUninit (sp + 0x5258#64) 2008 ∗
           cnts4 (sp + 0x61d0#64) d0 d1 d2 d3 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostK1Off)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
         kgRowConsts sp rho ∗
         kgAfterK1Spills sp s0_0 s1_0 s2_0 s3_0 ∗
         ptsTo (sp + 0x0950#64) .full (List.replicate 0x0880 0#8) ∗
         ptsToUninit (sp + 0x5250#64) 2016 ∗
         cnts4 (sp + 0x61d0#64) 0 0 0 0 ∗ R) post

/-- `+0x240c → +0x2458 → (+0x31d0 | +0x240c)`: Single extra-block refill iteration split at
`kgRefillK6Off` (`+0x2458`) with an opaque mid-state `(MidV, MidSpills)` shared by
`KyberKeyGenSampleTop` and `KyberKeyGenSampleDiv` (two-point divergence loop
`+0x240c ↔ +0x2458`). -/
structure KgSampleKeccak3Spec : Prop where
  refill_split :
    ∃ (MidV : MachineRegs → KeccakState → KeccakState → KeccakState → KeccakState → Prop)
      (MidSpills : BitVec 64 → KeccakState → KeccakState → KeccakState → KeccakState → SepProp),
      -- Part 1 (`preK6`, `+0x240c → +0x2458`): 19-instruction spill/register prep before `kgK6`.
      (∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
          {sp : BitVec 64} {c : Nat} {p0 p1 p2 p3 : KeccakState}
          {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
          (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
          (_hps : KgPostSqzRegs pl sp c rb)
          (_hv : kgExtraHdrVState rb p0 p1 p2 p3)
          (_hcont : ∀ rbM : MachineRegs,
            KgPostSqzRegs pl sp c rbM →
            MidV rbM p0 p1 p2 p3 →
            Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off)
              (KyberKeyGenLoadedCtx pl ∗ regsOwn rbM ∗
               MidSpills sp p0 p1 p2 p3 ∗ R) post),
          Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
            (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
             kgExtraHdrSpills sp p0 p1 p2 p3 ∗ R) post) ∧
      -- Part 2 (`postK6`, `+0x2458 → +0x31d0 | +0x240c`): `kgK6..kgK7` + 1-block unpack + Rej2 + clamp2.
      (∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
          (_hpl : KyberKeyGenPlacement pl) (_hrej2 : KgSampleRej2Spec)
          {sp : BitVec 64} {rho : List (BitVec 8)} {c extra d0 d1 d2 d3 : Nat}
          {h0 h1 h2 h3 : List (BitVec 16)}
          {s0_0 s1_0 s2_0 s3_0 : KeccakState}
          {rbM : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
          (_hc : c < 4) (_hrho : rho.length = 32)
          (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
          (_hs0 : s0_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 0))
          (_hs1 : s1_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 1))
          (_hs2 : s2_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 2))
          (_hs3 : s3_0 = keccakAbsorb 21 0x1f#8 (shake128Seed rho c 3))
          (_hps : KgPostSqzRegs pl sp c rbM)
          (_hvM : MidV rbM
            (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
            (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0))
          (_hinv : RowClampedInv rho c extra d0 d1 d2 d3 h0 h1 h2 h3)
          (_hcontDone : ∀ (rb' : MachineRegs) (h0' h1' h2' h3' : List (BitVec 16)),
            KgPostSqzRegs pl sp c rb' →
            RowClampedInv rho c (extra + 1) 256 256 256 256 h0' h1' h2' h3' →
            Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
              (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
               kgScratchUninit sp ∗
               slots4 (sp + 0x0950#64) h0' h1' h2' h3' ∗
               ptsToUninit (sp + 0x5bd0#64) 672 ∗
               cnts4 (sp + 0x61d0#64) 256 256 256 256 ∗ R) post)
          (_hcontMore : ∀ (rb' : MachineRegs) (d0' d1' d2' d3' : Nat)
              (h0' h1' h2' h3' : List (BitVec 16)),
            let p0' := keccakPermuteN ((extra + 1) + 2) s0_0
            let p1' := keccakPermuteN ((extra + 1) + 2) s1_0
            let p2' := keccakPermuteN ((extra + 1) + 2) s2_0
            let p3' := keccakPermuteN ((extra + 1) + 2) s3_0
            KgPostSqzRegs pl sp c rb' →
            kgExtraHdrVState rb' p0' p1' p2' p3' →
            (d0' < 256 ∨ d1' < 256 ∨ d2' < 256 ∨ d3' < 256) →
            RowClampedInv rho c (extra + 1) d0' d1' d2' d3' h0' h1' h2' h3' →
            Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillHdrOff)
              (KyberKeyGenLoadedCtx pl ∗ regsOwn rb' ∗
               kgExtraHdrSpills sp p0' p1' p2' p3' ∗
               slots4 (sp + 0x0950#64) h0' h1' h2' h3' ∗
               ptsToUninit (sp + 0x5bd0#64) 672 ∗
               cnts4 (sp + 0x61d0#64) d0' d1' d2' d3' ∗ R) post),
          Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgRefillK6Off)
            (KyberKeyGenLoadedCtx pl ∗ regsOwn rbM ∗
             MidSpills sp
               (keccakPermuteN (extra + 2) s0_0) (keccakPermuteN (extra + 2) s1_0)
               (keccakPermuteN (extra + 2) s2_0) (keccakPermuteN (extra + 2) s3_0) ∗
             slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
             ptsToUninit (sp + 0x5bd0#64) 672 ∗
             cnts4 (sp + 0x61d0#64) d0 d1 d2 d3 ∗ R) post)

/-- `+0x31d0 → +0x023c`: Post-refill vector shift (`+0x31d0..+0x35e8`), 12×`memcpy`
column write-back into `aColSep sp c` (`+0x35ec..+0x3764`), and unconditional jump `b +0x023c`
establishing `KgColEndRegs pl sp (c.val + 1)` and `Col4Represents col16 aMat c`. -/
structure KgSampleRowSpec : Prop where
  run :
    ∀ {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
      (_hpl : KyberKeyGenPlacement pl)
      {sp : BitVec 64} {rho hdr8 : List (BitVec 8)} (c : Fin 4) {extra : Nat}
      {h0 h1 h2 h3 : List (BitVec 16)}
      {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
      (_hrho : rho.length = 32) (_hhdr : hdr8.length = 8)
      (_hsp16 : sp.toNat % 16 = 0) (_hsp_bnd : sp.toNat + 0x6400 ≤ 2 ^ 64)
      (_hps : KgPostSqzRegs pl sp c.val rb)
      (_hinv : RowClampedInv rho c.val extra 256 256 256 256 h0 h1 h2 h3)
      (_hcont :
        let aMat := sampleMatrixWith sampleNtt 4 rho true
        ∀ (rb1 : MachineRegs) (col16 : Fin 4 → Poly16),
          KgColEndRegs pl sp (c.val + 1) rb1 →
          Col4Represents col16 aMat c →
          Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgColHdrOff)
            (KyberKeyGenLoadedCtx pl ∗ regsOwn rb1 ∗
             kgRowConsts sp rho ∗
             ptsToUninit (sp + 0x0950#64) 0x0880 ∗
             ptsToUninit (sp + 0x5250#64) 0x0208 ∗
             ptsToUninit (sp + 0x5bd0#64) 0x0208 ∗
             aColSep sp c .full col16 ∗ R) post),
      Reaches onExit (pl.atomAddr kyberKeyGenNeonAtom.id + kgPostRefillOff)
        (KyberKeyGenLoadedCtx pl ∗ regsOwn rb ∗
         kgRowConsts sp rho ∗
         slots4 (sp + 0x0950#64) h0 h1 h2 h3 ∗
         ptsTo (sp + 0x5250#64) .full hdr8 ∗
         ptsToUninit (sp + 0x5258#64) 0x0200 ∗
         ptsToUninit (sp + 0x5bd0#64) 0x0208 ∗
         aColUninit sp c ∗ R) post

end LibsignalBinary.Proofs.Crypto.MlKem.KyberKeyGenSampleBase
