/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import

/-!
# Shared Cut States & Loop Invariants for Binomial NTT `8h` (`FromSeedNtt8hBase`)

Loop-invariant GPR bundles (`SLoopInv`, `ELoopInv`), `15`-slot stack scratch bundle (`nttScratch15`),
and 4-chunk cut states (`cut1aSimd`, `cut1aSc15`, `cut1bSc15`, `cut2aSimdS`, `cut2aSimdE`,
`cut2aSc15`, `cut2aOut`) for `generate_keypair_compressed` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase

open Arm64 (leBytes128)
open Carbon (SepProp MachineRegs SimdRegs ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (vecSlotsFrom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdMul8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (simdMontMul8h)

/-! ## 1. Loop-Invariant GPR Bundles (`SLoopInv`, `ELoopInv`) -/

/-- Loop-invariant GPR constants live throughout the 3-iteration `sHat` loop (`+0x37f8 .. +0x4dc8`). -/
structure SLoopInv (sp zetaAddr : BitVec 64) (rb : MachineRegs) : Prop where
  hsp  : rb.sp  = sp
  hx29 : rb.x29 = sp + 0x7550#64
  hx0  : rb.x0  = 0x4ebf#64
  hx6  : rb.x6  = 0x53be#64
  hx7  : rb.x7  = 0x997e#64
  hx10 : rb.x10 = 0xf9fa#64
  hx11 : rb.x11 = 0x47fa#64
  hx12 : rb.x12 = 0x019b#64
  hx13 : rb.x13 = 0x229b#64
  hx14 : rb.x14 = 0x6833#64
  hx15 : rb.x15 = 0xf9dd#64
  hx16 : rb.x16 = 0xc0dd#64
  hx17 : rb.x17 = 0xf301#64
  hx18 : rb.x18 = zetaAddr + 0x80#64
  hx19 : rb.x19 = sp + 0x4410#64
  hx20 : rb.x20 = 0xfd57#64
  hx21 : rb.x21 = 0x9257#64
  hx22 : rb.x22 = zetaAddr
  hx23 : rb.x23 = 0x03f9#64
  hx24 : rb.x24 = 0x5ef9#64
  hx25 : rb.x25 = 0x02dc#64
  hx27 : rb.x27 = 0xd6dc#64
  hx28 : rb.x28 = 0x0260#64
  hx30 : rb.x30 = 0x2260#64

/-- Loop-invariant GPR constants live throughout the 3-iteration `eHat` loop (`+0x500c .. +0x65d0`). -/
structure ELoopInv (sp zetaAddr : BitVec 64) (rb : MachineRegs) : Prop where
  hsp  : rb.sp  = sp
  hx29 : rb.x29 = sp + 0x7550#64
  hx3  : rb.x3  = 0xfbb2#64
  hx4  : rb.x4  = 0xf9be#64
  hx5  : rb.x5  = 0x53be#64
  hx6  : rb.x6  = 0x997e#64
  hx7  : rb.x7  = 0xfd57#64
  hx10 : rb.x10 = 0x019b#64
  hx11 : rb.x11 = 0x229b#64
  hx12 : rb.x12 = 0x6833#64
  hx13 : rb.x13 = 0xf9dd#64
  hx14 : rb.x14 = 0xc0dd#64
  hx15 : rb.x15 = 0xf301#64
  hx16 : rb.x16 = 0x4ebf#64
  hx19 : rb.x19 = 0x47fa#64
  hx20 : rb.x20 = sp + 0x2730#64
  hx21 : rb.x21 = 0x9257#64
  hx22 : rb.x22 = zetaAddr
  hx23 : rb.x23 = 0x03f9#64
  hx24 : rb.x24 = 0x5ef9#64
  hx25 : rb.x25 = 0x02dc#64
  hx26 : rb.x26 = 0xd6dc#64
  hx27 : rb.x27 = 0x0260#64
  hx28 : rb.x28 = 0x2260#64
  hx30 : rb.x30 = 0xf9fa#64

/-! ## 2. `15`-Slot Stack Scratch Sub-Bundle (`0x670..0x720, 0x740..0x760`) -/

structure NttSc15 where
  q00 : BitVec 128
  q01 : BitVec 128
  q02 : BitVec 128
  q03 : BitVec 128
  q04 : BitVec 128
  q05 : BitVec 128
  q06 : BitVec 128
  q07 : BitVec 128
  q08 : BitVec 128
  q09 : BitVec 128
  q10 : BitVec 128
  q11 : BitVec 128
  q12 : BitVec 128
  q13 : BitVec 128
  q14 : BitVec 128

@[expose] def nttScratch15 (sp : BitVec 64) (sc : NttSc15) : SepProp :=
  ptsTo (sp + 0x670#64) .full (leBytes128 sc.q00) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 sc.q01) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 sc.q02) ∗
  ptsTo (sp + 0x6a0#64) .full (leBytes128 sc.q03) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 sc.q04) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 sc.q05) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 sc.q06) ∗
  ptsTo (sp + 0x6e0#64) .full (leBytes128 sc.q07) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 sc.q08) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 sc.q09) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 sc.q10) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 sc.q11) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 sc.q12) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 sc.q13) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 sc.q14)

@[expose] def nttUnused8 (sp : BitVec 64) (s23 : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x600#64) .full (leBytes128 (s23 0)) ∗
  ptsTo (sp + 0x610#64) .full (leBytes128 (s23 1)) ∗
  ptsTo (sp + 0x620#64) .full (leBytes128 (s23 2)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (s23 3)) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (s23 4)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (s23 5)) ∗
  ptsTo (sp + 0x660#64) .full (leBytes128 (s23 6)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (s23 19))

@[expose] def initSc15 (s23 : Fin 32 → BitVec 128) : NttSc15 where
  q00 := s23 7
  q01 := s23 8
  q02 := s23 9
  q03 := s23 10
  q04 := s23 11
  q05 := s23 12
  q06 := s23 13
  q07 := s23 14
  q08 := s23 15
  q09 := s23 16
  q10 := s23 17
  q11 := s23 18
  q12 := s23 20
  q13 := s23 21
  q14 := s23 22

@[expose] def packSc15 (s23 : Fin 32 → BitVec 128) (sc : NttSc15) : Fin 32 → BitVec 128 :=
  fun k =>
    match k.val with
    | 7  => sc.q00 | 8  => sc.q01 | 9  => sc.q02 | 10 => sc.q03 | 11 => sc.q04
    | 12 => sc.q05 | 13 => sc.q06 | 14 => sc.q07 | 15 => sc.q08 | 16 => sc.q09
    | 17 => sc.q10 | 18 => sc.q11 | 20 => sc.q12 | 21 => sc.q13 | 22 => sc.q14
    | _  => s23 k

theorem vecSlots23_split_ntt15 (sp : BitVec 64) (s23 : Fin 32 → BitVec 128) :
    vecSlotsFrom sp .full s23 0x600 0 23 =
      (nttScratch15 sp (initSc15 s23) ∗ nttUnused8 sp s23) := by
  simp only [vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  unfold nttScratch15 nttUnused8 initSc15
  sep_perm

theorem vecSlots23_unsplit_ntt15 (sp : BitVec 64) (s23 : Fin 32 → BitVec 128) (sc : NttSc15) :
    (nttScratch15 sp sc ∗ nttUnused8 sp s23) =
      vecSlotsFrom sp .full (packSc15 s23 sc) 0x600 0 23 := by
  simp only [vecSlotsFrom, Nat.reduceAdd, Nat.reduceMod]
  unfold nttScratch15 nttUnused8 packSc15
  sep_perm

/-! ## 3. Four-Chunk Cut States (`1a`, `1b`, `2a`) -/

@[expose] def cut1aSimd (s1 s2 : Fin 32 → BitVec 128) : SimdRegs where
  v0  := s2 2
  v1  := simdSqdmulh8h (simdMul8h (s1 15) (dup8x16 0x3999#16)) (dup8x16 0x0d01#16)
  v2  := simdSshr8h (simdSqdmulh8h (s1 12) (dup8x16 0xfe99#16)) 1
  v3  := simdSqdmulh8h (s1 15) (dup8x16 0xfe99#16)
  v4  := simdSshr8h (simdSqdmulh8h (simdMul8h (s1 12) (dup8x16 0x3999#16)) (dup8x16 0x0d01#16)) 1
  v5  := s2 11
  v6  := simdMontMul8h (s1 11) (dup8x16 0xfe99#16)
  v7  := simdSshr8h (simdSqdmulh8h (s1 13) (dup8x16 0xfe99#16)) 1
  v8  := s1 27
  v9  := s1 31
  v10 := s1 30
  v11 := s1 28
  v12 := s1 4
  v13 := s2 0
  v14 := s1 24
  v15 := s1 5
  v16 := s2 9
  v17 := dup8x16 0x0d01#16
  v18 := simdSshr8h (simdSqdmulh8h (simdMul8h (s1 13) (dup8x16 0x3999#16)) (dup8x16 0x0d01#16)) 1
  v19 := simdSshr8h (simdSqdmulh8h (s1 14) (dup8x16 0xfe99#16)) 1
  v20 := s1 25
  v21 := simdMontMul8h (s1 9) (dup8x16 0xfe99#16)
  v22 := simdSshr8h (simdSqdmulh8h (simdMul8h (s1 14) (dup8x16 0x3999#16)) (dup8x16 0x0d01#16)) 1
  v23 := s1 26
  v24 := simdSshr8h (simdSqdmulh8h (s1 15) (dup8x16 0xfe99#16)) 1
  v25 := s1 1
  v26 := dup8x16 0xfe99#16
  v27 := s1 2
  v28 := s2 1
  v29 := s1 3
  v30 := s2 3
  v31 := s1 29

@[expose] def cut1aSc15 (sc : NttSc15) (s1 s2 : Fin 32 → BitVec 128) : NttSc15 where
  q00 := s2 2
  q01 := s1 7
  q02 := s2 8
  q03 := s1 19
  q04 := s2 9
  q05 := s1 20
  q06 := sc.q06
  q07 := s1 22
  q08 := s1 21
  q09 := s1 23
  q10 := s2 10
  q11 := s1 18
  q12 := s1 17
  q13 := s1 6
  q14 := s1 16

@[expose] def cut1bSc15 (s1 s2 s3 : Fin 32 → BitVec 128) : NttSc15 where
  q00 := s2 2
  q01 := s2 18
  q02 := s2 8
  q03 := s2 31
  q04 := s2 9
  q05 := s2 30
  q06 := s2 11
  q07 := s1 22
  q08 := s3 12
  q09 := s1 23
  q10 := s2 10
  q11 := s2 27
  q12 := s2 26
  q13 := s2 24
  q14 := s2 25

@[expose] def cut2aSimdS (s2 s3 s4 : Fin 32 → BitVec 128) : SimdRegs where
  v0  := s3 28
  v1  := s4 22
  v2  := simdMontMul8h (s3 26) (dup8x16 0xfa3e#16)
  v3  := simdSqdmulh8h (s3 30) (dup8x16 0x05bc#16)
  v4  := s4 17
  v5  := simdSqdmulh8h (s3 31) (dup8x16 0x05bc#16)
  v6  := simdMul8h (s3 31) (dup8x16 0x79bc#16)
  v7  := simdSqdmulh8h (simdMul8h (s3 27) (dup8x16 0xd43e#16)) (dup8x16 0x0d01#16)
  v8  := simdSqdmulh8h (s3 23) (dup8x16 0xfb4e#16)
  v9  := simdMul8h (s3 26) (dup8x16 0xd43e#16)
  v10 := simdSqdmulh8h (simdMul8h (s3 23) (dup8x16 0x054e#16)) (dup8x16 0x0d01#16)
  v11 := s2 27
  v12 := s4 4
  v13 := s3 5
  v14 := s3 17
  v15 := s4 1
  v16 := s3 29
  v17 := dup8x16 0x0d01#16
  v18 := s4 23
  v19 := s4 24
  v20 := simdSshr8h (simdSqdmulh8h (s3 27) (dup8x16 0xfa3e#16)) 1
  v21 := dup8x16 0x05bc#16
  v22 := dup8x16 0x79bc#16
  v23 := simdSqdmulh8h (simdMul8h (s3 30) (dup8x16 0x79bc#16)) (dup8x16 0x0d01#16)
  v24 := s3 24
  v25 := simdMontMul8h (s2 29) (dup8x16 0x00ca#16)
  v26 := s2 25
  v27 := s3 20
  v28 := s3 21
  v29 := simdSqdmulh8h (s3 22) (dup8x16 0xfb4e#16)
  v30 := s4 14
  v31 := simdSqdmulh8h (simdMul8h (s3 22) (dup8x16 0x054e#16)) (dup8x16 0x0d01#16)

@[expose] def cut2aSimdE (s2 s3 s4 : Fin 32 → BitVec 128) : SimdRegs where
  v0  := s3 28
  v1  := s4 22
  v2  := simdMontMul8h (s3 26) (dup8x16 0xfa3e#16)
  v3  := simdSqdmulh8h (s3 30) (dup8x16 0x05bc#16)
  v4  := s4 17
  v5  := simdSqdmulh8h (s3 31) (dup8x16 0x05bc#16)
  v6  := simdMul8h (s3 31) (dup8x16 0x79bc#16)
  v7  := simdSshr8h (simdSqdmulh8h (simdMul8h (s3 27) (dup8x16 0xd43e#16)) (dup8x16 0x0d01#16)) 1
  v8  := simdSqdmulh8h (s3 23) (dup8x16 0xfb4e#16)
  v9  := simdMul8h (s3 26) (dup8x16 0xd43e#16)
  v10 := simdSqdmulh8h (simdMul8h (s3 23) (dup8x16 0x054e#16)) (dup8x16 0x0d01#16)
  v11 := s2 27
  v12 := s4 4
  v13 := s3 5
  v14 := s3 17
  v15 := s4 1
  v16 := s4 18
  v17 := dup8x16 0x0d01#16
  v18 := s4 23
  v19 := s4 24
  v20 := simdSshr8h (simdSqdmulh8h (s3 27) (dup8x16 0xfa3e#16)) 1
  v21 := dup8x16 0x05bc#16
  v22 := dup8x16 0x79bc#16
  v23 := simdMul8h (s3 30) (dup8x16 0x79bc#16)
  v24 := s3 24
  v25 := simdMontMul8h (s2 29) (dup8x16 0x00ca#16)
  v26 := s2 25
  v27 := s3 20
  v28 := s3 21
  v29 := simdSqdmulh8h (s3 22) (dup8x16 0xfb4e#16)
  v30 := s4 14
  v31 := simdSqdmulh8h (simdMul8h (s3 22) (dup8x16 0x054e#16)) (dup8x16 0x0d01#16)

@[expose] def cut2aSc15 (s2 s3 : Fin 32 → BitVec 128) : NttSc15 where
  q00 := s2 2
  q01 := s2 18
  q02 := s2 8
  q03 := s2 31
  q04 := s2 9
  q05 := s2 30
  q06 := s2 11
  q07 := s3 13
  q08 := s3 12
  q09 := s3 21
  q10 := s3 20
  q11 := s2 27
  q12 := s2 26
  q13 := s2 24
  q14 := s2 25

@[expose] def cut2aOut (out0 s4 : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun k => if k.val < 24 then s4 k else out0 k

/-! ## 4. Shared `Fin 32`, `Reg.fromZRBits`, & `truncate`/`zeroExtend` Simp Bridges -/

theorem trunc16_zext64 (x : BitVec 32) : (x.zeroExtend 64).truncate 16 = x.truncate 16 := by
  ext i hi; simp

theorem fm00 (h : 0 % 32 < 32) : (⟨0 % 32, h⟩ : Fin 32) = 0 := rfl
theorem fm01 (h : 1 % 32 < 32) : (⟨1 % 32, h⟩ : Fin 32) = 1 := rfl
theorem fm02 (h : 2 % 32 < 32) : (⟨2 % 32, h⟩ : Fin 32) = 2 := rfl
theorem fm03 (h : 3 % 32 < 32) : (⟨3 % 32, h⟩ : Fin 32) = 3 := rfl
theorem fm04 (h : 4 % 32 < 32) : (⟨4 % 32, h⟩ : Fin 32) = 4 := rfl
theorem fm05 (h : 5 % 32 < 32) : (⟨5 % 32, h⟩ : Fin 32) = 5 := rfl
theorem fm06 (h : 6 % 32 < 32) : (⟨6 % 32, h⟩ : Fin 32) = 6 := rfl
theorem fm07 (h : 7 % 32 < 32) : (⟨7 % 32, h⟩ : Fin 32) = 7 := rfl
theorem fm08 (h : 8 % 32 < 32) : (⟨8 % 32, h⟩ : Fin 32) = 8 := rfl
theorem fm09 (h : 9 % 32 < 32) : (⟨9 % 32, h⟩ : Fin 32) = 9 := rfl
theorem fm10 (h : 10 % 32 < 32) : (⟨10 % 32, h⟩ : Fin 32) = 10 := rfl
theorem fm11 (h : 11 % 32 < 32) : (⟨11 % 32, h⟩ : Fin 32) = 11 := rfl
theorem fm12 (h : 12 % 32 < 32) : (⟨12 % 32, h⟩ : Fin 32) = 12 := rfl
theorem fm13 (h : 13 % 32 < 32) : (⟨13 % 32, h⟩ : Fin 32) = 13 := rfl
theorem fm14 (h : 14 % 32 < 32) : (⟨14 % 32, h⟩ : Fin 32) = 14 := rfl
theorem fm15 (h : 15 % 32 < 32) : (⟨15 % 32, h⟩ : Fin 32) = 15 := rfl
theorem fm16 (h : 16 % 32 < 32) : (⟨16 % 32, h⟩ : Fin 32) = 16 := rfl
theorem fm17 (h : 17 % 32 < 32) : (⟨17 % 32, h⟩ : Fin 32) = 17 := rfl
theorem fm18 (h : 18 % 32 < 32) : (⟨18 % 32, h⟩ : Fin 32) = 18 := rfl
theorem fm19 (h : 19 % 32 < 32) : (⟨19 % 32, h⟩ : Fin 32) = 19 := rfl
theorem fm20 (h : 20 % 32 < 32) : (⟨20 % 32, h⟩ : Fin 32) = 20 := rfl
theorem fm21 (h : 21 % 32 < 32) : (⟨21 % 32, h⟩ : Fin 32) = 21 := rfl
theorem fm22 (h : 22 % 32 < 32) : (⟨22 % 32, h⟩ : Fin 32) = 22 := rfl
theorem fm23 (h : 23 % 32 < 32) : (⟨23 % 32, h⟩ : Fin 32) = 23 := rfl
theorem fm24 (h : 24 % 32 < 32) : (⟨24 % 32, h⟩ : Fin 32) = 24 := rfl
theorem fm25 (h : 25 % 32 < 32) : (⟨25 % 32, h⟩ : Fin 32) = 25 := rfl
theorem fm26 (h : 26 % 32 < 32) : (⟨26 % 32, h⟩ : Fin 32) = 26 := rfl
theorem fm27 (h : 27 % 32 < 32) : (⟨27 % 32, h⟩ : Fin 32) = 27 := rfl
theorem fm28 (h : 28 % 32 < 32) : (⟨28 % 32, h⟩ : Fin 32) = 28 := rfl
theorem fm29 (h : 29 % 32 < 32) : (⟨29 % 32, h⟩ : Fin 32) = 29 := rfl
theorem fm30 (h : 30 % 32 < 32) : (⟨30 % 32, h⟩ : Fin 32) = 30 := rfl
theorem fm31 (h : 31 % 32 < 32) : (⟨31 % 32, h⟩ : Fin 32) = 31 := rfl

theorem rzr00 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 0#5) = x0 := rfl
theorem rzr03 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 3#5) = x3 := rfl
theorem rzr04 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 4#5) = x4 := rfl
theorem rzr05 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 5#5) = x5 := rfl
theorem rzr06 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 6#5) = x6 := rfl
theorem rzr07 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 7#5) = x7 := rfl
theorem rzr09 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 9#5) = x9 := rfl
theorem rzr10 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 10#5) = x10 := rfl
theorem rzr11 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 11#5) = x11 := rfl
theorem rzr12 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 12#5) = x12 := rfl
theorem rzr13 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 13#5) = x13 := rfl
theorem rzr14 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 14#5) = x14 := rfl
theorem rzr15 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 15#5) = x15 := rfl
theorem rzr16 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 16#5) = x16 := rfl
theorem rzr17 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 17#5) = x17 := rfl
theorem rzr19 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 19#5) = x19 := rfl
theorem rzr20 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 20#5) = x20 := rfl
theorem rzr21 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 21#5) = x21 := rfl
theorem rzr23 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 23#5) = x23 := rfl
theorem rzr24 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 24#5) = x24 := rfl
theorem rzr25 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 25#5) = x25 := rfl
theorem rzr26 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 26#5) = x26 := rfl
theorem rzr27 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 27#5) = x27 := rfl
theorem rzr28 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 28#5) = x28 := rfl
theorem rzr30 (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp : BitVec 64) (ps : Arm64.PState) (fp : BitVec 32) (sr : SimdRegs) :
    (MachineRegs.mk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp ps fp sr).readReg64 (.fromZRBits 30#5) = x30 := rfl

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedNtt8hBase
