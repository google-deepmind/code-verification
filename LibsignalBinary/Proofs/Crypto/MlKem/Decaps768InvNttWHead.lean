/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep

/-!
# 4-Segment Straight-Line `W_head` Block `[0x1f80 .. 0x29a4]` (`Decaps768InvNttWHead`)

Proves `wHead` (`2596` B = `649` instructions) across four `≤ 185`-instruction
relocation-free `subAtom` slices with depth-1 `Vec32` stage generalization (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttWHead

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Entails MachineRegs Reaches SimdRegs regsOwn ptsTo ptsToUninit)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (decapsulateNeonAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  Vec32 hwStage3 hwStage4 hwStage5 hwInvNttMidSimd hwInvNttMidPoly
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (step_subAtom_lift_regs poly5160Slots)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops (stage2Mask7)

private theorem parent_len : decapsulateNeonAtom.bytes.length = 56724 := rfl

private def seg1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f80 0x0220

private def seg1Atom : CodeAtom := subAtom 310 seg1Bytes

private theorem seg1_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded seg1Atom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x1f80)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0220) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private def seg2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x21a0 0x0240

private def seg2Atom : CodeAtom := subAtom 311 seg2Bytes

private theorem seg2_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded seg2Atom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x21a0)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x0240) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private def seg3Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x23e0 0x02e0

private def seg3Atom : CodeAtom := subAtom 312 seg3Bytes

private theorem seg3_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded seg3Atom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x23e0)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x02e0) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

private def seg4Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x26c0 0x02e4

private def seg4Atom : CodeAtom := subAtom 313 seg4Bytes

private theorem seg4_sub {pl0 : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl0 ⊢
      CodeAtomLoaded seg4Atom
        (shiftPl pl0 (pl0.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0x26c0)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x02e4) rfl (by decide) (by decide) (by decide)
    (by rw [parent_len]; omega) (by decide)

@[expose] def wHeadEntryRegs (rb0 rbS : MachineRegs) (sp : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 rbS.simd.v5 rbS.simd.v6 stage2Mask7
      rbS.simd.v8 rbS.simd.v9 rbS.simd.v10 rbS.simd.v11
      rbS.simd.v12 rbS.simd.v13 rbS.simd.v14 rbS.simd.v15
      rbS.simd.v16 rbS.simd.v17 rbS.simd.v18 rbS.simd.v19
      rbS.simd.v20 rbS.simd.v21 rbS.simd.v22 rbS.simd.v23
      rbS.simd.v24 rbS.simd.v25 rbS.simd.v26 rbS.simd.v27
      rbS.simd.v28 rbS.simd.v29 rbS.simd.v30 rbS.simd.v31 }

@[expose] def wHeadEntryStackS2 (sp : BitVec 64) (s2 : Vec32) : SepProp :=
  ptsToUninit (sp + 0x90#64) 16 ∗
  scratchSlot (sp + 0x8f0#64) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x920#64) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64) ∗
  ptsTo (sp + 0x5160#64) .full (leBytes128 s2.v0) ∗
  ptsTo (sp + 0x5170#64) .full (leBytes128 s2.v1) ∗
  ptsTo (sp + 0x5180#64) .full (leBytes128 s2.v2) ∗
  ptsTo (sp + 0x5190#64) .full (leBytes128 s2.v3) ∗
  ptsTo (sp + 0x51a0#64) .full (leBytes128 s2.v4) ∗
  ptsTo (sp + 0x51b0#64) .full (leBytes128 s2.v5) ∗
  ptsTo (sp + 0x51c0#64) .full (leBytes128 s2.v6) ∗
  ptsTo (sp + 0x51d0#64) .full (leBytes128 s2.v7) ∗
  ptsTo (sp + 0x51e0#64) .full (leBytes128 s2.v8) ∗
  ptsTo (sp + 0x51f0#64) .full (leBytes128 s2.v9) ∗
  ptsTo (sp + 0x5200#64) .full (leBytes128 s2.v10) ∗
  ptsTo (sp + 0x5210#64) .full (leBytes128 s2.v11) ∗
  ptsTo (sp + 0x5220#64) .full (leBytes128 s2.v12) ∗
  ptsTo (sp + 0x5230#64) .full (leBytes128 s2.v13) ∗
  ptsTo (sp + 0x5240#64) .full (leBytes128 s2.v14) ∗
  ptsTo (sp + 0x5250#64) .full (leBytes128 s2.v15) ∗
  ptsTo (sp + 0x5260#64) .full (leBytes128 s2.v16) ∗
  ptsTo (sp + 0x5270#64) .full (leBytes128 s2.v17) ∗
  ptsTo (sp + 0x5280#64) .full (leBytes128 s2.v18) ∗
  ptsTo (sp + 0x5290#64) .full (leBytes128 s2.v19) ∗
  ptsTo (sp + 0x52a0#64) .full (leBytes128 s2.v20) ∗
  ptsTo (sp + 0x52b0#64) .full (leBytes128 s2.v21) ∗
  ptsTo (sp + 0x52c0#64) .full (leBytes128 s2.v22) ∗
  ptsTo (sp + 0x52d0#64) .full (leBytes128 s2.v23) ∗
  ptsTo (sp + 0x52e0#64) .full (leBytes128 s2.v24) ∗
  ptsTo (sp + 0x52f0#64) .full (leBytes128 s2.v25) ∗
  ptsTo (sp + 0x5300#64) .full (leBytes128 s2.v26) ∗
  ptsTo (sp + 0x5310#64) .full (leBytes128 s2.v27) ∗
  ptsTo (sp + 0x5320#64) .full (leBytes128 s2.v28) ∗
  ptsTo (sp + 0x5330#64) .full (leBytes128 s2.v29) ∗
  ptsTo (sp + 0x5340#64) .full (leBytes128 s2.v30) ∗
  ptsTo (sp + 0x5350#64) .full (leBytes128 s2.v31)

private def cut1Regs (rb0 rbS : MachineRegs) (sp : BitVec 64) (s2 s3 : Vec32) : MachineRegs :=
  { rb0 with
    sp := sp
    x8 := 63934#64
    x9 := 59709#64
    fpsr := rbS.fpsr
    simd := SimdRegs.mk
      s3.v14 s3.v8 rbS.simd.v2 s3.v7
      s3.v9 s3.v3 s3.v13 s3.v11
      (simdMul8h (simdSub8h s2.v19 s2.v18) (dup8x16 21438#16)) rbS.simd.v9 rbS.simd.v10 rbS.simd.v11
      rbS.simd.v12 rbS.simd.v13 rbS.simd.v14 rbS.simd.v15
      (dup8x16 3329#16) s2.v17 s3.v5 s3.v12
      s3.v6 s3.v4 s2.v19 (simdSshr8h (simdSqdmulh8h (simdSub8h s2.v15 s2.v14) (dup8x16 64855#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h s2.v15 s2.v14) (dup8x16 37463#16)) (dup8x16 3329#16)) 1) (simdSqdmulh8h (simdSub8h s2.v17 s2.v16) (dup8x16 65406#16)) s2.v21 s2.v18
      rbS.simd.v28 (simdSub8h s2.v19 s2.v18) s2.v16 (simdSqdmulh8h (simdMul8h (simdSub8h s2.v17 s2.v16) (dup8x16 39294#16)) (dup8x16 3329#16)) }

private def cut1Stack (sp : BitVec 64) (s2 s3 : Vec32) : SepProp :=
  ptsTo (sp + 0x90#64) .full (leBytes128 stage2Mask7) ∗
  scratchSlot (sp + 0x8f0#64) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 s3.v10) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64) ∗
  ptsTo (sp + 0x5160#64) .full (leBytes128 s3.v0) ∗
  ptsTo (sp + 0x5170#64) .full (leBytes128 s3.v1) ∗
  ptsTo (sp + 0x5180#64) .full (leBytes128 s3.v2) ∗
  scratchSlot (sp + 0x5190#64) ∗
  scratchSlot (sp + 0x51a0#64) ∗
  scratchSlot (sp + 0x51b0#64) ∗
  scratchSlot (sp + 0x51c0#64) ∗
  scratchSlot (sp + 0x51d0#64) ∗
  scratchSlot (sp + 0x51e0#64) ∗
  scratchSlot (sp + 0x51f0#64) ∗
  scratchSlot (sp + 0x5200#64) ∗
  scratchSlot (sp + 0x5210#64) ∗
  scratchSlot (sp + 0x5220#64) ∗
  scratchSlot (sp + 0x5230#64) ∗
  scratchSlot (sp + 0x5240#64) ∗
  scratchSlot (sp + 0x5250#64) ∗
  scratchSlot (sp + 0x5260#64) ∗
  scratchSlot (sp + 0x5270#64) ∗
  scratchSlot (sp + 0x5280#64) ∗
  scratchSlot (sp + 0x5290#64) ∗
  ptsTo (sp + 0x52a0#64) .full (leBytes128 s2.v20) ∗
  scratchSlot (sp + 0x52b0#64) ∗
  ptsTo (sp + 0x52c0#64) .full (leBytes128 s2.v22) ∗
  ptsTo (sp + 0x52d0#64) .full (leBytes128 s2.v23) ∗
  ptsTo (sp + 0x52e0#64) .full (leBytes128 s2.v24) ∗
  ptsTo (sp + 0x52f0#64) .full (leBytes128 s2.v25) ∗
  ptsTo (sp + 0x5300#64) .full (leBytes128 s2.v26) ∗
  ptsTo (sp + 0x5310#64) .full (leBytes128 s2.v27) ∗
  ptsTo (sp + 0x5320#64) .full (leBytes128 s2.v28) ∗
  ptsTo (sp + 0x5330#64) .full (leBytes128 s2.v29) ∗
  ptsTo (sp + 0x5340#64) .full (leBytes128 s2.v30) ∗
  ptsTo (sp + 0x5350#64) .full (leBytes128 s2.v31)

private def cut1InStack (sp : BitVec 64) (s2 s3 : Vec32) : SepProp :=
  scratchSlot (sp + 0x8f0#64) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 s3.v10) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64) ∗
  ptsTo (sp + 0x5160#64) .full (leBytes128 s3.v0) ∗
  ptsTo (sp + 0x5170#64) .full (leBytes128 s3.v1) ∗
  ptsTo (sp + 0x5180#64) .full (leBytes128 s3.v2) ∗
  scratchSlot (sp + 0x5190#64) ∗
  scratchSlot (sp + 0x51a0#64) ∗
  scratchSlot (sp + 0x51b0#64) ∗
  scratchSlot (sp + 0x51c0#64) ∗
  scratchSlot (sp + 0x51d0#64) ∗
  scratchSlot (sp + 0x51e0#64) ∗
  scratchSlot (sp + 0x51f0#64) ∗
  scratchSlot (sp + 0x5200#64) ∗
  scratchSlot (sp + 0x5210#64) ∗
  scratchSlot (sp + 0x5220#64) ∗
  scratchSlot (sp + 0x5230#64) ∗
  scratchSlot (sp + 0x5240#64) ∗
  scratchSlot (sp + 0x5250#64) ∗
  scratchSlot (sp + 0x5260#64) ∗
  scratchSlot (sp + 0x5270#64) ∗
  scratchSlot (sp + 0x5280#64) ∗
  scratchSlot (sp + 0x5290#64) ∗
  ptsTo (sp + 0x52a0#64) .full (leBytes128 s2.v20) ∗
  scratchSlot (sp + 0x52b0#64) ∗
  ptsTo (sp + 0x52c0#64) .full (leBytes128 s2.v22) ∗
  ptsTo (sp + 0x52d0#64) .full (leBytes128 s2.v23) ∗
  ptsTo (sp + 0x52e0#64) .full (leBytes128 s2.v24) ∗
  ptsTo (sp + 0x52f0#64) .full (leBytes128 s2.v25) ∗
  ptsTo (sp + 0x5300#64) .full (leBytes128 s2.v26) ∗
  ptsTo (sp + 0x5310#64) .full (leBytes128 s2.v27) ∗
  ptsTo (sp + 0x5320#64) .full (leBytes128 s2.v28) ∗
  ptsTo (sp + 0x5330#64) .full (leBytes128 s2.v29) ∗
  ptsTo (sp + 0x5340#64) .full (leBytes128 s2.v30) ∗
  ptsTo (sp + 0x5350#64) .full (leBytes128 s2.v31)

private def cut2Regs (rb0 rbS : MachineRegs) (sp : BitVec 64) (s3 : Vec32) : MachineRegs :=
  { rb0 with
    sp := sp
    x8 := 1468#64
    x9 := 573#64
    fpsr := rbS.fpsr
    simd := SimdRegs.mk
      (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v2 s3.v0) (dup8x16 20159#16)) (dup8x16 1024#16)) (simdAdd8h s3.v3 s3.v1) (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v3 s3.v1) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (simdAdd8h s3.v2 s3.v0)
      s3.v14 s3.v16 (dup8x16 1024#16) rbS.simd.v7
      (simdSqdmulh8h (simdMul8h (simdSub8h s3.v2 s3.v0) (dup8x16 31164#16)) (dup8x16 3329#16)) s3.v7 s3.v4 s3.v6
      (dup8x16 1468#16) s3.v5 (dup8x16 62207#16) (dup8x16 20159#16)
      (dup8x16 3329#16) s3.v17 s3.v21 s3.v28
      s3.v24 rbS.simd.v21 s3.v20 s3.v23
      s3.v22 s3.v19 s3.v25 s3.v29
      s3.v30 (simdSqdmulh8h (simdSub8h s3.v2 s3.v0) (dup8x16 1468#16)) (simdSub8h s3.v3 s3.v1) (simdMul8h (simdSub8h s3.v3 s3.v1) (dup8x16 31164#16)) }

private def cut2Stack (sp : BitVec 64) (s3 : Vec32) : SepProp :=
  ptsTo (sp + 0x8f0#64) .full (leBytes128 s3.v27) ∗
  ptsTo (sp + 0x900#64) .full (leBytes128 s3.v26) ∗
  scratchSlot (sp + 0x910#64) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 s3.v31) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64) ∗
  scratchSlot (sp + 0x5160#64) ∗
  scratchSlot (sp + 0x5170#64) ∗
  scratchSlot (sp + 0x5180#64) ∗
  scratchSlot (sp + 0x5190#64) ∗
  scratchSlot (sp + 0x51a0#64) ∗
  scratchSlot (sp + 0x51b0#64) ∗
  scratchSlot (sp + 0x51c0#64) ∗
  scratchSlot (sp + 0x51d0#64) ∗
  ptsTo (sp + 0x51e0#64) .full (leBytes128 s3.v8) ∗
  ptsTo (sp + 0x51f0#64) .full (leBytes128 s3.v9) ∗
  ptsTo (sp + 0x5200#64) .full (leBytes128 s3.v10) ∗
  ptsTo (sp + 0x5210#64) .full (leBytes128 s3.v11) ∗
  ptsTo (sp + 0x5220#64) .full (leBytes128 s3.v12) ∗
  ptsTo (sp + 0x5230#64) .full (leBytes128 s3.v13) ∗
  scratchSlot (sp + 0x5240#64) ∗
  ptsTo (sp + 0x5250#64) .full (leBytes128 s3.v15) ∗
  scratchSlot (sp + 0x5260#64) ∗
  scratchSlot (sp + 0x5270#64) ∗
  ptsTo (sp + 0x5280#64) .full (leBytes128 s3.v18) ∗
  scratchSlot (sp + 0x5290#64) ∗
  scratchSlot (sp + 0x52a0#64) ∗
  scratchSlot (sp + 0x52b0#64) ∗
  scratchSlot (sp + 0x52c0#64) ∗
  scratchSlot (sp + 0x52d0#64) ∗
  scratchSlot (sp + 0x52e0#64) ∗
  scratchSlot (sp + 0x52f0#64) ∗
  scratchSlot (sp + 0x5300#64) ∗
  scratchSlot (sp + 0x5310#64) ∗
  scratchSlot (sp + 0x5320#64) ∗
  scratchSlot (sp + 0x5330#64) ∗
  scratchSlot (sp + 0x5340#64) ∗
  scratchSlot (sp + 0x5350#64)

private def cut3Regs (rb0 rbS : MachineRegs) (sp : BitVec 64) (s3 s4 : Vec32) : MachineRegs :=
  { rb0 with
    sp := sp
    x8 := 1577#64
    x9 := 573#64
    fpsr := rbS.fpsr
    simd := SimdRegs.mk
      (simdSqdmulh8h (simdSub8h s3.v22 s3.v20) (dup8x16 1577#16)) (simdAdd8h s3.v18 s3.v16) (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v18 s3.v16) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (dup8x16 1024#16)
      (simdAdd8h s3.v22 s3.v20) rbS.simd.v5 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v19 s3.v17) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (dup8x16 62207#16)
      s4.v14 rbS.simd.v9 (simdAdd8h s3.v19 s3.v17) rbS.simd.v11
      rbS.simd.v12 (dup8x16 3329#16) rbS.simd.v14 (dup8x16 20159#16)
      (simdAdd8h s3.v23 s3.v21) (simdSqdmulh8h (simdSub8h s3.v18 s3.v16) (dup8x16 182#16)) (dup8x16 61737#16) (simdSqdmulh8h (simdMul8h (simdSub8h s3.v18 s3.v16) (dup8x16 49846#16)) (dup8x16 3329#16))
      (simdSqdmulh8h (simdSub8h s3.v19 s3.v17) (dup8x16 182#16)) (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v22 s3.v20) (dup8x16 20159#16)) (dup8x16 1024#16)) (simdSqdmulh8h (simdMul8h (simdSub8h s3.v19 s3.v17) (dup8x16 49846#16)) (dup8x16 3329#16)) (simdSub8h s3.v23 s3.v21)
      (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v23 s3.v21) (dup8x16 20159#16)) (dup8x16 1024#16)) rbS.simd.v25 s3.v24 rbS.simd.v27
      s3.v26 (dup8x16 1577#16) (simdMul8h (simdSub8h s3.v22 s3.v20) (dup8x16 61737#16)) s4.v7 }

private def cut3Stack (sp : BitVec 64) (s3 s4 : Vec32) : SepProp :=
  ptsTo (sp + 0x8f0#64) .full (leBytes128 s3.v27) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x920#64) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64) ∗
  ptsTo (sp + 0x5160#64) .full (leBytes128 s4.v0) ∗
  ptsTo (sp + 0x5170#64) .full (leBytes128 s4.v1) ∗
  ptsTo (sp + 0x5180#64) .full (leBytes128 s4.v2) ∗
  ptsTo (sp + 0x5190#64) .full (leBytes128 s4.v3) ∗
  ptsTo (sp + 0x51a0#64) .full (leBytes128 s4.v4) ∗
  ptsTo (sp + 0x51b0#64) .full (leBytes128 s4.v5) ∗
  ptsTo (sp + 0x51c0#64) .full (leBytes128 s4.v6) ∗
  scratchSlot (sp + 0x51d0#64) ∗
  ptsTo (sp + 0x51e0#64) .full (leBytes128 s4.v8) ∗
  ptsTo (sp + 0x51f0#64) .full (leBytes128 s4.v9) ∗
  ptsTo (sp + 0x5200#64) .full (leBytes128 s4.v10) ∗
  ptsTo (sp + 0x5210#64) .full (leBytes128 s4.v11) ∗
  ptsTo (sp + 0x5220#64) .full (leBytes128 s4.v12) ∗
  ptsTo (sp + 0x5230#64) .full (leBytes128 s4.v13) ∗
  scratchSlot (sp + 0x5240#64) ∗
  ptsTo (sp + 0x5250#64) .full (leBytes128 s4.v15) ∗
  ptsTo (sp + 0x5260#64) .full (leBytes128 s3.v16) ∗
  ptsTo (sp + 0x5270#64) .full (leBytes128 s3.v17) ∗
  ptsTo (sp + 0x5280#64) .full (leBytes128 s3.v18) ∗
  ptsTo (sp + 0x5290#64) .full (leBytes128 s3.v19) ∗
  ptsTo (sp + 0x52a0#64) .full (leBytes128 s3.v20) ∗
  ptsTo (sp + 0x52b0#64) .full (leBytes128 s3.v21) ∗
  ptsTo (sp + 0x52c0#64) .full (leBytes128 s3.v22) ∗
  ptsTo (sp + 0x52d0#64) .full (leBytes128 s3.v23) ∗
  ptsTo (sp + 0x52e0#64) .full (leBytes128 s3.v24) ∗
  ptsTo (sp + 0x52f0#64) .full (leBytes128 s3.v25) ∗
  ptsTo (sp + 0x5300#64) .full (leBytes128 s3.v26) ∗
  scratchSlot (sp + 0x5310#64) ∗
  ptsTo (sp + 0x5320#64) .full (leBytes128 s3.v28) ∗
  ptsTo (sp + 0x5330#64) .full (leBytes128 s3.v29) ∗
  ptsTo (sp + 0x5340#64) .full (leBytes128 s3.v30) ∗
  ptsTo (sp + 0x5350#64) .full (leBytes128 s3.v31)

private def cut4Regs (rb0 rbS : MachineRegs) (sp : BitVec 64) (s3 s4 : Vec32) : MachineRegs :=
  { rb0 with
    sp := sp
    x0 := (sp + 0x2000#64) + 0xed0#64
    x1 := (sp + 0x5000#64) + 0x160#64
    x2 := 512#64
    x8 := 44629#64
    x9 := 573#64
    x19 := (sp + 0x2000#64) + 0xed0#64
    fpsr := rbS.fpsr
    simd := SimdRegs.mk
      (dup8x16 62207#16) rbS.simd.v1 (dup8x16 1024#16) s4.v17
      s4.v20 (dup8x16 20159#16) s4.v18 s4.v22
      (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s4.v13 s4.v9) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (simdSqdmulh8h (simdSub8h s4.v13 s4.v9) (dup8x16 287#16)) (dup8x16 65365#16) (simdSqdmulh8h (simdMul8h (simdSub8h s4.v13 s4.v9) (dup8x16 28191#16)) (dup8x16 3329#16))
      (simdSub8h s3.v31 s3.v29) s4.v10 s4.v14 (dup8x16 3329#16)
      s4.v21 s4.v27 s4.v26 s4.v23
      (simdAdd8h s3.v30 s3.v28) (simdAdd8h s3.v31 s3.v29) (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s3.v30 s3.v28) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (simdAdd8h s4.v13 s4.v9)
      (simdAdd8h s4.v14 s4.v10) (simdAdd8h s4.v12 s4.v8) (simdSqdmulh8h (simdSub8h s4.v12 s4.v8) (dup8x16 287#16)) (dup8x16 28191#16)
      (dup8x16 287#16) (simdSub8h s3.v30 s3.v28) (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h s4.v12 s4.v8) (dup8x16 28191#16)) (dup8x16 3329#16)) 1) (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s4.v12 s4.v8) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) }

private def cut4Stack (sp : BitVec 64) (s3 s4 s5 : Vec32) : SepProp :=
  ptsTo (sp + 0x8f0#64) .full (leBytes128 s4.v25) ∗
  scratchSlot (sp + 0x900#64) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 s4.v16) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 s4.v24) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 s4.v19) ∗
  ptsTo (sp + 0x5160#64) .full (leBytes128 s5.v0) ∗
  ptsTo (sp + 0x5170#64) .full (leBytes128 s5.v1) ∗
  ptsTo (sp + 0x5180#64) .full (leBytes128 s5.v2) ∗
  ptsTo (sp + 0x5190#64) .full (leBytes128 s5.v3) ∗
  ptsTo (sp + 0x51a0#64) .full (leBytes128 s5.v4) ∗
  ptsTo (sp + 0x51b0#64) .full (leBytes128 s5.v5) ∗
  ptsTo (sp + 0x51c0#64) .full (leBytes128 s5.v6) ∗
  ptsTo (sp + 0x51d0#64) .full (leBytes128 s5.v7) ∗
  ptsTo (sp + 0x51e0#64) .full (leBytes128 s4.v8) ∗
  ptsTo (sp + 0x51f0#64) .full (leBytes128 s4.v9) ∗
  ptsTo (sp + 0x5200#64) .full (leBytes128 s4.v10) ∗
  ptsTo (sp + 0x5210#64) .full (leBytes128 s4.v11) ∗
  ptsTo (sp + 0x5220#64) .full (leBytes128 s4.v12) ∗
  ptsTo (sp + 0x5230#64) .full (leBytes128 s4.v13) ∗
  ptsTo (sp + 0x5240#64) .full (leBytes128 s4.v14) ∗
  ptsTo (sp + 0x5250#64) .full (leBytes128 s4.v15) ∗
  ptsTo (sp + 0x5260#64) .full (leBytes128 s3.v16) ∗
  ptsTo (sp + 0x5270#64) .full (leBytes128 s3.v17) ∗
  ptsTo (sp + 0x5280#64) .full (leBytes128 s3.v18) ∗
  ptsTo (sp + 0x5290#64) .full (leBytes128 s3.v19) ∗
  ptsTo (sp + 0x52a0#64) .full (leBytes128 s3.v20) ∗
  ptsTo (sp + 0x52b0#64) .full (leBytes128 s3.v21) ∗
  ptsTo (sp + 0x52c0#64) .full (leBytes128 s3.v22) ∗
  ptsTo (sp + 0x52d0#64) .full (leBytes128 s3.v23) ∗
  ptsTo (sp + 0x52e0#64) .full (leBytes128 s3.v24) ∗
  ptsTo (sp + 0x52f0#64) .full (leBytes128 s3.v25) ∗
  ptsTo (sp + 0x5300#64) .full (leBytes128 s3.v26) ∗
  ptsTo (sp + 0x5310#64) .full (leBytes128 s3.v27) ∗
  ptsTo (sp + 0x5320#64) .full (leBytes128 s3.v28) ∗
  ptsTo (sp + 0x5330#64) .full (leBytes128 s3.v29) ∗
  ptsTo (sp + 0x5340#64) .full (leBytes128 s3.v30) ∗
  ptsTo (sp + 0x5350#64) .full (leBytes128 s3.v31)

@[expose] def wHeadExitRegs (rb0 rbS : MachineRegs) (sp : BitVec 64)
    (v2 : Fin 32 → BitVec 128) : MachineRegs :=
  { rb0 with
    sp := sp
    x0 := sp + 0x2ed0#64
    x1 := sp + 0x5160#64
    x2 := 0x200#64
    x8 := 44629#64
    x9 := 573#64
    x19 := sp + 0x2ed0#64
    fpsr := rbS.fpsr
    simd := hwInvNttMidSimd v2 rbS.simd.v1 }

@[expose] def wHeadOutTail (sp : BitVec 64) (v2 : Fin 32 → BitVec 128) : SepProp :=
  let s4 := hwStage4 (hwStage3 (Vec32.ofFn v2))
  ptsTo (sp + 0x8f0#64) .full (leBytes128 s4.v25) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 s4.v16) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 s4.v24) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 s4.v19) ∗
  poly5160Slots sp .full (hwInvNttMidPoly v2)

private theorem step_seg1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s2 : Vec32)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS1 : MachineRegs,
      Reaches onExit (plSub.atomAddr seg1Atom.id + 0x0220#64)
        (CodeAtomLoaded seg1Atom plSub ∗
          regsOwn (cut1Regs rb0 rbS1 sp s2 (hwStage3 s2)) ∗
          cut1Stack sp s2 (hwStage3 s2) ∗ R) post) :
    Reaches onExit (plSub.atomAddr seg1Atom.id)
      (CodeAtomLoaded seg1Atom plSub ∗
        regsOwn (wHeadEntryRegs rb0 rbS sp) ∗
        wHeadEntryStackS2 sp s2 ∗ R) post := by
  unfold wHeadEntryStackS2
  keccak_open_scratches
  unfold wHeadEntryRegs
  decaps_fast_steps to 0x0220
  keccak_match_state cut1Stack (fun rbS1 =>
    CodeAtomLoaded seg1Atom plSub ∗
      regsOwn (cut1Regs rb0 rbS1 sp s2 (hwStage3 s2)) ∗
      cut1Stack sp s2 (hwStage3 s2) ∗ R)
  rotate_right 1
  · exact hNext _
  all_goals rfl

private theorem step_seg2 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 rbS1 : MachineRegs) {sp : BitVec 64} (s2 : Vec32)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS2 : MachineRegs,
      Reaches onExit (plSub.atomAddr seg2Atom.id + 0x0240#64)
        (CodeAtomLoaded seg2Atom plSub ∗
          regsOwn (cut2Regs rb0 rbS2 sp (hwStage3 s2)) ∗
          cut2Stack sp (hwStage3 s2) ∗ R) post) :
    Reaches onExit (plSub.atomAddr seg2Atom.id)
      (CodeAtomLoaded seg2Atom plSub ∗
        regsOwn (cut1Regs rb0 rbS1 sp s2 (hwStage3 s2)) ∗
        cut1InStack sp s2 (hwStage3 s2) ∗ R) post := by
  unfold cut1InStack
  keccak_open_scratches
  unfold cut1Regs
  decaps_fast_steps to 0x0240
  keccak_match_state cut2Stack (fun rbS2 =>
    CodeAtomLoaded seg2Atom plSub ∗
      regsOwn (cut2Regs rb0 rbS2 sp (hwStage3 s2)) ∗
      cut2Stack sp (hwStage3 s2) ∗ R)
  rotate_right 1
  · exact hNext _
  all_goals rfl

private theorem step_seg3 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 rbS2 : MachineRegs) {sp : BitVec 64} (s3 : Vec32)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS3 : MachineRegs,
      Reaches onExit (plSub.atomAddr seg3Atom.id + 0x02e0#64)
        (CodeAtomLoaded seg3Atom plSub ∗
          regsOwn (cut3Regs rb0 rbS3 sp s3 (hwStage4 s3)) ∗
          cut3Stack sp s3 (hwStage4 s3) ∗ R) post) :
    Reaches onExit (plSub.atomAddr seg3Atom.id)
      (CodeAtomLoaded seg3Atom plSub ∗
        regsOwn (cut2Regs rb0 rbS2 sp s3) ∗
        cut2Stack sp s3 ∗ R) post := by
  unfold cut2Stack
  keccak_open_scratches
  unfold cut2Regs
  decaps_fast_steps to 0x02e0
  keccak_match_state cut3Stack (fun rbS3 =>
    CodeAtomLoaded seg3Atom plSub ∗
      regsOwn (cut3Regs rb0 rbS3 sp s3 (hwStage4 s3)) ∗
      cut3Stack sp s3 (hwStage4 s3) ∗ R)
  rotate_right 1
  · exact hNext _
  all_goals rfl

private theorem step_seg4 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 rbS3 : MachineRegs) {sp : BitVec 64} (s3 : Vec32)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS4 : MachineRegs,
      Reaches onExit (plSub.atomAddr seg4Atom.id + 0x02e4#64)
        (CodeAtomLoaded seg4Atom plSub ∗
          regsOwn (cut4Regs rb0 rbS4 sp s3 (hwStage4 s3)) ∗
          cut4Stack sp s3 (hwStage4 s3) (hwStage5 (hwStage4 s3)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr seg4Atom.id)
      (CodeAtomLoaded seg4Atom plSub ∗
        regsOwn (cut3Regs rb0 rbS3 sp s3 (hwStage4 s3)) ∗
        cut3Stack sp s3 (hwStage4 s3) ∗ R) post := by
  unfold cut3Stack
  keccak_open_scratches
  unfold cut3Regs
  generalize hs4 : hwStage4 s3 = s4g
  decaps_fast_steps to 0x02e4
  keccak_match_state cut4Stack (fun rbS4 =>
    CodeAtomLoaded seg4Atom plSub ∗
      regsOwn (cut4Regs rb0 rbS4 sp s3 s4g) ∗
      cut4Stack sp s3 s4g (hwStage5 s4g) ∗ R)
  rotate_right 1
  · subst hs4; exact hNext _
  all_goals (first | rfl | (subst hs4; rfl))

/-- Assembled `W_head` contract (`0x1f80` -> `0x29a4`). -/
theorem step_wHead {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (v2 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x29a4#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          regsOwn (wHeadExitRegs rb0 rbS' sp v2) ∗
          ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗
          scratchSlot (sp + 0x900#64) ∗
          ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          wHeadOutTail sp v2 ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f80#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn (wHeadEntryRegs rb0 rbS sp) ∗
        wHeadEntryStackS2 sp (Vec32.ofFn v2) ∗ R) post := by
  let s2 := Vec32.ofFn v2
  let s3 := hwStage3 s2
  rw [← Carbon.sepConj_assoc (regsOwn _)]
  refine step_subAtom_lift_regs (len := 0x0220)
    (ExitPre := fun rbS1 => regsOwn (cut1Regs rb0 rbS1 sp s2 s3) ∗ cut1Stack sp s2 s3)
    seg1_sub (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => by
      rw [Carbon.sepConj_assoc (regsOwn _)]
      exact step_seg1 rb0 rbS s2 hsp fun rbS1 => Reaches.mono_pre (by sep_perm) (hDone rbS1))
    fun rbS1 => ?_

  have hc1 : cut1Stack sp s2 s3 =
      (ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗ cut1InStack sp s2 s3) := rfl
  rw [hc1]
  refine Reaches.mono_pre (by sep_perm)
    (step_subAtom_lift_regs (len := 0x0240)
      (Pre := regsOwn (cut1Regs rb0 rbS1 sp s2 s3) ∗ cut1InStack sp s2 s3)
      (R := ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗ R)
      (ExitPre := fun rbS2 => regsOwn (cut2Regs rb0 rbS2 sp s3) ∗ cut2Stack sp s3)
      seg2_sub (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => by
        rw [Carbon.sepConj_assoc (regsOwn _)]
        exact step_seg2 rb0 rbS1 s2 hsp fun rbS2 => Reaches.mono_pre (by sep_perm) (hDone rbS2))
      fun rbS2 => ?_)

  refine Reaches.mono_pre (by sep_perm)
    (step_subAtom_lift_regs (len := 0x02e0)
      (Pre := regsOwn (cut2Regs rb0 rbS2 sp s3) ∗ cut2Stack sp s3)
      (R := ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗ R)
      (ExitPre := fun rbS3 => regsOwn (cut3Regs rb0 rbS3 sp s3 (hwStage4 s3)) ∗ cut3Stack sp s3 (hwStage4 s3))
      seg3_sub (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => by
        rw [Carbon.sepConj_assoc (regsOwn _)]
        exact step_seg3 rb0 rbS2 s3 hsp fun rbS3 => Reaches.mono_pre (by sep_perm) (hDone rbS3))
      fun rbS3 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (step_subAtom_lift_regs (len := 0x02e4)
      (Pre := regsOwn (cut3Regs rb0 rbS3 sp s3 (hwStage4 s3)) ∗ cut3Stack sp s3 (hwStage4 s3))
      (R := ptsTo (sp + 0x90#64) .full libcrux_ml_kem_cst16_off400Atom.bytes ∗ R)
      (ExitPre := fun rbS4 => regsOwn (cut4Regs rb0 rbS4 sp s3 (hwStage4 s3)) ∗ cut4Stack sp s3 (hwStage4 s3) (hwStage5 (hwStage4 s3)))
      seg4_sub (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => by
        rw [Carbon.sepConj_assoc (regsOwn _)]
        exact step_seg4 rb0 rbS3 s3 hsp fun rbS4 => Reaches.mono_pre (by sep_perm) (hDone rbS4))
      fun rbS4 => ?_)
  have hd0 : (sp + 0x2000#64) + 0xed0#64 = sp + 0x2ed0#64 := by
    rw [BitVec.add_assoc]; rfl
  have hd1 : (sp + 0x5000#64) + 0x160#64 = sp + 0x5160#64 := by
    rw [BitVec.add_assoc]; rfl
  have hr : cut4Regs rb0 rbS4 sp s3 (hwStage4 s3) =
      wHeadExitRegs rb0 rbS4 sp v2 := by
    dsimp only [s3, s2]
    unfold cut4Regs wHeadExitRegs hwInvNttMidSimd
    rw [hd0, hd1]
  have hs : cut4Stack sp s3 (hwStage4 s3) (hwStage5 (hwStage4 s3)) ⊢
      (scratchSlot (sp + 0x900#64) ∗
        ptsTo (sp + 0x930#64) .full (leBytes128 (dup8x16 3329#16)) ∗
        wHeadOutTail sp v2) := by
    dsimp only [s3, s2]
    unfold cut4Stack wHeadOutTail hwInvNttMidPoly poly5160Slots
    dsimp only [Nat.reduceLT, ↓reduceIte, Vec32.get]
    generalize hwStage3 (Vec32.ofFn v2) = s3g
    generalize hwStage4 s3g = s4g
    generalize hwStage5 s4g = s5g
    sep_perm
  rw [hr]
  refine Reaches.mono_pre ?_ (hNext rbS4)
  exact Entails.trans
    (Carbon.sepConj_mono (Entails.refl _)
      (Carbon.sepConj_mono
        (Carbon.sepConj_mono (Entails.refl _) hs)
        (Entails.refl _)))
    (by sep_perm)

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttWHead
