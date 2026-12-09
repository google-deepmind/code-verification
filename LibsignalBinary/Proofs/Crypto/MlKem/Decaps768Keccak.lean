/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# 24-Round Dual-Lane `Keccak-f[1600]` Loops `DEC#0..7` (`Decaps768Keccak`)

Proves all 8 inlined 24-round `SHAKE-128` permutation loops `DEC#0..7` for
Incremental ML-KEM-768 via `AutoKeccakEngine` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches SimdRegs subPState regsOwn ptsTo)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (bv64_eight_mul_succ bne_0xc0_true_of_lt)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  scratchSlot ptsTo_to_scratchSlot keccak_branch_back keccak_branch_exit step_with_keccakRc
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine (
  step_keccak24_inlined_loop bv64_8_mul_23_add_8
)

abbrev decapsulateNeonAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom

private theorem parent_len : decapsulateNeonAtom.bytes.length = 56724 := by decide +kernel

/-! ### Loop `dec0` (`0x43a4`, len `0x318`) -/

private def dec0SubAtom : CodeAtom := subAtom 216
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x43a4 0x318)

@[expose] def dec0Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x21 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      (dualLane s0 s1 0) rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 17) rbS.simd.v6 (dualLane s0 s1 19)
      (dualLane s0 s1 3) rbS.simd.v9 (dualLane s0 s1 18) (dualLane s0 s1 13)
      (dualLane s0 s1 10) (dualLane s0 s1 14) rbS.simd.v14 (dualLane s0 s1 8)
      rbS.simd.v16 (dualLane s0 s1 23) (dualLane s0 s1 24) (dualLane s0 s1 5)
      (dualLane s0 s1 22) rbS.simd.v21 (dualLane s0 s1 12) (dualLane s0 s1 6)
      (dualLane s0 s1 21) (dualLane s0 s1 20) (dualLane s0 s1 11) (dualLane s0 s1 16)
      (dualLane s0 s1 1) (dualLane s0 s1 2) (dualLane s0 s1 15) rbS.simd.v31 }

@[expose] def dec0EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x6e0#64) ∗ scratchSlot (sp + 0x6f0#64) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x730#64) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗ scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗ ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x930#64) ∗ scratchSlot (sp + 0x940#64)

@[expose] def dec0ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x6e0#64) ∗ scratchSlot (sp + 0x6f0#64) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x730#64) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗ scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗ ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x930#64) ∗ scratchSlot (sp + 0x940#64)

set_option maxHeartbeats 400000 in
theorem step_dec0_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x46bc#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec0Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec0ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x43a4#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec0Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec0EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop dec0SubAtom parent_len dec0Regs dec0EntryStack dec0ExitStack 0x43a4 0x314 0x318

/-! ### Loop `dec1` (`0x4784`, len `0x318`) -/

private def dec1SubAtom : CodeAtom := subAtom 217
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4784 0x318)

@[expose] def dec1Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x21 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 (dualLane s0 s1 6) rbS.simd.v3
      (dualLane s0 s1 18) rbS.simd.v5 (dualLane s0 s1 19) (dualLane s0 s1 0)
      (dualLane s0 s1 3) (dualLane s0 s1 9) (dualLane s0 s1 8) (dualLane s0 s1 12)
      (dualLane s0 s1 16) (dualLane s0 s1 7) (dualLane s0 s1 10) (dualLane s0 s1 14)
      rbS.simd.v16 (dualLane s0 s1 23) (dualLane s0 s1 5) (dualLane s0 s1 24)
      rbS.simd.v20 (dualLane s0 s1 15) (dualLane s0 s1 1) rbS.simd.v23
      (dualLane s0 s1 20) (dualLane s0 s1 17) (dualLane s0 s1 11) (dualLane s0 s1 21)
      (dualLane s0 s1 2) rbS.simd.v29 (dualLane s0 s1 13) (dualLane s0 s1 22) }

@[expose] def dec1EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x610#64) ∗ scratchSlot (sp + 0x620#64) ∗ scratchSlot (sp + 0x630#64) ∗
  scratchSlot (sp + 0x690#64) ∗ scratchSlot (sp + 0x6a0#64) ∗ scratchSlot (sp + 0x6b0#64) ∗
  scratchSlot (sp + 0x6c0#64) ∗ scratchSlot (sp + 0x6d0#64) ∗ scratchSlot (sp + 0x8f0#64) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x940#64)

@[expose] def dec1ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x690#64) ∗
  scratchSlot (sp + 0x6a0#64) ∗ scratchSlot (sp + 0x6b0#64) ∗ scratchSlot (sp + 0x6c0#64) ∗
  scratchSlot (sp + 0x6d0#64) ∗ scratchSlot (sp + 0x8f0#64) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x940#64)

set_option maxHeartbeats 400000 in
theorem step_dec1_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x4a9c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec1Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec1ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x4784#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec1Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec1EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop dec1SubAtom parent_len dec1Regs dec1EntryStack dec1ExitStack 0x4784 0x314 0x318

/-! ### Loop `dec2` (`0x4b6c`, len `0x328`) -/

private def dec2SubAtom : CodeAtom := subAtom 218
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4b6c 0x328)

@[expose] def dec2Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x21 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 (dualLane s0 s1 6) (dualLane s0 s1 2) (dualLane s0 s1 1)
      (dualLane s0 s1 17) rbS.simd.v5 (dualLane s0 s1 19) rbS.simd.v7
      (dualLane s0 s1 8) (dualLane s0 s1 9) (dualLane s0 s1 10) (dualLane s0 s1 11)
      (dualLane s0 s1 14) (dualLane s0 s1 18) rbS.simd.v14 (dualLane s0 s1 20)
      (dualLane s0 s1 23) rbS.simd.v17 (dualLane s0 s1 5) (dualLane s0 s1 0)
      (dualLane s0 s1 22) (dualLane s0 s1 24) rbS.simd.v22 (dualLane s0 s1 21)
      rbS.simd.v24 (dualLane s0 s1 16) (dualLane s0 s1 13) rbS.simd.v27
      rbS.simd.v28 rbS.simd.v29 (dualLane s0 s1 12) (dualLane s0 s1 15) }

@[expose] def dec2EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x600#64) ∗ scratchSlot (sp + 0x650#64) ∗ scratchSlot (sp + 0x660#64) ∗
  scratchSlot (sp + 0x670#64) ∗ scratchSlot (sp + 0x680#64) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗ scratchSlot (sp + 0x940#64)

@[expose] def dec2ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x650#64) ∗
  scratchSlot (sp + 0x660#64) ∗ scratchSlot (sp + 0x670#64) ∗ scratchSlot (sp + 0x680#64) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗ scratchSlot (sp + 0x940#64)

set_option maxHeartbeats 400000 in
theorem step_dec2_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x4e94#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec2Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec2ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x4b6c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec2Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec2EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop dec2SubAtom parent_len dec2Regs dec2EntryStack dec2ExitStack 0x4b6c 0x324 0x328

/-! ### Loop `dec3` (`0x4f0c`, len `0x324`) -/

private def dec3SubAtom : CodeAtom := subAtom 219
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4f0c 0x324)

@[expose] def dec3Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x21 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 3) rbS.simd.v5 (dualLane s0 s1 19) rbS.simd.v7
      (dualLane s0 s1 6) rbS.simd.v9 rbS.simd.v10 (dualLane s0 s1 11)
      (dualLane s0 s1 15) rbS.simd.v13 (dualLane s0 s1 8) (dualLane s0 s1 10)
      (dualLane s0 s1 23) (dualLane s0 s1 4) (dualLane s0 s1 5) (dualLane s0 s1 0)
      (dualLane s0 s1 22) (dualLane s0 s1 24) (dualLane s0 s1 9) (dualLane s0 s1 21)
      rbS.simd.v24 (dualLane s0 s1 16) (dualLane s0 s1 14) (dualLane s0 s1 18)
      (dualLane s0 s1 20) (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 13) }

@[expose] def dec3EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x7e0#64) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x800#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x8a0#64) ∗
  scratchSlot (sp + 0x8b0#64) ∗ scratchSlot (sp + 0x8c0#64) ∗ scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x940#64)

@[expose] def dec3ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x7e0#64) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x800#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x8a0#64) ∗
  scratchSlot (sp + 0x8b0#64) ∗ scratchSlot (sp + 0x8c0#64) ∗ scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x940#64)

set_option maxHeartbeats 400000 in
theorem step_dec3_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x5230#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec3Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec3ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x4f0c#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec3Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec3EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop dec3SubAtom parent_len dec3Regs dec3EntryStack dec3ExitStack 0x4f0c 0x320 0x324

/-! ### Loop `dec4` (`0x52e0`, len `0x328`) -/

private def dec4SubAtom : CodeAtom := subAtom 220
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x52e0 0x328)

@[expose] def dec4Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x21 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 (dualLane s0 s1 19) rbS.simd.v3
      (dualLane s0 s1 17) rbS.simd.v5 rbS.simd.v6 (dualLane s0 s1 0)
      (dualLane s0 s1 22) (dualLane s0 s1 15) (dualLane s0 s1 7) (dualLane s0 s1 14)
      (dualLane s0 s1 24) (dualLane s0 s1 8) (dualLane s0 s1 18) (dualLane s0 s1 9)
      (dualLane s0 s1 6) (dualLane s0 s1 20) rbS.simd.v18 rbS.simd.v19
      (dualLane s0 s1 16) (dualLane s0 s1 13) (dualLane s0 s1 5) rbS.simd.v23
      (dualLane s0 s1 10) (dualLane s0 s1 12) (dualLane s0 s1 1) (dualLane s0 s1 11)
      (dualLane s0 s1 2) (dualLane s0 s1 21) rbS.simd.v30 (dualLane s0 s1 23) }

@[expose] def dec4EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x5b0#64) ∗ scratchSlot (sp + 0x5c0#64) ∗ scratchSlot (sp + 0x5d0#64) ∗
  scratchSlot (sp + 0x5e0#64) ∗ scratchSlot (sp + 0x5f0#64) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8d0#64) ∗ scratchSlot (sp + 0x8e0#64) ∗ scratchSlot (sp + 0x8f0#64)

@[expose] def dec4ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x5b0#64) ∗ scratchSlot (sp + 0x5c0#64) ∗ scratchSlot (sp + 0x5d0#64) ∗
  scratchSlot (sp + 0x5e0#64) ∗ scratchSlot (sp + 0x5f0#64) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8d0#64) ∗ scratchSlot (sp + 0x8e0#64) ∗ scratchSlot (sp + 0x8f0#64)

set_option maxHeartbeats 400000 in
theorem step_dec4_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x5608#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec4Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec4ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x52e0#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec4Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec4EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop dec4SubAtom parent_len dec4Regs dec4EntryStack dec4ExitStack 0x52e0 0x324 0x328

/-! ### Loop `dec5` (`0x56a8`, len `0x340`) -/

private def dec5SubAtom : CodeAtom := subAtom 221
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x56a8 0x340)

@[expose] def dec5Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x21 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 rbS.simd.v5 (dualLane s0 s1 15) rbS.simd.v7
      rbS.simd.v8 (dualLane s0 s1 0) rbS.simd.v10 (dualLane s0 s1 12)
      (dualLane s0 s1 24) (dualLane s0 s1 22) (dualLane s0 s1 13) (dualLane s0 s1 17)
      rbS.simd.v16 (dualLane s0 s1 16) (dualLane s0 s1 18) (dualLane s0 s1 14)
      rbS.simd.v20 (dualLane s0 s1 10) (dualLane s0 s1 3) (dualLane s0 s1 11)
      rbS.simd.v24 (dualLane s0 s1 20) rbS.simd.v26 rbS.simd.v27
      rbS.simd.v28 (dualLane s0 s1 21) (dualLane s0 s1 19) (dualLane s0 s1 23) }

@[expose] def dec5EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x590#64) ∗ scratchSlot (sp + 0x5a0#64) ∗ scratchSlot (sp + 0x740#64) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8d0#64) ∗ ptsTo (sp + 0x8e0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  scratchSlot (sp + 0x8f0#64)

@[expose] def dec5ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x590#64) ∗ scratchSlot (sp + 0x5a0#64) ∗ scratchSlot (sp + 0x740#64) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8d0#64) ∗ ptsTo (sp + 0x8e0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  scratchSlot (sp + 0x8f0#64)

set_option maxHeartbeats 400000 in
theorem step_dec5_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x59e8#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec5Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec5ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x56a8#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec5Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec5EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop dec5SubAtom parent_len dec5Regs dec5EntryStack dec5ExitStack 0x56a8 0x33c 0x340

/-! ### Loop `dec6` (`0x63e0`, len `0x318`) -/

private def dec6SubAtom : CodeAtom := subAtom 222
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x63e0 0x318)

@[expose] def dec6Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x21 := rcBase, x9 := off, x10 := rbS.x10, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 19) rbS.simd.v6 (dualLane s0 s1 21)
      (dualLane s0 s1 9) (dualLane s0 s1 10) (dualLane s0 s1 17) (dualLane s0 s1 8)
      (dualLane s0 s1 20) (dualLane s0 s1 15) (dualLane s0 s1 11) (dualLane s0 s1 1)
      (dualLane s0 s1 3) (dualLane s0 s1 23) rbS.simd.v18 (dualLane s0 s1 0)
      (dualLane s0 s1 16) (dualLane s0 s1 24) (dualLane s0 s1 14) (dualLane s0 s1 12)
      (dualLane s0 s1 6) (dualLane s0 s1 13) rbS.simd.v26 (dualLane s0 s1 18)
      rbS.simd.v28 (dualLane s0 s1 22) (dualLane s0 s1 7) (dualLane s0 s1 5) }

@[expose] def dec6EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x840#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x8a0#64) ∗
  scratchSlot (sp + 0x8b0#64) ∗ scratchSlot (sp + 0x8c0#64) ∗ scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗ scratchSlot (sp + 0x920#64) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane s0 s1 4))

@[expose] def dec6ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x840#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x8a0#64) ∗
  scratchSlot (sp + 0x8b0#64) ∗ scratchSlot (sp + 0x8c0#64) ∗ scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗ scratchSlot (sp + 0x920#64) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 (dualLane s0 s1 4))

set_option maxHeartbeats 400000 in
theorem step_dec6_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x66f8#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec6Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec6ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x63e0#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec6Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec6EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop dec6SubAtom parent_len dec6Regs dec6EntryStack dec6ExitStack 0x63e0 0x314 0x318

/-! ### Loop `dec7` (`0x6860`, len `0x32c`) -/

private def dec7SubAtom : CodeAtom := subAtom 223
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x6860 0x32c)

@[expose] def dec7Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x21 := rcBase, x11 := off, x12 := rbS.x12, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 rbS.simd.v5 (dualLane s0 s1 19) (dualLane s0 s1 6)
      rbS.simd.v8 (dualLane s0 s1 12) (dualLane s0 s1 8) (dualLane s0 s1 10)
      (dualLane s0 s1 14) (dualLane s0 s1 4) rbS.simd.v14 (dualLane s0 s1 9)
      (dualLane s0 s1 1) (dualLane s0 s1 20) (dualLane s0 s1 21) (dualLane s0 s1 0)
      (dualLane s0 s1 24) rbS.simd.v21 (dualLane s0 s1 13) (dualLane s0 s1 11)
      (dualLane s0 s1 15) (dualLane s0 s1 17) rbS.simd.v26 (dualLane s0 s1 18)
      (dualLane s0 s1 7) (dualLane s0 s1 23) (dualLane s0 s1 16) (dualLane s0 s1 22) }

@[expose] def dec7EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ scratchSlot (sp + 0x880#64) ∗
  scratchSlot (sp + 0x890#64) ∗ scratchSlot (sp + 0x8d0#64) ∗ scratchSlot (sp + 0x8e0#64) ∗
  scratchSlot (sp + 0x8f0#64) ∗ scratchSlot (sp + 0x920#64) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 3))

@[expose] def dec7ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ scratchSlot (sp + 0x880#64) ∗
  scratchSlot (sp + 0x890#64) ∗ scratchSlot (sp + 0x8d0#64) ∗ scratchSlot (sp + 0x8e0#64) ∗
  scratchSlot (sp + 0x8f0#64) ∗ scratchSlot (sp + 0x920#64) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 3))

set_option maxHeartbeats 400000 in
theorem step_dec7_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x6b8c#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec7Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec7ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x6860#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec7Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec7EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop dec7SubAtom parent_len dec7Regs dec7EntryStack dec7ExitStack 0x6860 0x328 0x32c

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak
