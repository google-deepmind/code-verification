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
# 24-Round Dual-Lane `Keccak-f[1600]` Loops `KP#0..7` (`FromSeedKeccak`)

Proves all 8 inlined 24-round `SHAKE-128` permutation loops `KP#0..7` for
Incremental ML-KEM-768 via `AutoKeccakEngine` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches SimdRegs subPState regsOwn ptsTo)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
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

abbrev generateKeypairAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom

private theorem parent_len : generateKeypairAtom.bytes.length = 30864 := by decide +kernel

/-! ### Loop `kp0` (`0x384`, len `0x30c`) -/

private def kp0SubAtom : CodeAtom := subAtom 200
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x384 0x30c)

@[expose] def kp0Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 18) rbS.simd.v6 (dualLane s0 s1 19)
      (dualLane s0 s1 2) (dualLane s0 s1 7) (dualLane s0 s1 8) (dualLane s0 s1 11)
      (dualLane s0 s1 15) (dualLane s0 s1 0) (dualLane s0 s1 5) (dualLane s0 s1 10)
      rbS.simd.v16 (dualLane s0 s1 23) rbS.simd.v18 rbS.simd.v19
      (dualLane s0 s1 22) (dualLane s0 s1 24) (dualLane s0 s1 12) (dualLane s0 s1 1)
      (dualLane s0 s1 21) (dualLane s0 s1 20) (dualLane s0 s1 17) (dualLane s0 s1 16)
      (dualLane s0 s1 6) (dualLane s0 s1 9) (dualLane s0 s1 14) (dualLane s0 s1 13) }

@[expose] def kp0EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x640#64) ∗ scratchSlot (sp + 0x650#64) ∗ scratchSlot (sp + 0x660#64) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ scratchSlot (sp + 0x680#64) ∗
  scratchSlot (sp + 0x690#64) ∗ scratchSlot (sp + 0x890#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x8c0#64)

@[expose] def kp0ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x650#64) ∗
  scratchSlot (sp + 0x660#64) ∗ ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  scratchSlot (sp + 0x680#64) ∗ scratchSlot (sp + 0x690#64) ∗ scratchSlot (sp + 0x890#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x8c0#64)

set_option maxHeartbeats 400000 in
theorem step_kp0_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x690#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp0Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp0ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x384#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp0Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp0EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop kp0SubAtom parent_len kp0Regs kp0EntryStack kp0ExitStack 0x384 0x308 0x30c

/-! ### Loop `kp1` (`0x750`, len `0x320`) -/

private def kp1SubAtom : CodeAtom := subAtom 201
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x750 0x320)

@[expose] def kp1Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 (dualLane s0 s1 1) rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 3) rbS.simd.v5 (dualLane s0 s1 19) (dualLane s0 s1 5)
      (dualLane s0 s1 8) rbS.simd.v9 (dualLane s0 s1 22) (dualLane s0 s1 10)
      (dualLane s0 s1 16) (dualLane s0 s1 11) (dualLane s0 s1 9) (dualLane s0 s1 14)
      (dualLane s0 s1 18) (dualLane s0 s1 0) rbS.simd.v18 (dualLane s0 s1 23)
      (dualLane s0 s1 24) rbS.simd.v21 rbS.simd.v22 (dualLane s0 s1 6)
      (dualLane s0 s1 20) (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 21)
      (dualLane s0 s1 2) rbS.simd.v29 (dualLane s0 s1 13) (dualLane s0 s1 15) }

@[expose] def kp1EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x580#64) ∗ scratchSlot (sp + 0x590#64) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x600#64) ∗
  scratchSlot (sp + 0x610#64) ∗ scratchSlot (sp + 0x620#64) ∗ scratchSlot (sp + 0x630#64) ∗
  scratchSlot (sp + 0x790#64) ∗ scratchSlot (sp + 0x840#64) ∗ scratchSlot (sp + 0x870#64) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x8c0#64)

@[expose] def kp1ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x580#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x590#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x600#64) ∗
  scratchSlot (sp + 0x610#64) ∗ scratchSlot (sp + 0x620#64) ∗ scratchSlot (sp + 0x630#64) ∗
  scratchSlot (sp + 0x790#64) ∗ scratchSlot (sp + 0x840#64) ∗ scratchSlot (sp + 0x870#64) ∗
  ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x8c0#64)

set_option maxHeartbeats 400000 in
theorem step_kp1_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0xa70#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp1Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp1ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x750#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp1Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp1EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop kp1SubAtom parent_len kp1Regs kp1EntryStack kp1ExitStack 0x750 0x31c 0x320

/-! ### Loop `kp2` (`0xb2c`, len `0x32c`) -/

private def kp2SubAtom : CodeAtom := subAtom 202
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0xb2c 0x32c)

@[expose] def kp2Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 (dualLane s0 s1 1) (dualLane s0 s1 2) rbS.simd.v3
      (dualLane s0 s1 3) rbS.simd.v5 (dualLane s0 s1 19) (dualLane s0 s1 10)
      (dualLane s0 s1 13) (dualLane s0 s1 18) (dualLane s0 s1 11) (dualLane s0 s1 6)
      (dualLane s0 s1 14) (dualLane s0 s1 7) rbS.simd.v14 (dualLane s0 s1 9)
      (dualLane s0 s1 23) (dualLane s0 s1 20) (dualLane s0 s1 5) (dualLane s0 s1 0)
      (dualLane s0 s1 22) (dualLane s0 s1 24) rbS.simd.v22 (dualLane s0 s1 21)
      rbS.simd.v24 (dualLane s0 s1 16) (dualLane s0 s1 17) rbS.simd.v27
      rbS.simd.v28 rbS.simd.v29 (dualLane s0 s1 12) (dualLane s0 s1 15) }

@[expose] def kp2EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x560#64) ∗ scratchSlot (sp + 0x570#64) ∗ scratchSlot (sp + 0x5b0#64) ∗
  scratchSlot (sp + 0x5c0#64) ∗ scratchSlot (sp + 0x5d0#64) ∗ scratchSlot (sp + 0x5e0#64) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8c0#64)

@[expose] def kp2ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x560#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x570#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x5b0#64) ∗
  scratchSlot (sp + 0x5c0#64) ∗ scratchSlot (sp + 0x5d0#64) ∗ scratchSlot (sp + 0x5e0#64) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8c0#64)

set_option maxHeartbeats 400000 in
theorem step_kp2_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0xe58#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp2Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp2ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0xb2c#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp2Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp2EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop kp2SubAtom parent_len kp2Regs kp2EntryStack kp2ExitStack 0xb2c 0x328 0x32c

/-! ### Loop `kp3` (`0xecc`, len `0x328`) -/

private def kp3SubAtom : CodeAtom := subAtom 203
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0xecc 0x328)

@[expose] def kp3Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 3) rbS.simd.v5 (dualLane s0 s1 19) rbS.simd.v7
      (dualLane s0 s1 10) rbS.simd.v9 (dualLane s0 s1 8) (dualLane s0 s1 13)
      (dualLane s0 s1 15) rbS.simd.v13 (dualLane s0 s1 20) (dualLane s0 s1 14)
      (dualLane s0 s1 23) (dualLane s0 s1 4) (dualLane s0 s1 5) (dualLane s0 s1 0)
      (dualLane s0 s1 22) (dualLane s0 s1 24) (dualLane s0 s1 9) (dualLane s0 s1 21)
      rbS.simd.v24 (dualLane s0 s1 16) (dualLane s0 s1 11) (dualLane s0 s1 18)
      rbS.simd.v28 (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 6) }

@[expose] def kp3EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x6a0#64) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  scratchSlot (sp + 0x750#64) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x850#64) ∗ scratchSlot (sp + 0x880#64) ∗
  scratchSlot (sp + 0x890#64) ∗ scratchSlot (sp + 0x8c0#64)

@[expose] def kp3ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x750#64) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x850#64) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8c0#64)

set_option maxHeartbeats 400000 in
theorem step_kp3_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x11f4#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp3Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp3ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0xecc#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp3Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp3EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop kp3SubAtom parent_len kp3Regs kp3EntryStack kp3ExitStack 0xecc 0x324 0x328

/-! ### Loop `kp4` (`0x12a0`, len `0x330`) -/

private def kp4SubAtom : CodeAtom := subAtom 204
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x12a0 0x330)

@[expose] def kp4Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 17) (dualLane s0 s1 2) rbS.simd.v6 (dualLane s0 s1 0)
      (dualLane s0 s1 22) (dualLane s0 s1 10) (dualLane s0 s1 18) rbS.simd.v11
      (dualLane s0 s1 24) (dualLane s0 s1 8) (dualLane s0 s1 4) (dualLane s0 s1 13)
      (dualLane s0 s1 6) (dualLane s0 s1 19) rbS.simd.v18 rbS.simd.v19
      (dualLane s0 s1 16) (dualLane s0 s1 11) (dualLane s0 s1 5) (dualLane s0 s1 12)
      (dualLane s0 s1 20) (dualLane s0 s1 1) rbS.simd.v26 (dualLane s0 s1 21)
      (dualLane s0 s1 9) (dualLane s0 s1 15) (dualLane s0 s1 14) (dualLane s0 s1 23) }

@[expose] def kp4EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4f0#64) ∗ scratchSlot (sp + 0x500#64) ∗ scratchSlot (sp + 0x510#64) ∗
  scratchSlot (sp + 0x520#64) ∗ scratchSlot (sp + 0x530#64) ∗ scratchSlot (sp + 0x540#64) ∗
  scratchSlot (sp + 0x550#64) ∗ ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x840#64) ∗
  scratchSlot (sp + 0x860#64) ∗ scratchSlot (sp + 0x870#64)

@[expose] def kp4ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x4f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x500#64) ∗
  scratchSlot (sp + 0x510#64) ∗ scratchSlot (sp + 0x520#64) ∗ scratchSlot (sp + 0x530#64) ∗
  scratchSlot (sp + 0x540#64) ∗ scratchSlot (sp + 0x550#64) ∗
  ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x840#64) ∗
  scratchSlot (sp + 0x860#64) ∗ scratchSlot (sp + 0x870#64)

set_option maxHeartbeats 400000 in
theorem step_kp4_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x15d0#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp4Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp4ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x12a0#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp4Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp4EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop kp4SubAtom parent_len kp4Regs kp4EntryStack kp4ExitStack 0x12a0 0x32c 0x330

/-! ### Loop `kp5` (`0x1664`, len `0x328`) -/

private def kp5SubAtom : CodeAtom := subAtom 205
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x1664 0x328)

@[expose] def kp5Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 rbS.simd.v5 (dualLane s0 s1 17) rbS.simd.v7
      (dualLane s0 s1 22) rbS.simd.v9 (dualLane s0 s1 15) (dualLane s0 s1 8)
      (dualLane s0 s1 24) (dualLane s0 s1 9) (dualLane s0 s1 0) (dualLane s0 s1 12)
      rbS.simd.v16 (dualLane s0 s1 16) (dualLane s0 s1 18) (dualLane s0 s1 14)
      rbS.simd.v20 (dualLane s0 s1 21) (dualLane s0 s1 3) (dualLane s0 s1 11)
      (dualLane s0 s1 20) rbS.simd.v25 rbS.simd.v26 rbS.simd.v27
      rbS.simd.v28 rbS.simd.v29 (dualLane s0 s1 19) (dualLane s0 s1 23) }

@[expose] def kp5EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ scratchSlot (sp + 0x6d0#64) ∗
  ptsTo (sp + 0x6e0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane s0 s1 13)) ∗ scratchSlot (sp + 0x7e0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x840#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x870#64)

@[expose] def kp5ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane s0 s1 5)) ∗ scratchSlot (sp + 0x6d0#64) ∗
  ptsTo (sp + 0x6e0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x700#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane s0 s1 13)) ∗ scratchSlot (sp + 0x7e0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x840#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x870#64)

set_option maxHeartbeats 400000 in
theorem step_kp5_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x198c#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp5Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp5ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x1664#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp5Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp5EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop kp5SubAtom parent_len kp5Regs kp5EntryStack kp5ExitStack 0x1664 0x324 0x328

/-! ### Loop `kp6` (`0x237c`, len `0x31c`) -/

private def kp6SubAtom : CodeAtom := subAtom 206
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x237c 0x31c)

@[expose] def kp6Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 19) rbS.simd.v6 (dualLane s0 s1 21)
      (dualLane s0 s1 9) (dualLane s0 s1 12) (dualLane s0 s1 17) (dualLane s0 s1 8)
      (dualLane s0 s1 20) (dualLane s0 s1 15) (dualLane s0 s1 11) (dualLane s0 s1 1)
      (dualLane s0 s1 6) (dualLane s0 s1 23) rbS.simd.v18 (dualLane s0 s1 0)
      (dualLane s0 s1 24) rbS.simd.v21 (dualLane s0 s1 14) (dualLane s0 s1 16)
      (dualLane s0 s1 10) (dualLane s0 s1 13) rbS.simd.v26 (dualLane s0 s1 18)
      rbS.simd.v28 (dualLane s0 s1 22) (dualLane s0 s1 7) (dualLane s0 s1 5) }

@[expose] def kp6EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x7b0#64) ∗ scratchSlot (sp + 0x7c0#64) ∗ scratchSlot (sp + 0x7d0#64) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x850#64) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8a0#64) ∗ ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane s0 s1 4))

@[expose] def kp6ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x7b0#64) ∗ scratchSlot (sp + 0x7c0#64) ∗ scratchSlot (sp + 0x7d0#64) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x850#64) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 3)) ∗ scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8a0#64) ∗ ptsTo (sp + 0x8c0#64) .full (leBytes128 (dualLane s0 s1 4))

set_option maxHeartbeats 400000 in
theorem step_kp6_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x2698#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp6Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp6ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x237c#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp6Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp6EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop kp6SubAtom parent_len kp6Regs kp6EntryStack kp6ExitStack 0x237c 0x318 0x31c

/-! ### Loop `kp7` (`0x2804`, len `0x324`) -/

private def kp7SubAtom : CodeAtom := subAtom 207
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x2804 0x324)

@[expose] def kp7Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x28 := rcBase, x10 := off, x11 := rbS.x11, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 19) rbS.simd.v6 (dualLane s0 s1 1)
      (dualLane s0 s1 20) (dualLane s0 s1 11) rbS.simd.v10 (dualLane s0 s1 10)
      (dualLane s0 s1 15) (dualLane s0 s1 5) (dualLane s0 s1 9) (dualLane s0 s1 8)
      (dualLane s0 s1 2) (dualLane s0 s1 22) (dualLane s0 s1 23) (dualLane s0 s1 0)
      (dualLane s0 s1 24) (dualLane s0 s1 12) (dualLane s0 s1 14) (dualLane s0 s1 18)
      (dualLane s0 s1 16) (dualLane s0 s1 17) (dualLane s0 s1 6) (dualLane s0 s1 7)
      rbS.simd.v28 rbS.simd.v29 (dualLane s0 s1 13) (dualLane s0 s1 21) }

@[expose] def kp7EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x770#64) ∗ scratchSlot (sp + 0x780#64) ∗ scratchSlot (sp + 0x790#64) ∗
  scratchSlot (sp + 0x7a0#64) ∗ scratchSlot (sp + 0x7e0#64) ∗ scratchSlot (sp + 0x800#64) ∗
  scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x840#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x870#64) ∗
  scratchSlot (sp + 0x8a0#64) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 3))

@[expose] def kp7ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x770#64) ∗ scratchSlot (sp + 0x780#64) ∗ scratchSlot (sp + 0x790#64) ∗
  scratchSlot (sp + 0x7a0#64) ∗ scratchSlot (sp + 0x7e0#64) ∗ scratchSlot (sp + 0x800#64) ∗
  scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x840#64) ∗
  ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x870#64) ∗
  scratchSlot (sp + 0x8a0#64) ∗ ptsTo (sp + 0x8b0#64) .full (leBytes128 (dualLane s0 s1 3))

set_option maxHeartbeats 400000 in
theorem step_kp7_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x2b28#64)
        (CodeAtomLoaded generateKeypairAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp7Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp7ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr generateKeypairAtom.id + 0x2804#64)
      (CodeAtomLoaded generateKeypairAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp7Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp7EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop kp7SubAtom parent_len kp7Regs kp7EntryStack kp7ExitStack 0x2804 0x320 0x324

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak
