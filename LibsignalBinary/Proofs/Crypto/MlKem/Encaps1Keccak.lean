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
# 24-Round Dual-Lane `Keccak-f[1600]` Loops `E1#0..7` (`Encaps1Keccak`)

Proves all 8 inlined 24-round `SHAKE-128` permutation loops `E1#0..7` for
Incremental ML-KEM-768 via `AutoKeccakEngine` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Entails MachineRegs Reaches SimdRegs subPState regsOwn ptsTo)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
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

abbrev encapsulate1SerializedAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom

private theorem parent_len : encapsulate1SerializedAtom.bytes.length = 31732 := by decide +kernel

/-! ### Loop `e10` (`0x5b4`, len `0x314`) -/

private def e10SubAtom : CodeAtom := subAtom 208
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x5b4 0x314)

@[expose] def e10Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      (dualLane s0 s1 0) rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 17) rbS.simd.v6 (dualLane s0 s1 19)
      (dualLane s0 s1 3) rbS.simd.v9 (dualLane s0 s1 18) (dualLane s0 s1 11)
      (dualLane s0 s1 13) (dualLane s0 s1 14) rbS.simd.v14 (dualLane s0 s1 10)
      rbS.simd.v16 (dualLane s0 s1 23) (dualLane s0 s1 24) (dualLane s0 s1 5)
      (dualLane s0 s1 22) rbS.simd.v21 rbS.simd.v22 (dualLane s0 s1 6)
      (dualLane s0 s1 21) (dualLane s0 s1 20) (dualLane s0 s1 12) (dualLane s0 s1 16)
      (dualLane s0 s1 1) (dualLane s0 s1 2) (dualLane s0 s1 15) rbS.simd.v31 }

@[expose] def e10EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x5e0#64) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  scratchSlot (sp + 0x610#64) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x890#64) ∗ scratchSlot (sp + 0x8a0#64)

@[expose] def e10ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x5e0#64) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  scratchSlot (sp + 0x610#64) ∗ ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x890#64) ∗ scratchSlot (sp + 0x8a0#64)

set_option maxHeartbeats 400000 in
theorem step_e10_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e10Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e10ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x5b4#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e10Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e10EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop e10SubAtom parent_len e10Regs e10EntryStack e10ExitStack 0x5b4 0x310 0x314

/-! ### Loop `e11` (`0x974`, len `0x320`) -/

private def e11SubAtom : CodeAtom := subAtom 209
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x974 0x320)

@[expose] def e11Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 (dualLane s0 s1 1) rbS.simd.v2 (dualLane s0 s1 2)
      (dualLane s0 s1 18) rbS.simd.v5 (dualLane s0 s1 19) (dualLane s0 s1 15)
      (dualLane s0 s1 3) rbS.simd.v9 (dualLane s0 s1 14) (dualLane s0 s1 12)
      (dualLane s0 s1 16) (dualLane s0 s1 7) (dualLane s0 s1 10) (dualLane s0 s1 9)
      (dualLane s0 s1 6) (dualLane s0 s1 0) (dualLane s0 s1 5) (dualLane s0 s1 23)
      (dualLane s0 s1 24) rbS.simd.v21 rbS.simd.v22 rbS.simd.v23
      (dualLane s0 s1 20) (dualLane s0 s1 17) (dualLane s0 s1 11) (dualLane s0 s1 21)
      (dualLane s0 s1 8) rbS.simd.v29 (dualLane s0 s1 13) (dualLane s0 s1 22) }

@[expose] def e11EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x510#64) ∗ scratchSlot (sp + 0x520#64) ∗ scratchSlot (sp + 0x590#64) ∗
  scratchSlot (sp + 0x5a0#64) ∗ scratchSlot (sp + 0x5b0#64) ∗ scratchSlot (sp + 0x5c0#64) ∗
  scratchSlot (sp + 0x5d0#64) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x880#64) ∗ scratchSlot (sp + 0x8a0#64)

@[expose] def e11ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane s0 s1 6)) ∗ scratchSlot (sp + 0x590#64) ∗
  scratchSlot (sp + 0x5a0#64) ∗ scratchSlot (sp + 0x5b0#64) ∗ scratchSlot (sp + 0x5c0#64) ∗
  scratchSlot (sp + 0x5d0#64) ∗ ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x8a0#64)

set_option maxHeartbeats 400000 in
theorem step_e11_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0xc94#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e11Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e11ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x974#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e11Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e11EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop e11SubAtom parent_len e11Regs e11EntryStack e11ExitStack 0x974 0x31c 0x320

/-! ### Loop `e12` (`0xd4c`, len `0x334`) -/

private def e12SubAtom : CodeAtom := subAtom 210
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0xd4c 0x334)

@[expose] def e12Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 (dualLane s0 s1 1) (dualLane s0 s1 2)
      rbS.simd.v4 rbS.simd.v5 (dualLane s0 s1 0) rbS.simd.v7
      (dualLane s0 s1 10) (dualLane s0 s1 18) (dualLane s0 s1 13) (dualLane s0 s1 6)
      (dualLane s0 s1 14) (dualLane s0 s1 11) rbS.simd.v14 (dualLane s0 s1 9)
      (dualLane s0 s1 23) (dualLane s0 s1 20) (dualLane s0 s1 5) rbS.simd.v19
      (dualLane s0 s1 22) (dualLane s0 s1 24) rbS.simd.v22 (dualLane s0 s1 21)
      rbS.simd.v24 (dualLane s0 s1 16) (dualLane s0 s1 19) rbS.simd.v27
      (dualLane s0 s1 7) (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 15) }

@[expose] def e12EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4f0#64) ∗ scratchSlot (sp + 0x500#64) ∗ scratchSlot (sp + 0x540#64) ∗
  scratchSlot (sp + 0x550#64) ∗ scratchSlot (sp + 0x560#64) ∗ scratchSlot (sp + 0x570#64) ∗
  scratchSlot (sp + 0x580#64) ∗ ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x890#64)

@[expose] def e12ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x4f0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x500#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x540#64) ∗
  scratchSlot (sp + 0x550#64) ∗ scratchSlot (sp + 0x560#64) ∗ scratchSlot (sp + 0x570#64) ∗
  scratchSlot (sp + 0x580#64) ∗ ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 4)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x890#64)

set_option maxHeartbeats 400000 in
theorem step_e12_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x1080#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e12Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e12ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0xd4c#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e12Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e12EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop e12SubAtom parent_len e12Regs e12EntryStack e12ExitStack 0xd4c 0x330 0x334

/-! ### Loop `e13` (`0x10fc`, len `0x32c`) -/

private def e13SubAtom : CodeAtom := subAtom 211
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x10fc 0x32c)

@[expose] def e13Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 3) rbS.simd.v5 (dualLane s0 s1 19) rbS.simd.v7
      rbS.simd.v8 (dualLane s0 s1 0) (dualLane s0 s1 8) rbS.simd.v11
      (dualLane s0 s1 2) (dualLane s0 s1 6) (dualLane s0 s1 11) (dualLane s0 s1 10)
      (dualLane s0 s1 23) rbS.simd.v17 rbS.simd.v18 (dualLane s0 s1 5)
      (dualLane s0 s1 22) (dualLane s0 s1 24) (dualLane s0 s1 9) (dualLane s0 s1 21)
      (dualLane s0 s1 4) (dualLane s0 s1 16) rbS.simd.v26 (dualLane s0 s1 18)
      (dualLane s0 s1 20) (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 13) }

@[expose] def e13EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x6a0#64) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x7e0#64) ∗ scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x840#64) ∗
  scratchSlot (sp + 0x850#64) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 14)) ∗
  scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x890#64)

@[expose] def e13ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x6a0#64) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 15)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x770#64) ∗
  scratchSlot (sp + 0x7e0#64) ∗ scratchSlot (sp + 0x830#64) ∗ scratchSlot (sp + 0x840#64) ∗
  scratchSlot (sp + 0x850#64) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane s0 s1 14)) ∗
  scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x890#64)

set_option maxHeartbeats 400000 in
theorem step_e13_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x1428#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e13Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e13ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x10fc#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e13Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e13EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop e13SubAtom parent_len e13Regs e13EntryStack e13ExitStack 0x10fc 0x328 0x32c

/-! ### Loop `e14` (`0x14d4`, len `0x338`) -/

private def e14SubAtom : CodeAtom := subAtom 212
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x14d4 0x338)

@[expose] def e14Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      (dualLane s0 s1 18) rbS.simd.v5 rbS.simd.v6 rbS.simd.v7
      (dualLane s0 s1 6) (dualLane s0 s1 10) (dualLane s0 s1 24) (dualLane s0 s1 21)
      (dualLane s0 s1 1) (dualLane s0 s1 13) (dualLane s0 s1 4) (dualLane s0 s1 9)
      rbS.simd.v16 (dualLane s0 s1 20) (dualLane s0 s1 0) (dualLane s0 s1 5)
      (dualLane s0 s1 17) (dualLane s0 s1 12) rbS.simd.v22 rbS.simd.v23
      (dualLane s0 s1 19) (dualLane s0 s1 14) (dualLane s0 s1 16) (dualLane s0 s1 11)
      (dualLane s0 s1 2) (dualLane s0 s1 15) rbS.simd.v30 (dualLane s0 s1 22) }

@[expose] def e14EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4b0#64) ∗ scratchSlot (sp + 0x4c0#64) ∗ scratchSlot (sp + 0x4d0#64) ∗
  scratchSlot (sp + 0x4e0#64) ∗ ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

@[expose] def e14ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4b0#64) ∗ scratchSlot (sp + 0x4c0#64) ∗ scratchSlot (sp + 0x4d0#64) ∗
  scratchSlot (sp + 0x4e0#64) ∗ ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

set_option maxHeartbeats 400000 in
theorem step_e14_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x180c#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e14Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e14ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x14d4#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e14Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e14EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop e14SubAtom parent_len e14Regs e14EntryStack e14ExitStack 0x14d4 0x334 0x338

/-! ### Loop `e15` (`0x18a8`, len `0x340`) -/

private def e15SubAtom : CodeAtom := subAtom 213
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x18a8 0x340)

@[expose] def e15Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x8 := off, x9 := rbS.x9, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 rbS.simd.v5 (dualLane s0 s1 12) (dualLane s0 s1 20)
      (dualLane s0 s1 4) rbS.simd.v9 (dualLane s0 s1 24) (dualLane s0 s1 21)
      rbS.simd.v12 (dualLane s0 s1 17) (dualLane s0 s1 9) (dualLane s0 s1 15)
      (dualLane s0 s1 0) (dualLane s0 s1 16) rbS.simd.v18 (dualLane s0 s1 14)
      rbS.simd.v20 (dualLane s0 s1 2) rbS.simd.v22 (dualLane s0 s1 11)
      rbS.simd.v24 rbS.simd.v25 (dualLane s0 s1 18) rbS.simd.v27
      rbS.simd.v28 rbS.simd.v29 (dualLane s0 s1 19) (dualLane s0 s1 22) }

@[expose] def e15EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4a0#64) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x660#64) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ scratchSlot (sp + 0x7c0#64) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

@[expose] def e15ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4a0#64) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane s0 s1 7)) ∗ scratchSlot (sp + 0x660#64) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 8)) ∗ scratchSlot (sp + 0x7c0#64) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

set_option maxHeartbeats 400000 in
theorem step_e15_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e15Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e15ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x18a8#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e15Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e15EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop e15SubAtom parent_len e15Regs e15EntryStack e15ExitStack 0x18a8 0x33c 0x340

/-! ### Loop `e16` (`0x25e0`, len `0x324`) -/

private def e16SubAtom : CodeAtom := subAtom 214
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x25e0 0x324)

@[expose] def e16Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x9 := off, x10 := rbS.x10, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 rbS.simd.v5 (dualLane s0 s1 21) (dualLane s0 s1 22)
      (dualLane s0 s1 10) (dualLane s0 s1 12) (dualLane s0 s1 17) (dualLane s0 s1 9)
      (dualLane s0 s1 20) (dualLane s0 s1 15) (dualLane s0 s1 8) (dualLane s0 s1 1)
      (dualLane s0 s1 6) rbS.simd.v17 (dualLane s0 s1 0) (dualLane s0 s1 23)
      rbS.simd.v20 (dualLane s0 s1 5) (dualLane s0 s1 14) (dualLane s0 s1 16)
      (dualLane s0 s1 13) (dualLane s0 s1 11) rbS.simd.v26 (dualLane s0 s1 19)
      (dualLane s0 s1 24) rbS.simd.v29 (dualLane s0 s1 7) (dualLane s0 s1 18) }

@[expose] def e16EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x790#64) ∗ scratchSlot (sp + 0x7a0#64) ∗ scratchSlot (sp + 0x7b0#64) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x830#64) ∗
  scratchSlot (sp + 0x840#64) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  scratchSlot (sp + 0x860#64) ∗ scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x880#64) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane s0 s1 4))

@[expose] def e16ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x790#64) ∗ scratchSlot (sp + 0x7a0#64) ∗ scratchSlot (sp + 0x7b0#64) ∗
  ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗ scratchSlot (sp + 0x830#64) ∗
  scratchSlot (sp + 0x840#64) ∗ ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  scratchSlot (sp + 0x860#64) ∗ scratchSlot (sp + 0x870#64) ∗ scratchSlot (sp + 0x880#64) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane s0 s1 4))

set_option maxHeartbeats 400000 in
theorem step_e16_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x2904#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e16Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e16ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x25e0#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e16Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e16EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop e16SubAtom parent_len e16Regs e16EntryStack e16ExitStack 0x25e0 0x320 0x324

/-! ### Loop `e17` (`0x2a74`, len `0x304`) -/

private def e17SubAtom : CodeAtom := subAtom 215
  (slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x2a74 0x304)

@[expose] def e17Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp, x19 := rcBase, x11 := off, x12 := rbS.x12, pstate := rbS.pstate
    simd := SimdRegs.mk
      rbS.simd.v0 rbS.simd.v1 rbS.simd.v2 rbS.simd.v3
      rbS.simd.v4 (dualLane s0 s1 19) (dualLane s0 s1 18) (dualLane s0 s1 21)
      (dualLane s0 s1 5) (dualLane s0 s1 3) (dualLane s0 s1 2) (dualLane s0 s1 10)
      (dualLane s0 s1 14) (dualLane s0 s1 4) (dualLane s0 s1 9) (dualLane s0 s1 8)
      rbS.simd.v16 rbS.simd.v17 (dualLane s0 s1 0) (dualLane s0 s1 24)
      (dualLane s0 s1 17) (dualLane s0 s1 12) (dualLane s0 s1 13) (dualLane s0 s1 11)
      (dualLane s0 s1 16) (dualLane s0 s1 6) (dualLane s0 s1 1) (dualLane s0 s1 20)
      (dualLane s0 s1 7) (dualLane s0 s1 22) (dualLane s0 s1 15) rbS.simd.v31 }

@[expose] def e17EntryStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x780#64) ∗ scratchSlot (sp + 0x7c0#64) ∗ scratchSlot (sp + 0x7d0#64) ∗
  scratchSlot (sp + 0x7f0#64) ∗ scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗
  scratchSlot (sp + 0x820#64) ∗ scratchSlot (sp + 0x880#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

@[expose] def e17ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x780#64) ∗ scratchSlot (sp + 0x7c0#64) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗ scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗ scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x880#64) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

set_option maxHeartbeats 400000 in
theorem step_e17_loop {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x2d78#64)
        (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e17Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e17ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl0.atomAddr encapsulate1SerializedAtom.id + 0x2a74#64)
      (CodeAtomLoaded encapsulate1SerializedAtom pl0 ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e17Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e17EntryStack sp s0 s1 ∗ R) post := by
  keccak_auto_inlined_loop e17SubAtom parent_len e17Regs e17EntryStack e17ExitStack 0x2a74 0x300 0x304

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak
