/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak01
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak23
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak45
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak01
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak23
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak45

/-!
# `SampleNTT` Row Sponge Loops `E1#0..E1#5` (`Encaps1SampleSponge`)

Proves the per-row 6-permutation `SHAKE-128` sponge block (`+0x0504 .. +0x1be8`) of
`encapsulate1SerializedAtom` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  MachineRegs SimdRegs SepProp Reaches AbiCallOk StackBelow
  regsOwn ptsTo ptsToUninit ptsTo_append ptsToUninit_add
)
open Carbon.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (memset_uninit_sym_ok)
open LibsignalBinary.Generated.Crypto (libcrux_ml_kem_cst16_off0Atom libcrux_ml_kem_cst16_off10Atom libcrux_ml_kem_cst16_off20Atom)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (
  encapsulate1SerializedAtom Encaps1Placement Encaps1LoadedCtx ctx_ser ctx_memset dup_ctx_roData
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Prologue (
  seedDupVec seedDupSlots sampleNttConstSlots sampleNttOuterRegs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase (
  sAbs colState0 sampleNttConstKeep cst0Vec cst10Vec cst20Vec ctx_rc seedDupVec_eq_dualLane
  zero_eq_dualLane_colState0 fneg0_eq_dualLane_colState0 rawSlots16 materialize_rawSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane lane64_dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  shake128InitState_getD keccakAbsorb_shake128_seed34
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak01 (
  e10Regs e10EntryStack e10ExitStack step_e10_loop
  e11Regs e11EntryStack e11ExitStack step_e11_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak23 (
  e12Regs e12EntryStack e12ExitStack step_e12_loop
  e13Regs e13EntryStack e13ExitStack step_e13_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak45 (
  e14Regs e14EntryStack e14ExitStack step_e14_loop
  e15Regs e15EntryStack e15ExitStack step_e15_loop
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (KeccakState keccakF1600)

/-! ## 1. Post-Sponge (`+0x1be8`) Register & Stack Invariant -/

/-- Register file at `+0x1be8` after all 6 sponge loops `E1#0..E1#5`. -/
@[expose] def sponge6ExitRegs (rb : MachineRegs) (pl : LinkPlacement) (sp : BitVec 64) (r : Nat)
    (_sA1 _sB1 _sC1 _sA2 _sB2 _sC2 _sA3 _sB3 sC3 : KeccakState) : MachineRegs :=
  { rb with
    sp := sp, x8 := 0xc0#64, x19 := pl.atomAddr keccakRcAtom.id,
    x20 := sp + 0x10d0#64, x21 := sp + 0x30c0#64, x22 := BitVec.ofNat 64 r,
    x23 := sp + 0x9b8#64, x24 := 544#64, x25 := sp + 0x37c8#64,
    x26 := (sp + 0x36c0#64) + 11#64, x27 := 256#64, x28 := sp + 0x36c0#64, x29 := sp + 0x4240#64,
    simd := SimdRegs.mk
      rb.simd.v0 rb.simd.v1 rb.simd.v2 rb.simd.v3
      rb.simd.v4 rb.simd.v5 (dualLane sC3 sC3 12) (dualLane sC3 sC3 20)
      (dualLane sC3 sC3 4) rb.simd.v9 (dualLane sC3 sC3 24) (dualLane sC3 sC3 21)
      rb.simd.v12 (dualLane sC3 sC3 17) (dualLane sC3 sC3 9) (dualLane sC3 sC3 15)
      (dualLane sC3 sC3 0) (dualLane sC3 sC3 16) rb.simd.v18 (dualLane sC3 sC3 14)
      rb.simd.v20 (dualLane sC3 sC3 2) rb.simd.v22 (dualLane sC3 sC3 11)
      rb.simd.v24 rb.simd.v25 (dualLane sC3 sC3 18) rb.simd.v27
      rb.simd.v28 rb.simd.v29 (dualLane sC3 sC3 19) (dualLane sC3 sC3 22) }

/-- All `128 × 16`-byte stack slots in `[sp + 0x60 .. sp + 0x150) ∪ [sp + 0x1a0 .. sp + 0x8b0)` at `+0x1be8`. -/
@[expose] def sponge6ExitStack (sp : BitVec 64)
    (sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState) : SepProp :=
  ptsTo (sp + 0x60#64) .full (leBytes128 (dualLane sC2 sC2 20)) ∗ ptsTo (sp + 0x70#64) .full (leBytes128 (dualLane sC2 sC2 0)) ∗
  ptsTo (sp + 0x80#64) .full (leBytes128 (dualLane sC2 sC2 15)) ∗ ptsTo (sp + 0x90#64) .full (leBytes128 (dualLane sC2 sC2 10)) ∗
  ptsTo (sp + 0xa0#64) .full (leBytes128 (dualLane sC2 sC2 16)) ∗ ptsTo (sp + 0xb0#64) .full (leBytes128 (dualLane sC2 sC2 5)) ∗
  ptsTo (sp + 0xc0#64) .full (leBytes128 (dualLane sC2 sC2 17)) ∗ ptsTo (sp + 0xd0#64) .full (leBytes128 (dualLane sC2 sC2 11)) ∗
  ptsTo (sp + 0xe0#64) .full (leBytes128 (dualLane sC2 sC2 6)) ∗ ptsTo (sp + 0xf0#64) .full (leBytes128 (dualLane sC2 sC2 1)) ∗
  ptsTo (sp + 0x100#64) .full (leBytes128 (dualLane sC2 sC2 12)) ∗ ptsTo (sp + 0x110#64) .full (leBytes128 (dualLane sC2 sC2 18)) ∗
  ptsTo (sp + 0x120#64) .full (leBytes128 (dualLane sC2 sC2 2)) ∗ ptsTo (sp + 0x130#64) .full (leBytes128 (dualLane sC2 sC2 14)) ∗
  ptsTo (sp + 0x140#64) .full (leBytes128 (dualLane sA2 sB2 20)) ∗ ptsTo (sp + 0x1a0#64) .full (leBytes128 (dualLane sA2 sB2 0)) ∗
  ptsTo (sp + 0x1b0#64) .full (leBytes128 (dualLane sA2 sB2 10)) ∗ ptsTo (sp + 0x1c0#64) .full (leBytes128 (dualLane sA2 sB2 5)) ∗
  ptsTo (sp + 0x1d0#64) .full (leBytes128 (dualLane sA2 sB2 15)) ∗ ptsTo (sp + 0x1e0#64) .full (leBytes128 (dualLane sA2 sB2 6)) ∗
  ptsTo (sp + 0x1f0#64) .full (leBytes128 (dualLane sA2 sB2 16)) ∗ ptsTo (sp + 0x200#64) .full (leBytes128 (dualLane sA2 sB2 11)) ∗
  ptsTo (sp + 0x210#64) .full (leBytes128 (dualLane sA2 sB2 12)) ∗ ptsTo (sp + 0x220#64) .full (leBytes128 (dualLane sA2 sB2 7)) ∗
  ptsTo (sp + 0x230#64) .full (leBytes128 (dualLane sA2 sB2 18)) ∗ ptsTo (sp + 0x240#64) .full (leBytes128 (dualLane sC1 sC1 20)) ∗
  ptsTo (sp + 0x250#64) .full (leBytes128 (dualLane sC1 sC1 0)) ∗ ptsTo (sp + 0x260#64) .full (leBytes128 (dualLane sC1 sC1 15)) ∗
  ptsTo (sp + 0x270#64) .full (leBytes128 (dualLane sC1 sC1 5)) ∗ ptsTo (sp + 0x280#64) .full (leBytes128 (dualLane sC1 sC1 10)) ∗
  ptsTo (sp + 0x290#64) .full (leBytes128 (dualLane sC1 sC1 16)) ∗ ptsTo (sp + 0x2a0#64) .full (leBytes128 (dualLane sC1 sC1 17)) ∗
  ptsTo (sp + 0x2b0#64) .full (leBytes128 (dualLane sC1 sC1 11)) ∗ ptsTo (sp + 0x2c0#64) .full (leBytes128 (dualLane sC1 sC1 12)) ∗
  ptsTo (sp + 0x2d0#64) .full (leBytes128 (dualLane sC1 sC1 18)) ∗ ptsTo (sp + 0x2e0#64) .full (leBytes128 (dualLane sC1 sC1 7)) ∗
  ptsTo (sp + 0x2f0#64) .full (leBytes128 (dualLane sC1 sC1 3)) ∗ ptsTo (sp + 0x300#64) .full (leBytes128 (dualLane sA1 sB1 0)) ∗
  ptsTo (sp + 0x310#64) .full (leBytes128 (dualLane sA1 sB1 15)) ∗ ptsTo (sp + 0x320#64) .full (leBytes128 (dualLane sA1 sB1 20)) ∗
  ptsTo (sp + 0x330#64) .full (leBytes128 (dualLane sA1 sB1 10)) ∗ ptsTo (sp + 0x340#64) .full (leBytes128 (dualLane sA1 sB1 16)) ∗
  ptsTo (sp + 0x350#64) .full (leBytes128 (dualLane sA1 sB1 12)) ∗ ptsTo (sp + 0x360#64) .full (leBytes128 (dualLane sA1 sB1 1)) ∗
  ptsTo (sp + 0x370#64) .full (leBytes128 (dualLane sA1 sB1 5)) ∗ ptsTo (sp + 0x380#64) .full (leBytes128 (dualLane sA1 sB1 11)) ∗
  ptsTo (sp + 0x390#64) .full (leBytes128 (dualLane sA1 sB1 6)) ∗ ptsTo (sp + 0x3a0#64) .full (leBytes128 (dualLane sA1 sB1 2)) ∗
  ptsTo (sp + 0x3b0#64) .full (leBytes128 (dualLane sA1 sB1 18)) ∗ ptsTo (sp + 0x3c0#64) .full (leBytes128 (dualLane sA1 sB1 3)) ∗
  ptsTo (sp + 0x3d0#64) .full (leBytes128 (dualLane sA1 sB1 13)) ∗ ptsTo (sp + 0x3e0#64) .full (leBytes128 (dualLane sA1 sB1 14)) ∗
  ptsTo (sp + 0x3f0#64) .full (leBytes128 (dualLane sA3 sB3 20)) ∗ ptsTo (sp + 0x400#64) .full (leBytes128 (dualLane sA3 sB3 0)) ∗
  ptsTo (sp + 0x410#64) .full (leBytes128 (dualLane sA3 sB3 10)) ∗ ptsTo (sp + 0x420#64) .full (leBytes128 (dualLane sA3 sB3 5)) ∗
  ptsTo (sp + 0x430#64) .full (leBytes128 (dualLane sA3 sB3 16)) ∗ ptsTo (sp + 0x440#64) .full (leBytes128 (dualLane sA3 sB3 11)) ∗
  ptsTo (sp + 0x450#64) .full (leBytes128 (dualLane sA3 sB3 12)) ∗ ptsTo (sp + 0x460#64) .full (leBytes128 (dualLane sA3 sB3 17)) ∗
  ptsTo (sp + 0x470#64) .full (leBytes128 (dualLane sA3 sB3 6)) ∗ scratchSlot (sp + 0x480#64) ∗
  ptsTo (sp + 0x490#64) .full (leBytes128 (dualLane sA3 sB3 21)) ∗ scratchSlot (sp + 0x4a0#64) ∗
  ptsTo (sp + 0x4b0#64) .full (leBytes128 (dualLane sC2 sC2 13)) ∗ ptsTo (sp + 0x4c0#64) .full (leBytes128 (dualLane sC2 sC2 19)) ∗
  ptsTo (sp + 0x4d0#64) .full (leBytes128 (dualLane sC2 sC2 9)) ∗ ptsTo (sp + 0x4e0#64) .full (leBytes128 (dualLane sC2 sC2 4)) ∗
  ptsTo (sp + 0x4f0#64) .full (leBytes128 (dualLane sA2 sB2 1)) ∗ ptsTo (sp + 0x500#64) .full (leBytes128 (dualLane sA2 sB2 2)) ∗
  ptsTo (sp + 0x510#64) .full (leBytes128 (dualLane sC1 sC1 1)) ∗ ptsTo (sp + 0x520#64) .full (leBytes128 (dualLane sC1 sC1 6)) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane sC2 sC2 3)) ∗ ptsTo (sp + 0x540#64) .full (leBytes128 (dualLane sA2 sB2 17)) ∗
  ptsTo (sp + 0x550#64) .full (leBytes128 (dualLane sA2 sB2 19)) ∗ ptsTo (sp + 0x560#64) .full (leBytes128 (dualLane sA2 sB2 13)) ∗
  ptsTo (sp + 0x570#64) .full (leBytes128 (dualLane sA2 sB2 9)) ∗ ptsTo (sp + 0x580#64) .full (leBytes128 (dualLane sA2 sB2 14)) ∗
  ptsTo (sp + 0x590#64) .full (leBytes128 (dualLane sC1 sC1 19)) ∗ ptsTo (sp + 0x5a0#64) .full (leBytes128 (dualLane sC1 sC1 13)) ∗
  ptsTo (sp + 0x5b0#64) .full (leBytes128 (dualLane sC1 sC1 8)) ∗ ptsTo (sp + 0x5c0#64) .full (leBytes128 (dualLane sC1 sC1 14)) ∗
  ptsTo (sp + 0x5d0#64) .full (leBytes128 (dualLane sC1 sC1 9)) ∗ ptsTo (sp + 0x5e0#64) .full (leBytes128 (dualLane sA1 sB1 17)) ∗
  ptsTo (sp + 0x5f0#64) .full (leBytes128 (dualLane sA2 sB2 3)) ∗ ptsTo (sp + 0x600#64) .full (leBytes128 (dualLane sA1 sB1 7)) ∗
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane sA1 sB1 19)) ∗ ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane sC3 sC3 10)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane sC3 sC3 5)) ∗ ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane sC3 sC3 6)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane sC3 sC3 7)) ∗ scratchSlot (sp + 0x660#64) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane sC3 sC3 13)) ∗ ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane sC3 sC3 3)) ∗
  ptsTo (sp + 0x690#64) .full (leBytes128 (dualLane sA3 sB3 1)) ∗ ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane sA3 sB3 13)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane sC2 sC2 7)) ∗ ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane sC2 sC2 8)) ∗
  ptsTo (sp + 0x6d0#64) .full (leBytes128 (dualLane sC1 sC1 4)) ∗ scratchSlot (sp + 0x6e0#64) ∗
  ptsTo (sp + 0x6f0#64) .full (leBytes128 (dualLane sA1 sB1 8)) ∗ scratchSlot (sp + 0x700#64) ∗
  ptsTo (sp + 0x710#64) .full (leBytes128 (dualLane sA1 sB1 9)) ∗ ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane sA3 sB3 15)) ∗
  ptsTo (sp + 0x730#64) .full (leBytes128 (dualLane sA2 sB2 8)) ∗ ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane sA2 sB2 4)) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane sA1 sB1 4)) ∗ ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane sA3 sB3 7)) ∗
  ptsTo (sp + 0x770#64) .full (leBytes128 (dualLane sA3 sB3 23)) ∗ ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane sC3 sC3 8)) ∗
  ptsTo (sp + 0x790#64) .full (leBytes128 (dualLane sA3 sB3 18)) ∗ ptsTo (sp + 0x7a0#64) .full (leBytes128 (dualLane sA3 sB3 8)) ∗
  ptsTo (sp + 0x7b0#64) .full (leBytes128 (dualLane sA3 sB3 9)) ∗ scratchSlot (sp + 0x7c0#64) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane sC3 sC3 1)) ∗ ptsTo (sp + 0x7e0#64) .full (leBytes128 (dualLane sA3 sB3 2)) ∗
  scratchSlot (sp + 0x7f0#64) ∗ scratchSlot (sp + 0x800#64) ∗
  scratchSlot (sp + 0x810#64) ∗ scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x830#64) .full (leBytes128 (dualLane sA3 sB3 19)) ∗ ptsTo (sp + 0x840#64) .full (leBytes128 (dualLane sA3 sB3 22)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane sA3 sB3 3)) ∗ ptsTo (sp + 0x860#64) .full (leBytes128 (dualLane sA3 sB3 14)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane sA3 sB3 24)) ∗ ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane sC1 sC1 2)) ∗
  ptsTo (sp + 0x890#64) .full (leBytes128 (dualLane sA3 sB3 4)) ∗ ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane sC3 sC3 23))

/-! ## 2. Relocation-Free Straight-Line Sub-Atoms (`+0x0504 .. +0x18a8`) -/

private theorem parent_len_ser : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

private def sheadBytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x504 0x20
private def b0Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x528 0x8c
private def b1Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x8c8 0xac
private def b2Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0xc94 0xb8
private def b3Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x1080 0x7c
private def b4Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x1428 0xac
private def b5Bytes : List (BitVec 8) :=
  slice_atom_bytes% LibsignalBinary.Generated.Crypto.rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x180c 0x9c

set_option maxRecDepth 262144 in
private theorem cal_shead (pl : LinkPlacement) : Encaps1LoadedCtx pl ⊢
    CodeAtomLoaded (subAtom 243 sheadBytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)) :=
  (ctx_ser pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 243) (start := 0x504) (len := 0x20)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide))

set_option maxRecDepth 262144 in
private theorem cal_b0 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded (subAtom 244 b0Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 244) (start := 0x528) (len := 0x8c)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide)

set_option maxRecDepth 262144 in
private theorem cal_b1 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded (subAtom 245 b1Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 245) (start := 0x8c8) (len := 0xac)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide)

set_option maxRecDepth 262144 in
private theorem cal_b2 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded (subAtom 246 b2Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0xc94#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 246) (start := 0xc94) (len := 0xb8)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide)

set_option maxRecDepth 262144 in
private theorem cal_b3 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded (subAtom 247 b3Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1080#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 247) (start := 0x1080) (len := 0x7c)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide)

set_option maxRecDepth 262144 in
private theorem cal_b4 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded (subAtom 248 b4Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1428#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 248) (start := 0x1428) (len := 0xac)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide)

set_option maxRecDepth 262144 in
private theorem cal_b5 (pl : LinkPlacement) : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
    CodeAtomLoaded (subAtom 249 b5Bytes) (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x180c#64)) :=
  codeAtomLoaded_subslice_noRelocs (idx := 249) (start := 0x180c) (len := 0x9c)
    rfl (by decide) (by decide) (by decide) (by rw [parent_len_ser]; omega) (by decide)

/-! ## 3. Stepping `E1#0..E1#5` (`+0x0528 -> +0x1be8`) and Row Header (`+0x0504 -> +0x1be8`) -/

private theorem split_dc8 (sp : BitVec 64) :
    ptsToUninit (sp + 0xdc8#64) 0xd0 =
      (ptsToUninit (sp + 0xdc8#64) 16 ∗ ptsToUninit ((sp + 0xdc8#64) + 0x10#64) 32 ∗
       ptsToUninit ((sp + 0xdc8#64) + 0x30#64) 32 ∗ ptsToUninit ((sp + 0xdc8#64) + 0x50#64) 32 ∗
       ptsToUninit ((sp + 0xdc8#64) + 0x70#64) 32 ∗ ptsToUninit ((sp + 0xdc8#64) + 0x90#64) 32 ∗
       ptsToUninit ((sp + 0xdc8#64) + 0xb0#64) 32) := by
  let a := sp + 0xdc8#64
  have ao : ∀ (m k : Nat), (a + BitVec.ofNat 64 m) + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (m + k) := by
    intro m k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change ptsToUninit a 0xd0 = _
  rw [show (0xd0 : Nat) = 16 + 192 from rfl, ptsToUninit_add (by decide),
      show (192 : Nat) = 32 + 160 from rfl, ptsToUninit_add (by decide), ao 0x10 32,
      show (160 : Nat) = 32 + 128 from rfl, ptsToUninit_add (by decide), ao 0x30 32,
      show (128 : Nat) = 32 + 96 from rfl, ptsToUninit_add (by decide), ao 0x50 32,
      show (96 : Nat) = 32 + 64 from rfl, ptsToUninit_add (by decide), ao 0x70 32]
  conv => lhs; rhs; rhs; rhs; rhs; rhs; arg 2; rw [show (64 : Nat) = 32 + 32 from rfl]
  rw [ptsToUninit_add (by decide), ao 0x90 32]

private theorem readReg64_22 (rb : MachineRegs) :
    rb.readReg64 (Arm64.Reg.fromZRBits 22#5) = rb.x22 := rfl

private theorem pad4_eq_dualLane_01 (seed : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.simdZip1_2d
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        160963658725094870944756432904323103#128) &&& cst0Vec) ^^^
        160963658725094870944756432904323103#128)
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst10Vec) &&& cst0Vec) ^^^ cst10Vec) =
      dualLane (colState0 seed r 0) (colState0 seed r 1) 4 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst10Vec,
      shake128InitState_getD seed _ _ (by decide : 4 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

private theorem pad_b1_4 (seed : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst20Vec) &&& cst0Vec) ^^^ cst20Vec) ⟨0, by decide⟩) =
      dualLane (colState0 seed r 2) (colState0 seed r 2) 4 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst20Vec,
      shake128InitState_getD seed _ _ (by decide : 4 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

private theorem pad_b1_5 (seed : List (BitVec 8)) {r : Nat} (hr : r < 3) :
    Ntt768SimdBase.dup2x64 (HookDischarge.CryptoMlKem.Poly.Lane16.lane64
      (((Ntt768SimdBase.simdIns8 0#128 0 (BitVec.truncate 8 (BitVec.ofNat 64 r)) ^^^
        cst20Vec) &&& cst0Vec) ^^^ cst20Vec) ⟨1, by decide⟩) =
      dualLane (colState0 seed r 2) (colState0 seed r 2) 5 := by
  apply ext_lane64 <;> (
    simp [lane64_dualLane, colState0, cst0Vec, cst20Vec,
      shake128InitState_getD seed _ _ (by decide : 5 < 25)]
    rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with rfl | rfl | rfl <;> decide)

attribute [local irreducible] seedDupVec dualLane Ntt768SimdBase.simdFneg2d Ntt768SimdBase.dup2x64

private theorem step_sponge_body {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb : MachineRegs) {sp : BitVec 64} {r : Nat} {seed : List (BitVec 8)}
    (f0 f1 : Nat → BitVec 128) {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 3)
    (hrb : rb.sp = sp ∧ rb.x19 = pl.atomAddr keccakRcAtom.id ∧ rb.x20 = sp + 0x10d0#64 ∧
      rb.x21 = sp + 0x30c0#64 ∧ rb.x22 = BitVec.ofNat 64 r ∧ rb.x23 = sp + 0x9b8#64 ∧
      rb.x24 = 544#64 ∧ rb.x25 = sp + 0x37c8#64 ∧ rb.x26 = (sp + 0x36c0#64) + 11#64 ∧
      rb.x27 = 256#64 ∧ rb.x28 = sp + 0x36c0#64 ∧ rb.x29 = sp + 0x4240#64)
    (hcont : ∀ (rbEnd : MachineRegs),
      let sA1 := keccakF1600 (colState0 seed r 0)
      let sB1 := keccakF1600 (colState0 seed r 1)
      let sC1 := keccakF1600 (colState0 seed r 2)
      let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
      let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
          sampleNttConstKeep sp seed ∗ sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0xdc8#64) 0xd0 ∗ Q) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64)
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ sampleNttConstKeep sp seed ∗
        rawSlots16 sp 6 f0 15 ∗ rawSlots16 sp 26 f1 113 ∗
        ptsToUninit (sp + 0xdc8#64) 0xd0 ∗ Q) post := by
  rcases hrb with ⟨hsp_r, hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, hx29⟩
  rw [show rb = { rb with
      sp := sp, x19 := pl.atomAddr keccakRcAtom.id, x20 := sp + 0x10d0#64, x21 := sp + 0x30c0#64,
      x22 := BitVec.ofNat 64 r, x23 := sp + 0x9b8#64, x24 := 544#64, x25 := sp + 0x37c8#64,
      x26 := (sp + 0x36c0#64) + 11#64, x27 := 256#64, x28 := sp + 0x36c0#64, x29 := sp + 0x4240#64 }
    by cases rb; simp_all]
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (dup_ctx_roData (ctx_rc pl))) ?_
  rw [Carbon.sepConj_assoc]
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (dup_ctx_roData (ctx_ser pl))) ?_
  rw [Carbon.sepConj_comm (Encaps1LoadedCtx pl) (CodeAtomLoaded encapsulate1SerializedAtom pl), Carbon.sepConj_assoc]
  unfold sampleNttConstKeep seedDupSlots
  rw [show libcrux_ml_kem_cst16_off20Atom.bytes = leBytes128 cst20Vec by decide,
      show libcrux_ml_kem_cst16_off10Atom.bytes = leBytes128 cst10Vec by decide,
      show libcrux_ml_kem_cst16_off0Atom.bytes = leBytes128 cst0Vec by decide]
  dsimp only [rawSlots16, Nat.reduceMul, Nat.reduceAdd]
  simp only [Carbon.sepConj_emp]
  -- 1. B0 (`+0x0528 -> +0x05b4`) + E1#0 (`+0x05b4 -> +0x08c8`)
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (dup_ctx_roData (cal_b0 pl))) ?_
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64)).atomAddr (subAtom 244 b0Bytes).id from rfl]
  sponge_focus_offs sp [0x40, 0x150, 0x160, 0x170, 0x180, 0x190, 0x600, 0x6f0, 0x710, 0x750, 0x880]
  intro R_bg0 hR_bg0
  ntt768_chunk_steps to 0x8c
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  subst hR_bg0
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64)).atomAddr (subAtom 244 b0Bytes).id + 0x8c#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x5b4#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x528#64) + 0x8c#64 = _; rw [BitVec.add_assoc]; rfl]
  sponge_step_loop step_e10_loop e10Regs e10EntryStack pl sp (colState0 seed r 0) (colState0 seed r 1) hsp
  · intro rbS0
    generalize hsA1 : keccakF1600 (colState0 seed r 0) = sA1
    generalize hsB1 : keccakF1600 (colState0 seed r 1) = sB1
    dsimp only [e10Regs, e10ExitStack]; keccak_open_scratches
    -- 2. B1 (`+0x08c8 -> +0x0974`) + E1#1 (`+0x0974 -> +0x0c94`)
    refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (dup_ctx_roData (cal_b1 pl))) ?_
    rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64 =
      (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64)).atomAddr (subAtom 245 b1Bytes).id from rfl]
    sponge_focus_offs sp [0x30, 0x150, 0x160, 0x170, 0x180, 0x190, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x490, 0x5e0, 0x610, 0x6d0, 0x770, 0x840, 0x870, 0x880]
    intro R_bg1 hR_bg1
    ntt768_chunk_steps to 0xac
    refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
    sponge_split_stps sp
    subst hR_bg1
    rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64)).atomAddr (subAtom 245 b1Bytes).id + 0xac#64 =
      pl.atomAddr encapsulate1SerializedAtom.id + 0x974#64 by
        change (pl.atomAddr encapsulate1SerializedAtom.id + 0x8c8#64) + 0xac#64 = _; rw [BitVec.add_assoc]; rfl]
    sponge_step_loop step_e11_loop e11Regs e11EntryStack pl sp (colState0 seed r 2) (colState0 seed r 2) hsp
    · intro rbS1
      generalize hsC1 : keccakF1600 (colState0 seed r 2) = sC1
      dsimp only [e11Regs, e11ExitStack]; keccak_open_scratches
      -- 3. B2 (`+0x0c94 -> +0x0d4c`) + E1#2 (`+0x0d4c -> +0x1080`)
      rw [split_dc8 sp]
      refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (dup_ctx_roData (cal_b2 pl))) ?_
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0xc94#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0xc94#64)).atomAddr (subAtom 246 b2Bytes).id from rfl]
      sponge_focus_offs sp [0x28, 0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x480, 0x490, 0x4a0, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x5f0, 0x600, 0x610, 0x6f0, 0x710, 0x730, 0x740, 0x750, 0x770, 0x7c0, 0x840, 0x870, 0x8a0, 0xdc8]
      intro R_bg2 hR_bg2
      ntt768_chunk_steps to 0xb8
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0xc94#64)).atomAddr (subAtom 246 b2Bytes).id + 0xb8#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0xd4c#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0xc94#64) + 0xb8#64 = _; rw [BitVec.add_assoc]; rfl]
      have hz16 : (leBytes128 0#128).length = 16 := Carbon.length_leBytes128 _
      have hz32 : (leBytes128 0#128 ++ leBytes128 0#128).length = 32 := by simp
      sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := sp + 0xdc8#64) hz16)
      sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0x10#64) hz32)
      sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0x30#64) hz32)
      sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0x50#64) hz32)
      sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0x70#64) hz32)
      sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0x90#64) hz32)
      sep_apply (Carbon.stackFrame_ptsTo_to_uninit_len (addr := (sp + 0xdc8#64) + 0xb0#64) hz32)
      sep_rw [← split_dc8 sp]
      sponge_split_stps sp
      subst hR_bg2
      sponge_step_loop step_e12_loop e12Regs e12EntryStack pl sp sA1 sB1 hsp
      intro rbS2
      generalize hsA2 : keccakF1600 sA1 = sA2
      generalize hsB2 : keccakF1600 sB1 = sB2
      dsimp only [e12Regs, e12ExitStack]; keccak_open_scratches
      -- 4. B3 (`+0x1080 -> +0x10fc`) + E1#3 (`+0x10fc -> +0x1428`)
      refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (dup_ctx_roData (cal_b3 pl))) ?_
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1080#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1080#64)).atomAddr (subAtom 247 b3Bytes).id from rfl]
      sponge_focus_offs sp [0x140, 0x1a0, 0x1b0, 0x1c0, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x540, 0x550, 0x560, 0x570, 0x580, 0x5f0, 0x690, 0x720, 0x730, 0x740, 0x760, 0x860]
      intro R_bg3 hR_bg3
      ntt768_chunk_steps to 0x7c
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      sponge_split_stps sp
      subst hR_bg3
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1080#64)).atomAddr (subAtom 247 b3Bytes).id + 0x7c#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x10fc#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1080#64) + 0x7c#64 = _; rw [BitVec.add_assoc]; rfl]
      sponge_step_loop step_e13_loop e13Regs e13EntryStack pl sp sA2 sB2 hsp
      intro rbS3
      generalize hsA3 : keccakF1600 sA2 = sA3
      generalize hsB3 : keccakF1600 sB2 = sB3
      dsimp only [e13Regs, e13ExitStack]; keccak_open_scratches
      -- 5. B4 (`+0x1428 -> +0x14d4`) + E1#4 (`+0x14d4 -> +0x180c`)
      refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (dup_ctx_roData (cal_b4 pl))) ?_
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x1428#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1428#64)).atomAddr (subAtom 248 b4Bytes).id from rfl]
      sponge_focus_offs sp [0x240, 0x250, 0x260, 0x270, 0x280, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x3f0, 0x400, 0x410, 0x420, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x510, 0x520, 0x530, 0x590, 0x5a0, 0x5b0, 0x5c0, 0x5d0, 0x6a0, 0x6b0, 0x6c0, 0x6d0, 0x770, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7e0, 0x830, 0x840, 0x850, 0x870, 0x880, 0x890]
      intro R_bg4 hR_bg4
      ntt768_chunk_steps to 0xac
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      sponge_split_stps sp
      subst hR_bg4
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x1428#64)).atomAddr (subAtom 248 b4Bytes).id + 0xac#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x14d4#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x1428#64) + 0xac#64 = _; rw [BitVec.add_assoc]; rfl]
      sponge_step_loop step_e14_loop e14Regs e14EntryStack pl sp sC1 sC1 hsp
      intro rbS4
      generalize hsC2 : keccakF1600 sC1 = sC2
      dsimp only [e14Regs, e14ExitStack]; keccak_open_scratches
      -- 6. B5 (`+0x180c -> +0x18a8`) + E1#5 (`+0x18a8 -> +0x1be8`)
      refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (dup_ctx_roData (cal_b5 pl))) ?_
      rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x180c#64 =
        (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x180c#64)).atomAddr (subAtom 249 b5Bytes).id from rfl]
      sponge_focus_offs sp [0x60, 0x70, 0x80, 0x90, 0xa0, 0xb0, 0xc0, 0xd0, 0xe0, 0xf0, 0x100, 0x110, 0x120, 0x130, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x530, 0x620, 0x630, 0x640, 0x650, 0x670, 0x680, 0x6b0, 0x6c0, 0x780, 0x7d0]
      intro R_bg5 hR_bg5
      ntt768_chunk_steps to 0x9c
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      sponge_split_stps sp
      subst hR_bg5
      rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x180c#64)).atomAddr (subAtom 249 b5Bytes).id + 0x9c#64 =
        pl.atomAddr encapsulate1SerializedAtom.id + 0x18a8#64 by
          change (pl.atomAddr encapsulate1SerializedAtom.id + 0x180c#64) + 0x9c#64 = _; rw [BitVec.add_assoc]; rfl]
      sponge_step_loop step_e15_loop e15Regs e15EntryStack pl sp sC2 sC2 hsp
      intro rbS5
      generalize hsC3 : keccakF1600 sC2 = sC3
      dsimp only [e15Regs, e15ExitStack]
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
      sponge_match_exit sp sponge6ExitStack (fun rbAct =>
        Encaps1LoadedCtx pl ∗
        regsOwn (sponge6ExitRegs rbAct pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
        (ptsTo (sp + 0x28#64) .full (leBytes64 (sp + 0xdc8#64)) ∗
         ptsTo (sp + 0x30#64) .full (leBytes128 cst20Vec) ∗
         ptsTo (sp + 0x40#64) .full (leBytes128 cst10Vec) ∗
         ptsToUninit (sp + 0x50#64) 8 ∗
         ptsTo (sp + 0x58#64) .full (leBytes64 ((sp + 0x8b0#64) + 11#64)) ∗
         ptsTo (sp + 0x150#64) .full (leBytes128 cst0Vec) ∗
         (ptsTo (sp + 0x160#64) .full (leBytes128 (seedDupVec seed 3)) ∗
          ptsTo (sp + 0x170#64) .full (leBytes128 (seedDupVec seed 2)) ∗
          ptsTo (sp + 0x180#64) .full (leBytes128 (seedDupVec seed 1)) ∗
          ptsTo (sp + 0x190#64) .full (leBytes128 (seedDupVec seed 0)))) ∗
        sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
        ptsToUninit (sp + 0xdc8#64) 0xd0 ∗ Q)
      grab_regs_own rbFinal
      have hid : sponge6ExitRegs (sponge6ExitRegs rbFinal pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3)
          pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 =
          sponge6ExitRegs rbFinal pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 := rfl
      have hfin := hcont (sponge6ExitRegs rbFinal pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3)
      dsimp only at hfin
      rw [hsA1] at hfin; rw [hsB1] at hfin; rw [hsC1] at hfin
      rw [hsA2] at hfin; rw [hsB2] at hfin; rw [hsC2] at hfin
      rw [hsA3] at hfin; rw [hsB3] at hfin; rw [hsC3] at hfin
      rw [hid] at hfin
      unfold sampleNttConstKeep seedDupSlots at hfin
      rw [show libcrux_ml_kem_cst16_off20Atom.bytes = leBytes128 cst20Vec by decide,
          show libcrux_ml_kem_cst16_off10Atom.bytes = leBytes128 cst10Vec by decide,
          show libcrux_ml_kem_cst16_off0Atom.bytes = leBytes128 cst0Vec by decide] at hfin
      exact hfin
    all_goals first
      | exact seedDupVec_eq_dualLane seed r 2 2 _ (by decide)
      | exact zero_eq_dualLane_colState0 seed r 2 2 _ (by decide) (by decide) (by decide)
      | exact fneg0_eq_dualLane_colState0 seed r 2 2
      | (try dsimp +zetaDelta only []
         repeat rw [readReg64_22]
         dsimp only []
         first | exact pad_b1_4 seed hr | exact pad_b1_5 seed hr)
  all_goals first
    | exact seedDupVec_eq_dualLane seed r 0 1 _ (by decide)
    | exact zero_eq_dualLane_colState0 seed r 0 1 _ (by decide) (by decide) (by decide)
    | exact fneg0_eq_dualLane_colState0 seed r 0 1
    | (try dsimp +zetaDelta only []
       repeat rw [readReg64_22]
       dsimp only []
       exact pad4_eq_dualLane_01 seed hr)

private theorem zero1632_split (sp : BitVec 64) :
    ptsTo (sp + 0x10d0#64) .full (List.replicate 1632 ((0#64).truncate 8)) =
      (ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
       ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
       ptsTo (sp + 0x1510#64) .full (packHalfwordsLE (List.replicate 272 0#16))) := by
  have hz544 : List.replicate 544 (0#8 : BitVec 8) = packHalfwordsLE (List.replicate 272 0#16) := by decide
  change ptsTo (sp + 0x10d0#64) .full (List.replicate 1632 0#8) = _
  rw [show List.replicate 1632 0#8 =
        List.replicate 544 0#8 ++ (List.replicate 544 0#8 ++ List.replicate 544 0#8) by
        rw [List.replicate_append_replicate, List.replicate_append_replicate],
      ptsTo_append (by simp), ptsTo_append (by simp)]
  simp only [List.length_replicate]; rw [hz544]
  rw [show (sp + 0x10d0#64) + BitVec.ofNat 64 544 = sp + 0x12f0#64 by rw [BitVec.add_assoc]; rfl,
      show (sp + 0x12f0#64) + BitVec.ofNat 64 544 = sp + 0x1510#64 by rw [BitVec.add_assoc]; rfl]

/-- Full row-sponge theorem (`+0x0504 -> +0x1be8`) for row `r < 3`. -/
theorem step_sample_sponge6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rbP : MachineRegs) {sp : BitVec 64} {capSub r : Nat}
    {seed : List (BitVec 8)} {Q : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 17056 ≤ 2 ^ 64)
    (hr : r < 3) (hseed : seed.length = 32)
    (hcont : ∀ (rbEnd : MachineRegs),
      let sA1 := sAbs seed r 0; let sB1 := sAbs seed r 1; let sC1 := sAbs seed r 2
      let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
      let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x1be8#64)
        (Encaps1LoadedCtx pl ∗ regsOwn (sponge6ExitRegs rbEnd pl sp r sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3) ∗
          StackBelow sp capSub ∗ sampleNttConstKeep sp seed ∗
          sponge6ExitStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
          ptsToUninit (sp + 0x8b0#64) 0x5e8 ∗ ptsToUninit (sp + 0xe98#64) 0x238 ∗
          ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsTo (sp + 0x1510#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
          ptsToUninit (sp + 0x1730#64) 0x360 ∗
          ptsTo (sp + 0x30c0#64) .full (leBytes64 0#64) ∗
          ptsTo (sp + 0x30c8#64) .full (leBytes64 0#64) ∗
          ptsTo (sp + 0x30d0#64) .full (leBytes64 0#64) ∗ Q) post) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)
      (Encaps1LoadedCtx pl ∗ regsOwn (sampleNttOuterRegs rbP pl sp (BitVec.ofNat 64 r)) ∗
        StackBelow sp capSub ∗ sampleNttConstSlots sp seed ∗ ptsToUninit (sp + 0x1a0#64) 0x18f0 ∗
        ptsToUninit (sp + 0x30c0#64) 0x18 ∗ Q) post := by
  have hu_1a0 : ptsToUninit (sp + 0x1a0#64) 0x18f0 =
      (ptsToUninit (sp + 0x1a0#64) 0x710 ∗ ptsToUninit (sp + 0x8b0#64) 0x518 ∗
       ptsToUninit (sp + 0xdc8#64) 0xd0 ∗ ptsToUninit (sp + 0xe98#64) 0x238 ∗
       ptsToUninit (sp + 0x10d0#64) 0x660 ∗ ptsToUninit (sp + 0x1730#64) 0x360) := by
    have ao : ∀ (m k : Nat), (sp + BitVec.ofNat 64 m) + BitVec.ofNat 64 k = sp + BitVec.ofNat 64 (m + k) := by
      intro m k; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [show (0x18f0 : Nat) = 0x710 + 0x11e0 from rfl, ptsToUninit_add (by decide), ao 0x1a0 0x710,
        show (0x11e0 : Nat) = 0x518 + 0xcc8 from rfl, ptsToUninit_add (by decide), ao 0x8b0 0x518,
        show (0xcc8 : Nat) = 0xd0 + 0xbf8 from rfl, ptsToUninit_add (by decide), ao 0xdc8 0xd0,
        show (0xbf8 : Nat) = 0x238 + 0x9c0 from rfl, ptsToUninit_add (by decide), ao 0xe98 0x238,
        show (0x9c0 : Nat) = 0x660 + 0x360 from rfl, ptsToUninit_add (by decide), ao 0x10d0 0x660]
  have hu_30c0 : ptsToUninit (sp + 0x30c0#64) 0x18 =
      (ptsToUninit (sp + 0x30c0#64) 16 ∗ ptsToUninit (sp + 0x30d0#64) 8) := by
    rw [show (0x18 : Nat) = 16 + 8 from rfl, ptsToUninit_add (by decide),
        show (sp + 0x30c0#64) + BitVec.ofNat 64 16 = sp + 0x30d0#64 by rw [BitVec.add_assoc]; rfl]
  rw [hu_1a0, hu_30c0]
  dsimp only [sampleNttOuterRegs]
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (dup_ctx_roData (cal_shead pl))) ?_
  rw [show pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64 =
    (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)).atomAddr (subAtom 243 sheadBytes).id from rfl]
  ntt768_chunk_steps to 0x20
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  rw [show (shiftPl pl (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64)).atomAddr (subAtom 243 sheadBytes).id + 0x20#64 =
    pl.atomAddr encapsulate1SerializedAtom.id + 0x524#64 by
      change (pl.atomAddr encapsulate1SerializedAtom.id + 0x504#64) + 0x20#64 = _; rw [BitVec.add_assoc]; rfl]
  have hx0_10d0 : Add.add (sp + 4096#64) 208#64 = sp + 0x10d0#64 := by
    change (sp + 4096#64) + 208#64 = sp + 0x10d0#64; rw [BitVec.add_assoc]; rfl
  have hx1_z : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
       BitVec.zeroExtend 64 (BitVec.truncate 32 0#64))) = 0#64 := rfl
  have hx2_1632 : BitVec.zeroExtend 64 (BitVec.truncate 32 1632#64) = 1632#64 := rfl
  have hb_10d0 : (sp + 0x10d0#64).toNat + 1632 ≤ 2 ^ 64 := by
    rw [BitVec.toNat_add, show (0x10d0#64 : BitVec 64).toNat = 4304 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  rw [hx0_10d0, hx1_z, hx2_1632]
  have hven_0524 := hpl.ven_0524
  have hcall_ms := AbiCallOk.mono_ctx (ctx_memset pl) (memset_uninit_sym_ok (onExit := onExit) hpl.sym_memset)
  sym_call hcall_ms
  have hz30c0 : ptsTo (sp + 0x30c0#64) .full (leBytes128 0#128) =
      (ptsTo (sp + 0x30c0#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x30c8#64) .full (leBytes64 0#64)) := by
    rw [show leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 by decide,
        ptsTo_append (by simp), Carbon.Pure.leBytes64_length,
        show (sp + 0x30c0#64) + BitVec.ofNat 64 8 = sp + 0x30c8#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [zero1632_split sp, hz30c0]
  have hconst_eq : sampleNttConstSlots sp seed =
      (ptsToUninit (sp + 0x60#64) 0xf0 ∗ sampleNttConstKeep sp seed) := by
    unfold sampleNttConstSlots sampleNttConstKeep; sep_perm
  sep_rw [hconst_eq]
  grab_regs_own rbPostMs
  refine Reaches.mono_pre ((by sep_perm) : _ ⊢
    ptsToUninit (sp + BitVec.ofNat 64 (16 * 6)) (16 * 15) ∗
      (ptsToUninit (sp + BitVec.ofNat 64 (16 * 26)) (16 * 113) ∗
       (Encaps1LoadedCtx pl ∗ regsOwn rbPostMs ∗ sampleNttConstKeep sp seed ∗
        ptsToUninit (sp + 0xdc8#64) 0xd0 ∗
        (StackBelow sp capSub ∗ ptsToUninit (sp + 0x8b0#64) 0x518 ∗ ptsToUninit (sp + 0xe98#64) 0x238 ∗
         ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x1510#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsToUninit (sp + 0x1730#64) 0x360 ∗
         ptsTo (sp + 0x30c0#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x30c8#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x30d0#64) .full (leBytes64 0#64) ∗ Q)))) ?_
  refine materialize_rawSlots16 sp 6 15 (by decide) fun f0 => ?_
  rw [← Carbon.sepConj_assoc, Carbon.sepConj_comm (rawSlots16 _ _ _ _) _, Carbon.sepConj_assoc]
  refine materialize_rawSlots16 sp 26 113 (by decide) fun f1 => ?_
  refine Reaches.mono_pre (by sep_perm)
    (step_sponge_body (seed := seed)
      (Q := StackBelow sp capSub ∗ ptsToUninit (sp + 0x8b0#64) 0x518 ∗ ptsToUninit (sp + 0xe98#64) 0x238 ∗
        ptsTo (sp + 0x10d0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x12f0#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsTo (sp + 0x1510#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
        ptsToUninit (sp + 0x1730#64) 0x360 ∗
        ptsTo (sp + 0x30c0#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x30c8#64) .full (leBytes64 0#64) ∗
        ptsTo (sp + 0x30d0#64) .full (leBytes64 0#64) ∗ Q)
      rbPostMs f0 f1 hsp hr
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      fun rbEnd => ?_)
  dsimp only
  have heqA : keccakF1600 (colState0 seed r 0) = sAbs seed r 0 :=
    (keccakAbsorb_shake128_seed34 hseed (BitVec.ofNat 8 r) 0#8).symm
  have heqB : keccakF1600 (colState0 seed r 1) = sAbs seed r 1 :=
    (keccakAbsorb_shake128_seed34 hseed (BitVec.ofNat 8 r) 1#8).symm
  have heqC : keccakF1600 (colState0 seed r 2) = sAbs seed r 2 :=
    (keccakAbsorb_shake128_seed34 hseed (BitVec.ofNat 8 r) 2#8).symm
  rw [heqA, heqB, heqC]
  have hu_8b0 : (ptsToUninit (sp + 0x8b0#64) 0x518 ∗ ptsToUninit (sp + 0xdc8#64) 0xd0) =
      ptsToUninit (sp + 0x8b0#64) 0x5e8 := by
    rw [show sp + 0xdc8#64 = (sp + 0x8b0#64) + BitVec.ofNat 64 0x518 by rw [BitVec.add_assoc]; rfl]
    exact (ptsToUninit_add (m := 0x518) (n := 0xd0) (by decide)).symm
  refine Reaches.mono_pre ?_ (hcont rbEnd)
  sep_rw [hu_8b0]
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleSponge
