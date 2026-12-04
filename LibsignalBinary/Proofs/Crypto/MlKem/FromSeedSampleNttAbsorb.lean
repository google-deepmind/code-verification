/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak45 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak01
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak23
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
meta import Lean
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep
meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch
meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16

/-!
# `SampleNTT` Initial 6-Permutation `SHAKE-128` Absorb & Squeeze (`FromSeedSampleNttAbsorb`)

Proves `generateKeypairAtom` `+0x02d0 .. +0x198c` (`memset` of the three `544`-byte rejection
slots + 6 dual-lane `Keccak-f[1600]` permutations `KP#0..5` computing the initial 3 rate blocks
for rows `r = 0, 1, 2` of column `c`) for `generate_keypair_compressed`
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttAbsorb

open Arm64 (leBytes64 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (MachineRegs SepProp Reaches StackBelow regsOwn ptsTo ptsToUninit ptsTo_append)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.SimdEval (ext_lane64)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom dup2x64 simdIns8 simdIns64 simdFneg2d simdZip1_2d lane64_simdIns64
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (shake128InitState simd_ext_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedDefs (
  generateKeypairAtom FromSeedPlacement FromSeedLoadedCtx ctx_genKp ctx_keccakRc
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (
  generateKeypairAtom_len reaches_enter_named_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak01 (
  kp0Regs kp0EntryStack kp0ExitStack step_kp0_loop
  kp1Regs kp1EntryStack kp1ExitStack step_kp1_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak23 (
  kp2Regs kp2EntryStack kp2ExitStack step_kp2_loop
  kp3Regs kp3EntryStack kp3ExitStack step_kp3_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak45 (
  kp4Regs kp4EntryStack kp4ExitStack step_kp4_loop
  kp5Regs kp5EntryStack kp5ExitStack step_kp5_loop
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttBase (
  sp_off_bnd uninit_split_at ptsTo_merge_at ptsTo_uninit_len
  rhoDupVec rhoDupSlots kpConstLowSlots kpConstHighSlots kpOuterRegs
  hw_rho_dual hw_fneg_zero_dual hw_zero_dual
  hw_lane4_pair01 hw_lane4_pair22 hw_lane5_pair22
  packHalfwordsLE_zero_272 genSlots16 reaches_with_genSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttRules (csRegs step_kp_memset)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpStep (kpSubStepsTac)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKpMatch (
  kpPrepFastTac kpPullFastTac kpMemsetMatchTac kpExitSubFastTac kpPermFastTac kpFocusOffsTac
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakF1600 keccakPermuteN
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (lane64)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SampleNttLoop.PureSpec (packHalfwordsLE)

/-! ## 1. Dual-Lane Sponge State Definitions & `+0x198c` Stack Invariant -/

/-- Padded unpermuted `SHAKE-128(ρ || [c, r])` 25-lane sponge state. -/
@[expose] def kpS0 (rho : List (BitVec 8)) (c r : Nat) : KeccakState :=
  shake128InitState rho (BitVec.ofNat 8 c) (BitVec.ofNat 8 r)

/-- `(k + 1)`-th `Keccak-f[1600]` output state on `SHAKE-128(ρ || [c, r])` (`k = 0, 1, 2, ...`). -/
@[expose] def kpPerm (rho : List (BitVec 8)) (c r k : Nat) : KeccakState :=
  keccakPermuteN k (keccakF1600 (kpS0 rho c r))

/-- Dual-lane vector pairing row `0` and row `1` after `k + 1` permutations (`AB` pair). -/
@[expose] def kpAB (rho : List (BitVec 8)) (c k lane : Nat) : BitVec 128 :=
  dualLane (kpPerm rho c 0 k) (kpPerm rho c 1 k) lane

/-- Dual-lane vector pairing row `2` with itself after `k + 1` permutations (`CC` pair). -/
@[expose] def kpCC (rho : List (BitVec 8)) (c k lane : Nat) : BitVec 128 :=
  dualLane (kpPerm rho c 2 k) (kpPerm rho c 2 k) lane

/-- Preserved GPR invariant across `+0x02f4 .. +0x3068` (`x22 = c`, `x23 = 544`, `x25 = 256`). -/
@[expose] def kpMidGprRegs (rb : MachineRegs) (pl : LinkPlacement)
    (sp : BitVec 64) (c : Nat) : MachineRegs :=
  { rb with
    sp := sp
    x19 := (sp + 0x6cf0#64) + 11#64
    x20 := sp + 0x6df8#64
    x21 := sp + 0x7190#64
    x22 := BitVec.ofNat 64 c
    x23 := 544#64
    x24 := sp + 0x4410#64
    x25 := 256#64
    x26 := sp + 0x2110#64
    x27 := sp + 0x6cf0#64
    x28 := pl.atomAddr keccakRcAtom.id
    x29 := sp + 0x7550#64 }

/-- Exact 125-slot (`2000` B) sponge stack layout at `+0x198c` (`[0x0b0..0x180)` and `[0x1d0..0x8d0)`). -/
@[expose] def kpPostAbsorbStack (sp : BitVec 64)
    (sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 : KeccakState) : SepProp :=
  ptsTo (sp + 0x00b0#64) .full (leBytes128 (dualLane sC2 sC2 20)) ∗ ptsTo (sp + 0x00c0#64) .full (leBytes128 (dualLane sC2 sC2 0)) ∗
  ptsTo (sp + 0x00d0#64) .full (leBytes128 (dualLane sC2 sC2 10)) ∗ ptsTo (sp + 0x00e0#64) .full (leBytes128 (dualLane sC2 sC2 15)) ∗
  ptsTo (sp + 0x00f0#64) .full (leBytes128 (dualLane sC2 sC2 5)) ∗ ptsTo (sp + 0x0100#64) .full (leBytes128 (dualLane sC2 sC2 1)) ∗
  ptsTo (sp + 0x0110#64) .full (leBytes128 (dualLane sC2 sC2 16)) ∗ ptsTo (sp + 0x0120#64) .full (leBytes128 (dualLane sC2 sC2 6)) ∗
  ptsTo (sp + 0x0130#64) .full (leBytes128 (dualLane sC2 sC2 11)) ∗ ptsTo (sp + 0x0140#64) .full (leBytes128 (dualLane sC2 sC2 12)) ∗
  ptsTo (sp + 0x0150#64) .full (leBytes128 (dualLane sC2 sC2 18)) ∗ ptsTo (sp + 0x0160#64) .full (leBytes128 (dualLane sC2 sC2 8)) ∗
  ptsTo (sp + 0x0170#64) .full (leBytes128 (dualLane sA2 sB2 20)) ∗ ptsTo (sp + 0x01d0#64) .full (leBytes128 (dualLane sA2 sB2 0)) ∗
  ptsTo (sp + 0x01e0#64) .full (leBytes128 (dualLane sA2 sB2 10)) ∗ ptsTo (sp + 0x01f0#64) .full (leBytes128 (dualLane sA2 sB2 5)) ∗
  ptsTo (sp + 0x0200#64) .full (leBytes128 (dualLane sA2 sB2 15)) ∗ ptsTo (sp + 0x0210#64) .full (leBytes128 (dualLane sA2 sB2 6)) ∗
  ptsTo (sp + 0x0220#64) .full (leBytes128 (dualLane sA2 sB2 16)) ∗ ptsTo (sp + 0x0230#64) .full (leBytes128 (dualLane sA2 sB2 11)) ∗
  ptsTo (sp + 0x0240#64) .full (leBytes128 (dualLane sA2 sB2 17)) ∗ ptsTo (sp + 0x0250#64) .full (leBytes128 (dualLane sA2 sB2 12)) ∗
  ptsTo (sp + 0x0260#64) .full (leBytes128 (dualLane sA2 sB2 7)) ∗ ptsTo (sp + 0x0270#64) .full (leBytes128 (dualLane sA2 sB2 3)) ∗
  ptsTo (sp + 0x0280#64) .full (leBytes128 (dualLane sA2 sB2 18)) ∗ ptsTo (sp + 0x0290#64) .full (leBytes128 (dualLane sC1 sC1 0)) ∗
  ptsTo (sp + 0x02a0#64) .full (leBytes128 (dualLane sC1 sC1 20)) ∗ ptsTo (sp + 0x02b0#64) .full (leBytes128 (dualLane sC1 sC1 15)) ∗
  ptsTo (sp + 0x02c0#64) .full (leBytes128 (dualLane sC1 sC1 5)) ∗ ptsTo (sp + 0x02d0#64) .full (leBytes128 (dualLane sC1 sC1 10)) ∗
  ptsTo (sp + 0x02e0#64) .full (leBytes128 (dualLane sC1 sC1 16)) ∗ ptsTo (sp + 0x02f0#64) .full (leBytes128 (dualLane sC1 sC1 17)) ∗
  ptsTo (sp + 0x0300#64) .full (leBytes128 (dualLane sC1 sC1 11)) ∗ ptsTo (sp + 0x0310#64) .full (leBytes128 (dualLane sC1 sC1 6)) ∗
  ptsTo (sp + 0x0320#64) .full (leBytes128 (dualLane sC1 sC1 12)) ∗ ptsTo (sp + 0x0330#64) .full (leBytes128 (dualLane sC1 sC1 18)) ∗
  ptsTo (sp + 0x0340#64) .full (leBytes128 (dualLane sC1 sC1 3)) ∗ ptsTo (sp + 0x0350#64) .full (leBytes128 (dualLane sA1 sB1 0)) ∗
  ptsTo (sp + 0x0360#64) .full (leBytes128 (dualLane sA1 sB1 10)) ∗ ptsTo (sp + 0x0370#64) .full (leBytes128 (dualLane sA1 sB1 20)) ∗
  ptsTo (sp + 0x0380#64) .full (leBytes128 (dualLane sA1 sB1 15)) ∗ ptsTo (sp + 0x0390#64) .full (leBytes128 (dualLane sA1 sB1 16)) ∗
  ptsTo (sp + 0x03a0#64) .full (leBytes128 (dualLane sA1 sB1 12)) ∗ ptsTo (sp + 0x03b0#64) .full (leBytes128 (dualLane sA1 sB1 13)) ∗
  ptsTo (sp + 0x03c0#64) .full (leBytes128 (dualLane sA1 sB1 5)) ∗ ptsTo (sp + 0x03d0#64) .full (leBytes128 (dualLane sA1 sB1 6)) ∗
  ptsTo (sp + 0x03e0#64) .full (leBytes128 (dualLane sA1 sB1 11)) ∗ ptsTo (sp + 0x03f0#64) .full (leBytes128 (dualLane sA1 sB1 17)) ∗
  ptsTo (sp + 0x0400#64) .full (leBytes128 (dualLane sA1 sB1 2)) ∗ ptsTo (sp + 0x0410#64) .full (leBytes128 (dualLane sA1 sB1 7)) ∗
  ptsTo (sp + 0x0420#64) .full (leBytes128 (dualLane sA1 sB1 18)) ∗ ptsTo (sp + 0x0430#64) .full (leBytes128 (dualLane sA3 sB3 20)) ∗
  ptsTo (sp + 0x0440#64) .full (leBytes128 (dualLane sA3 sB3 0)) ∗ ptsTo (sp + 0x0450#64) .full (leBytes128 (dualLane sA3 sB3 15)) ∗
  ptsTo (sp + 0x0460#64) .full (leBytes128 (dualLane sA3 sB3 10)) ∗ ptsTo (sp + 0x0470#64) .full (leBytes128 (dualLane sA3 sB3 16)) ∗
  ptsTo (sp + 0x0480#64) .full (leBytes128 (dualLane sA3 sB3 11)) ∗ ptsTo (sp + 0x0490#64) .full (leBytes128 (dualLane sA3 sB3 12)) ∗
  ptsTo (sp + 0x04a0#64) .full (leBytes128 (dualLane sA3 sB3 13)) ∗ ptsTo (sp + 0x04b0#64) .full (leBytes128 (dualLane sA3 sB3 17)) ∗
  ptsTo (sp + 0x04c0#64) .full (leBytes128 (dualLane sA3 sB3 6)) ∗ ptsTo (sp + 0x04d0#64) .full (leBytes128 (dualLane sC1 sC1 21)) ∗
  ptsTo (sp + 0x04e0#64) .full (leBytes128 (dualLane sA3 sB3 21)) ∗ ptsTo (sp + 0x04f0#64) .full (leBytes128 (dualLane sC2 sC2 2)) ∗
  ptsTo (sp + 0x0500#64) .full (leBytes128 (dualLane sC2 sC2 17)) ∗ ptsTo (sp + 0x0510#64) .full (leBytes128 (dualLane sC2 sC2 13)) ∗
  ptsTo (sp + 0x0520#64) .full (leBytes128 (dualLane sC2 sC2 19)) ∗ ptsTo (sp + 0x0530#64) .full (leBytes128 (dualLane sC2 sC2 9)) ∗
  ptsTo (sp + 0x0540#64) .full (leBytes128 (dualLane sC2 sC2 14)) ∗ ptsTo (sp + 0x0550#64) .full (leBytes128 (dualLane sC2 sC2 4)) ∗
  ptsTo (sp + 0x0560#64) .full (leBytes128 (dualLane sA2 sB2 1)) ∗ ptsTo (sp + 0x0570#64) .full (leBytes128 (dualLane sA2 sB2 2)) ∗
  ptsTo (sp + 0x0580#64) .full (leBytes128 (dualLane sC1 sC1 1)) ∗ ptsTo (sp + 0x0590#64) .full (leBytes128 (dualLane sC1 sC1 2)) ∗
  ptsTo (sp + 0x05a0#64) .full (leBytes128 (dualLane sC2 sC2 3)) ∗ ptsTo (sp + 0x05b0#64) .full (leBytes128 (dualLane sA2 sB2 13)) ∗
  ptsTo (sp + 0x05c0#64) .full (leBytes128 (dualLane sA2 sB2 19)) ∗ ptsTo (sp + 0x05d0#64) .full (leBytes128 (dualLane sA2 sB2 9)) ∗
  ptsTo (sp + 0x05e0#64) .full (leBytes128 (dualLane sA2 sB2 14)) ∗ ptsTo (sp + 0x05f0#64) .full (leBytes128 (dualLane sC1 sC1 7)) ∗
  ptsTo (sp + 0x0600#64) .full (leBytes128 (dualLane sC1 sC1 19)) ∗ ptsTo (sp + 0x0610#64) .full (leBytes128 (dualLane sC1 sC1 13)) ∗
  ptsTo (sp + 0x0620#64) .full (leBytes128 (dualLane sC1 sC1 8)) ∗ ptsTo (sp + 0x0630#64) .full (leBytes128 (dualLane sC1 sC1 14)) ∗
  ptsTo (sp + 0x0640#64) .full (leBytes128 (dualLane sA1 sB1 1)) ∗ ptsTo (sp + 0x0650#64) .full (leBytes128 (dualLane sA1 sB1 8)) ∗
  ptsTo (sp + 0x0660#64) .full (leBytes128 (dualLane sA1 sB1 9)) ∗ ptsTo (sp + 0x0670#64) .full (leBytes128 (dualLane sA1 sB1 3)) ∗
  ptsTo (sp + 0x0680#64) .full (leBytes128 (dualLane sA1 sB1 19)) ∗ ptsTo (sp + 0x0690#64) .full (leBytes128 (dualLane sA1 sB1 14)) ∗
  ptsTo (sp + 0x06a0#64) .full (leBytes128 (dualLane sA3 sB3 5)) ∗ ptsTo (sp + 0x06b0#64) .full (leBytes128 (dualLane sC3 sC3 10)) ∗
  ptsTo (sp + 0x06c0#64) .full (leBytes128 (dualLane sC3 sC3 5)) ∗ scratchSlot (sp + 0x06d0#64) ∗
  ptsTo (sp + 0x06e0#64) .full (leBytes128 (dualLane sC3 sC3 1)) ∗ ptsTo (sp + 0x06f0#64) .full (leBytes128 (dualLane sC3 sC3 6)) ∗
  ptsTo (sp + 0x0700#64) .full (leBytes128 (dualLane sC3 sC3 2)) ∗ ptsTo (sp + 0x0710#64) .full (leBytes128 (dualLane sC3 sC3 7)) ∗
  ptsTo (sp + 0x0720#64) .full (leBytes128 (dualLane sA3 sB3 1)) ∗ scratchSlot (sp + 0x0730#64) ∗
  ptsTo (sp + 0x0740#64) .full (leBytes128 (dualLane sA2 sB2 8)) ∗ ptsTo (sp + 0x0750#64) .full (leBytes128 (dualLane sA3 sB3 22)) ∗
  ptsTo (sp + 0x0760#64) .full (leBytes128 (dualLane sA3 sB3 7)) ∗ ptsTo (sp + 0x0770#64) .full (leBytes128 (dualLane sC3 sC3 13)) ∗
  ptsTo (sp + 0x0780#64) .full (leBytes128 (dualLane sA2 sB2 4)) ∗ ptsTo (sp + 0x0790#64) .full (leBytes128 (dualLane sC1 sC1 9)) ∗
  ptsTo (sp + 0x07a0#64) .full (leBytes128 (dualLane sC2 sC2 7)) ∗ ptsTo (sp + 0x07b0#64) .full (leBytes128 (dualLane sA3 sB3 8)) ∗
  ptsTo (sp + 0x07c0#64) .full (leBytes128 (dualLane sA3 sB3 14)) ∗ ptsTo (sp + 0x07d0#64) .full (leBytes128 (dualLane sA3 sB3 9)) ∗
  scratchSlot (sp + 0x07e0#64) ∗ ptsTo (sp + 0x07f0#64) .full (leBytes128 (dualLane sA3 sB3 2)) ∗
  scratchSlot (sp + 0x0800#64) ∗ scratchSlot (sp + 0x0810#64) ∗
  ptsTo (sp + 0x0820#64) .full (leBytes128 (dualLane sA3 sB3 18)) ∗ ptsTo (sp + 0x0830#64) .full (leBytes128 (dualLane sA3 sB3 19)) ∗
  scratchSlot (sp + 0x0840#64) ∗ ptsTo (sp + 0x0850#64) .full (leBytes128 (dualLane sA3 sB3 24)) ∗
  ptsTo (sp + 0x0860#64) .full (leBytes128 (dualLane sC3 sC3 4)) ∗ scratchSlot (sp + 0x0870#64) ∗
  ptsTo (sp + 0x0880#64) .full (leBytes128 (dualLane sA3 sB3 3)) ∗ ptsTo (sp + 0x0890#64) .full (leBytes128 (dualLane sA3 sB3 23)) ∗
  ptsTo (sp + 0x08a0#64) .full (leBytes128 (dualLane sA1 sB1 4)) ∗ ptsTo (sp + 0x08b0#64) .full (leBytes128 (dualLane sC1 sC1 4)) ∗
  ptsTo (sp + 0x08c0#64) .full (leBytes128 (dualLane sA3 sB3 4))

/-! ## 2. Sub-Atoms, Evaluator Normalization, & Setup (`+0x02d0 .. +0x02f4`) -/

private def absSetupBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x02d0 0x0020
private def glue0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x02f4 0x0090
private def glue1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x0690 0x00c0
private def glue2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x0a70 0x00bc
private def glue3Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x0e58 0x0074
private def glue4Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x11f4 0x00ac
private def glue5Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x15d0 0x0094

private def absSetupSub : CodeAtom := subAtom 210 absSetupBytes
private def glue0Sub : CodeAtom := subAtom 211 glue0Bytes
private def glue1Sub : CodeAtom := subAtom 212 glue1Bytes
private def glue2Sub : CodeAtom := subAtom 213 glue2Bytes
private def glue3Sub : CodeAtom := subAtom 214 glue3Bytes
private def glue4Sub : CodeAtom := subAtom 215 glue4Bytes
private def glue5Sub : CodeAtom := subAtom 216 glue5Bytes

private theorem bsl_xor_eq_or (d n m : BitVec 128) :
    (((n ^^^ m) &&& d) ^^^ m) = ((d &&& n) ||| (~~~d &&& m)) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, hk, decide_true]
  cases d.getLsbD k <;> cases n.getLsbD k <;> cases m.getLsbD k <;> rfl

private theorem simdZip1_2d_eq_ins64 (a b : BitVec 128) :
    simdZip1_2d a b = simdIns64 a 1 (lane64 b ⟨0, by decide⟩) :=
  ext_lane64
    (by simp [simdZip1_2d, lane64_simdIns64])
    (by simp [simdZip1_2d, lane64_simdIns64])

private theorem zeros_1632_to_rej3 (sp : BitVec 64) :
    ptsTo (sp + 0x4410#64) .full (List.replicate 1632 (0#8 : BitVec 8)) =
      (ptsTo (sp + 0x4410#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
       ptsTo (sp + 0x4630#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
       ptsTo (sp + 0x4850#64) .full (packHalfwordsLE (List.replicate 272 0#16))) := by
  have hr : List.replicate 1632 (0#8 : BitVec 8) =
      List.replicate 544 0#8 ++ (List.replicate 544 0#8 ++ List.replicate 544 0#8) := by
    simp only [List.replicate_append_replicate]
  rw [hr,
      ptsTo_append (by simp only [List.length_replicate, List.length_append]; decide),
      ptsTo_append (by simp only [List.length_replicate]; decide)]
  simp only [List.length_replicate, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [packHalfwordsLE_zero_272]

attribute [local irreducible] List.replicate keccakF1600 dualLane shake128InitState rhoDupVec
  simdIns64 dup2x64 simdFneg2d simdIns8 lane64

/-- Steps `+0x02d0 .. +0x02f4`: zeroes `[0x7190..0x71a8)` and `memset(sp + 0x4410, 0, 1632)`. -/
private theorem step_kp_absorb_setup {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {sp : BitVec 64} {remCap c : Nat}
    {rbP : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hcont : ∀ rbM : MachineRegs,
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02f4#64)
        (FromSeedLoadedCtx pl ∗ regsOwn (kpMidGprRegs rbM pl sp c) ∗ StackBelow sp remCap ∗
         ptsTo (sp + 0x4410#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x4630#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x4850#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x7190#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x7198#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x71a0#64) .full (leBytes64 0#64) ∗ Rest) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
      ((FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbP pl sp (BitVec.ofNat 64 c)) ∗
        StackBelow sp remCap ∗ ptsToUninit (sp + 0x4410#64) 1632 ∗
        ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8) ∗ Rest) post := by
  simp only [Carbon.sepConj_assoc]
  kp_pull_fast (FromSeedLoadedCtx pl)
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (ctx_genKp pl)) ?_
  kp_pull_fast (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn _)
  rw [Carbon.sepConj_assoc]
  refine reaches_enter_named_subAtom (start := 0x02d0) (len := 0x0020)
    absSetupSub rfl generateKeypairAtom_len (by decide +kernel) fun pl' hlink => ?_
  rcases rbP with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only [kpOuterRegs]
  kp_sub_steps to 0x20
  kp_exit_sub_fast absSetupSub hlink 0x02f0
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  have hadd_all : ∀ a b : BitVec 64, Add.add a b = a + b := fun _ _ => rfl
  have hadd_4410 : (sp + 16384#64) + 1040#64 = sp + 0x4410#64 := by simp only [BitVec.add_assoc, BitVec.reduceAdd]
  simp only [hadd_all, hadd_4410,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 1632#64) = 1632#64 from rfl]
  kp_memset_match hpl hpl.ven_02f0 hsp16 (sp_off_bnd hsp_bnd 0x4410 1632 (by decide))
  have hs_7190 : ptsTo (sp + 0x7190#64) .full (leBytes128 0#128) =
      (ptsTo (sp + 0x7190#64) .full (leBytes64 0#64) ∗ ptsTo (sp + 0x7198#64) .full (leBytes64 0#64)) := by
    rw [show leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 by decide +kernel]
    exact (ptsTo_merge_at (base := sp) (off := 0x7190) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by simp)).symm
  sep_rw [zeros_1632_to_rej3 sp]; sep_rw [hs_7190]
  kp_pull_fast (FromSeedLoadedCtx pl ∗ regsOwn _)
  rw [Carbon.sepConj_assoc]
  refine FromSeedSubBase.bind_regs fun rbM hrbM => ?_
  have hcont' := hcont rbM
  rw [show kpMidGprRegs rbM pl sp c = rbM by rw [hrbM]; rfl] at hcont'
  refine Reaches.mono_pre ?_ hcont'
  sep_frame

/-! ## 3. Six-Permutation `SHAKE-128` Sponge Absorb & Squeeze (`+0x02f4 .. +0x198c`) -/

private theorem bupd_pair2 {P1 P2 Q1 Q2 : SepProp}
    (h1 : P1 ⊢ |==> Q1) (h2 : P2 ⊢ |==> Q2) :
    (P1 ∗ P2) ⊢ |==> (Q1 ∗ Q2) :=
  (Carbon.sepConj_mono h1 h2).trans (Carbon.bupd_sepConj Q1 Q2)

private theorem demote_2c48_bupd (sp : BitVec 64) :
    (ptsTo (sp + 0x2c48#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2c58#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2c68#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2c78#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2c88#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2c98#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2ca8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2cb8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2cc8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2cd8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2ce8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2cf8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2d08#64) .full (leBytes128 0#128)) ⊢
    |==> ptsToUninit (sp + 0x2c48#64) 0x00d0 := by
  have d0 := ptsTo_uninit_len (addr := sp + 0x2c48#64) (bs := leBytes128 0#128) (n := 16) rfl
  have d1 := ptsTo_uninit_len (addr := sp + 0x2c58#64) (bs := leBytes128 0#128) (n := 16) rfl
  have d2 := ptsTo_uninit_len (addr := sp + 0x2c68#64) (bs := leBytes128 0#128) (n := 16) rfl
  have d3 := ptsTo_uninit_len (addr := sp + 0x2c78#64) (bs := leBytes128 0#128) (n := 16) rfl
  have d4 := ptsTo_uninit_len (addr := sp + 0x2c88#64) (bs := leBytes128 0#128) (n := 16) rfl
  have d5 := ptsTo_uninit_len (addr := sp + 0x2c98#64) (bs := leBytes128 0#128) (n := 16) rfl
  have d6 := ptsTo_uninit_len (addr := sp + 0x2ca8#64) (bs := leBytes128 0#128) (n := 16) rfl
  have d7 := ptsTo_uninit_len (addr := sp + 0x2cb8#64) (bs := leBytes128 0#128) (n := 16) rfl
  have d8 := ptsTo_uninit_len (addr := sp + 0x2cc8#64) (bs := leBytes128 0#128) (n := 16) rfl
  have d9 := ptsTo_uninit_len (addr := sp + 0x2cd8#64) (bs := leBytes128 0#128) (n := 16) rfl
  have da := ptsTo_uninit_len (addr := sp + 0x2ce8#64) (bs := leBytes128 0#128) (n := 16) rfl
  have db := ptsTo_uninit_len (addr := sp + 0x2cf8#64) (bs := leBytes128 0#128) (n := 16) rfl
  have dc := ptsTo_uninit_len (addr := sp + 0x2d08#64) (bs := leBytes128 0#128) (n := 16) rfl
  have hcomb : ptsToUninit (sp + 0x2c48#64) 0x00d0 =
      (ptsToUninit (sp + 0x2c48#64) 16 ∗ ptsToUninit (sp + 0x2c58#64) 16 ∗
       ptsToUninit (sp + 0x2c68#64) 16 ∗ ptsToUninit (sp + 0x2c78#64) 16 ∗
       ptsToUninit (sp + 0x2c88#64) 16 ∗ ptsToUninit (sp + 0x2c98#64) 16 ∗
       ptsToUninit (sp + 0x2ca8#64) 16 ∗ ptsToUninit (sp + 0x2cb8#64) 16 ∗
       ptsToUninit (sp + 0x2cc8#64) 16 ∗ ptsToUninit (sp + 0x2cd8#64) 16 ∗
       ptsToUninit (sp + 0x2ce8#64) 16 ∗ ptsToUninit (sp + 0x2cf8#64) 16 ∗
       ptsToUninit (sp + 0x2d08#64) 16) := by
    rw [uninit_split_at sp 0x2c48 16 0xc0, uninit_split_at sp 0x2c58 16 0xb0,
        uninit_split_at sp 0x2c68 16 0xa0, uninit_split_at sp 0x2c78 16 0x90,
        uninit_split_at sp 0x2c88 16 0x80, uninit_split_at sp 0x2c98 16 0x70,
        uninit_split_at sp 0x2ca8 16 0x60, uninit_split_at sp 0x2cb8 16 0x50,
        uninit_split_at sp 0x2cc8 16 0x40, uninit_split_at sp 0x2cd8 16 0x30,
        uninit_split_at sp 0x2ce8 16 0x20, uninit_split_at sp 0x2cf8 16 16]
  rw [hcomb]
  exact bupd_pair2 d0 (bupd_pair2 d1 (bupd_pair2 d2 (bupd_pair2 d3 (bupd_pair2 d4
    (bupd_pair2 d5 (bupd_pair2 d6 (bupd_pair2 d7 (bupd_pair2 d8 (bupd_pair2 d9
      (bupd_pair2 da (bupd_pair2 db dc)))))))))))

private theorem reaches_demote_2c48 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    (sp : BitVec 64) {R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : Reaches onExit pc (ptsToUninit (sp + 0x2c48#64) 0x00d0 ∗ R) post) :
    Reaches onExit pc
      ((ptsTo (sp + 0x2c48#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2c58#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2c68#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2c78#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2c88#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2c98#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2ca8#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2cb8#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2cc8#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2cd8#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2ce8#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2cf8#64) .full (leBytes128 0#128) ∗
        ptsTo (sp + 0x2d08#64) .full (leBytes128 0#128)) ∗ R) post :=
  Reaches.bupd_left
    ((Carbon.sepConj_mono (demote_2c48_bupd sp) (Carbon.Entails.refl R)).trans
      (Carbon.bupd_frame_r _ R))
    hcont

local macro "close_init_lane" rho:term:max hc:term:max : tactic => `(tactic|
  first
  | with_reducible rfl
  | exact hw_rho_dual $rho _ _ _ _ (by decide)
  | exact hw_fneg_zero_dual $rho _ _ _ _
  | exact hw_lane4_pair01 $rho $hc
  | exact hw_lane4_pair22 $rho $hc
  | exact hw_lane5_pair22 $rho $hc
  | exact hw_zero_dual $rho _ _ _ _ (by decide) (by decide) (by decide) (by decide)
  | rfl)

set_option maxHeartbeats 800000 in
/-- Full `+0x02d0 .. +0x198c` column-`c` `SampleNTT` initialization and 6-permutation absorb/squeeze. -/
theorem step_kp_absorb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : FromSeedPlacement pl) {sp : BitVec 64} {remCap c : Nat}
    {rho : List (BitVec 8)} {rbP : MachineRegs} {Rest : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp16 : sp.toNat % 16 = 0) (hsp_bnd : sp.toNat + 0x75b0 ≤ 2 ^ 64)
    (hc : c < 3)
    (hcont : ∀ rb5 rbS5 : MachineRegs,
      let sA1 := keccakF1600 (kpS0 rho c 0)
      let sB1 := keccakF1600 (kpS0 rho c 1)
      let sC1 := keccakF1600 (kpS0 rho c 2)
      let sA2 := keccakF1600 sA1; let sB2 := keccakF1600 sB1; let sC2 := keccakF1600 sC1
      let sA3 := keccakF1600 sA2; let sB3 := keccakF1600 sB2; let sC3 := keccakF1600 sC2
      rb5 = kpMidGprRegs rb5 pl sp c →
      Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x198c#64)
        (FromSeedLoadedCtx pl ∗
         regsOwn (kp5Regs rb5 rbS5 sp (pl.atomAddr keccakRcAtom.id) 0xc0#64 sC3 sC3) ∗
         StackBelow sp remCap ∗
         kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
         kpPostAbsorbStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3 ∗
         ptsToUninit (sp + 0x2c48#64) 0x00d0 ∗
         ptsTo (sp + 0x4410#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x4630#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x4850#64) .full (packHalfwordsLE (List.replicate 272 0#16)) ∗
         ptsTo (sp + 0x7190#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x7198#64) .full (leBytes64 0#64) ∗
         ptsTo (sp + 0x71a0#64) .full (leBytes64 0#64) ∗ Rest) post) :
    Reaches onExit (pl.atomAddr generateKeypairAtom.id + 0x02d0#64)
      ((FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbP pl sp (BitVec.ofNat 64 c)) ∗
        StackBelow sp remCap ∗ kpConstLowSlots sp ∗ kpConstHighSlots sp rho ∗
        ptsToUninit (sp + 0x00b0#64) 0x00d0 ∗ ptsToUninit (sp + 0x01d0#64) 0x0700 ∗
        ptsToUninit (sp + 0x2c48#64) 0x00d0 ∗ ptsToUninit (sp + 0x4410#64) 1632 ∗
        ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8) ∗ Rest) post := by
  simp only [Carbon.sepConj_assoc]
  kp_pull_fast (FromSeedLoadedCtx pl ∗ regsOwn (kpOuterRegs rbP pl sp (BitVec.ofNat 64 c)) ∗
    StackBelow sp remCap ∗ ptsToUninit (sp + 0x4410#64) 1632 ∗
    ptsToUninit (sp + 0x7190#64) 16 ∗ ptsToUninit (sp + 0x71a0#64) 8)
  refine step_kp_absorb_setup hpl hsp16 hsp_bnd fun rbM => ?_
  have hc256 : c < 256 := by omega
  kp_pull_fast (ptsToUninit (sp + 0x00b0#64) 0x00d0)
  refine reaches_with_genSlots16 (base := sp) 0x00b0 13 (by decide) fun _ => ?_
  kp_pull_fast (ptsToUninit (sp + 0x01d0#64) 0x0700)
  refine reaches_with_genSlots16 (base := sp) 0x01d0 112 (by decide) fun _ => ?_
  have hu_2c48 : ptsToUninit (sp + 0x2c48#64) 0x00d0 =
      (ptsToUninit (sp + 0x2c48#64) 16 ∗ ptsToUninit (sp + 0x2c58#64) 16 ∗ ptsToUninit (sp + 0x2c68#64) 16 ∗
       ptsToUninit (sp + 0x2c78#64) 16 ∗ ptsToUninit (sp + 0x2c88#64) 16 ∗ ptsToUninit (sp + 0x2c98#64) 16 ∗
       ptsToUninit (sp + 0x2ca8#64) 16 ∗ ptsToUninit (sp + 0x2cb8#64) 16 ∗ ptsToUninit (sp + 0x2cc8#64) 16 ∗
       ptsToUninit (sp + 0x2cd8#64) 16 ∗ ptsToUninit (sp + 0x2ce8#64) 16 ∗ ptsToUninit (sp + 0x2cf8#64) 16 ∗
       ptsToUninit (sp + 0x2d08#64) 16) := by
    rw [uninit_split_at sp 0x2c48 16 0xc0, uninit_split_at sp 0x2c58 16 0xb0,
        uninit_split_at sp 0x2c68 16 0xa0, uninit_split_at sp 0x2c78 16 0x90,
        uninit_split_at sp 0x2c88 16 0x80, uninit_split_at sp 0x2c98 16 0x70,
        uninit_split_at sp 0x2ca8 16 0x60, uninit_split_at sp 0x2cb8 16 0x50,
        uninit_split_at sp 0x2cc8 16 0x40, uninit_split_at sp 0x2cd8 16 0x30,
        uninit_split_at sp 0x2ce8 16 0x20, uninit_split_at sp 0x2cf8 16 16]
  sep_rw [hu_2c48]
  unfold kpConstLowSlots kpConstHighSlots rhoDupSlots
  simp only [genSlots16, Nat.reduceAdd, Carbon.sepConj_emp, Carbon.sepConj_assoc]
  kp_pull_fast (FromSeedLoadedCtx pl)
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (ctx_keccakRc pl)) ?_
  kp_pull_fast (FromSeedLoadedCtx pl)
  refine Reaches.mono_pre (Carbon.sepConj_mono_left _ (ctx_genKp pl)) ?_
  rcases rbM with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only [kpMidGprRegs]
  -- 1. Glue 0 (`+0x02f4 .. +0x0384`) + `KP#0` (`+0x0384 .. +0x0690`)
  kp_pull_fast (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn _)
  rw [Carbon.sepConj_assoc]
  refine reaches_enter_named_subAtom (start := 0x02f4) (len := 0x0090)
    glue0Sub rfl generateKeypairAtom_len (by decide +kernel) fun pl0 hlink0 => ?_
  kp_focus_offs sp [0x70, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x670, 0x8a0, 0x8b0]
  intro R_bg0 hR_bg0
  kp_sub_steps to 0x090
  kp_exit_sub_fast glue0Sub hlink0 0x0384
  subst hR_bg0
  simp +zetaDelta only [show ∀ a b : BitVec 128, XorOp.xor a b = a ^^^ b from fun _ _ => rfl,
    show ∀ a b : BitVec 128, AndOp.and a b = a &&& b from fun _ _ => rfl,
    bsl_xor_eq_or, simdZip1_2d_eq_ins64]
  kp_prep_fast kp0EntryStack (fun rbS =>
    CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
    regsOwn (kp0Regs rbS rbS sp (pl.atomAddr keccakRcAtom.id) 0#64 (kpS0 rho c 0) (kpS0 rho c 1)) ∗
    kp0EntryStack sp (kpS0 rho c 0) (kpS0 rho c 1))
  · dsimp only [kp0Regs]; congr 1
    refine simd_ext_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals close_init_lane rho hc256
  · close_init_lane rho hc256
  · close_init_lane rho hc256
  refine step_kp0_loop _ _ (kpS0 rho c 0) (kpS0 rho c 1) hsp16 fun rbS0 => ?_
  generalize hsA1 : keccakF1600 (kpS0 rho c 0) = sA1
  generalize hsB1 : keccakF1600 (kpS0 rho c 1) = sB1
  rcases rbS0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only [kp0Regs, kp0ExitStack]; keccak_open_scratches
  -- 2. Glue 1 (`+0x0690 .. +0x0750`) + `KP#1` (`+0x0750 .. +0x0a70`)
  kp_pull_fast (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn _)
  rw [Carbon.sepConj_assoc]
  refine reaches_enter_named_subAtom (start := 0x0690) (len := 0x00c0)
    glue1Sub rfl generateKeypairAtom_len (by decide +kernel) fun pl1 hlink1 => ?_
  kp_focus_offs sp [0x60, 0x180, 0x190, 0x1a0, 0x1b0, 0x1c0, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x4e0, 0x5f0, 0x650, 0x660, 0x680, 0x690, 0x750, 0x850, 0x890, 0x8b0]
  intro R_bg1 hR_bg1
  kp_sub_steps to 0x0c0
  kp_exit_sub_fast glue1Sub hlink1 0x0750
  subst hR_bg1
  simp +zetaDelta only [show ∀ a b : BitVec 128, XorOp.xor a b = a ^^^ b from fun _ _ => rfl,
    show ∀ a b : BitVec 128, AndOp.and a b = a &&& b from fun _ _ => rfl,
    bsl_xor_eq_or]
  kp_prep_fast kp1EntryStack (fun rbS =>
    CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
    regsOwn (kp1Regs rbS rbS sp (pl.atomAddr keccakRcAtom.id) 0#64 (kpS0 rho c 2) (kpS0 rho c 2)) ∗
    kp1EntryStack sp (kpS0 rho c 2) (kpS0 rho c 2))
  · dsimp only [kp1Regs]; congr 1
    refine simd_ext_eq ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals close_init_lane rho hc256
  · close_init_lane rho hc256
  · close_init_lane rho hc256
  refine step_kp1_loop _ _ (kpS0 rho c 2) (kpS0 rho c 2) hsp16 fun rbS1 => ?_
  generalize hsC1 : keccakF1600 (kpS0 rho c 2) = sC1
  rcases rbS1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only [kp1Regs, kp1ExitStack]; keccak_open_scratches
  -- 3. Glue 2 (`+0x0a70 .. +0x0b2c`) + `KP#2` (`+0x0b2c .. +0x0e58`)
  kp_pull_fast (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn _)
  rw [Carbon.sepConj_assoc]
  refine reaches_enter_named_subAtom (start := 0x0a70) (len := 0x00bc)
    glue2Sub rfl generateKeypairAtom_len (by decide +kernel) fun pl2 hlink2 => ?_
  kp_focus_offs sp [0x98, 0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x350, 0x360, 0x370, 0x380, 0x390, 0x3a0, 0x3b0, 0x3c0, 0x3d0, 0x3e0, 0x3f0, 0x400, 0x410, 0x420, 0x4d0, 0x4e0, 0x600, 0x610, 0x620, 0x630, 0x640, 0x650, 0x660, 0x670, 0x680, 0x690, 0x740, 0x750, 0x780, 0x790, 0x7e0, 0x840, 0x850, 0x870, 0x890, 0x8a0, 0x2c48, 0x2c58, 0x2c68, 0x2c78, 0x2c88, 0x2c98, 0x2ca8, 0x2cb8, 0x2cc8, 0x2cd8, 0x2ce8, 0x2cf8, 0x2d08]
  intro R_bg2 hR_bg2
  kp_sub_steps to 0x0bc
  kp_exit_sub_fast glue2Sub hlink2 0x0b2c
  subst hR_bg2
  kp_prep_fast kp2EntryStack (fun rbS =>
    CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
    regsOwn (kp2Regs rbS rbS sp (pl.atomAddr keccakRcAtom.id) 0#64 sA1 sB1) ∗
    kp2EntryStack sp sA1 sB1)
  · rfl
  · rfl
  · rfl
  refine step_kp2_loop _ _ sA1 sB1 hsp16 fun rbS2 => ?_
  generalize hsA2 : keccakF1600 sA1 = sA2
  generalize hsB2 : keccakF1600 sB1 = sB2
  rcases rbS2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only [kp2Regs, kp2ExitStack]; keccak_open_scratches
  -- 4. Glue 3 (`+0x0e58 .. +0x0ecc`) + `KP#3` (`+0x0ecc .. +0x11f4`)
  kp_pull_fast (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn _)
  rw [Carbon.sepConj_assoc]
  refine reaches_enter_named_subAtom (start := 0x0e58) (len := 0x0074)
    glue3Sub rfl generateKeypairAtom_len (by decide +kernel) fun pl3 hlink3 => ?_
  kp_focus_offs sp [0x170, 0x1d0, 0x1e0, 0x1f0, 0x200, 0x210, 0x220, 0x230, 0x240, 0x250, 0x260, 0x270, 0x280, 0x5b0, 0x5c0, 0x5d0, 0x5e0, 0x720, 0x740, 0x760, 0x780, 0x7f0]
  intro R_bg3 hR_bg3
  kp_sub_steps to 0x074
  kp_exit_sub_fast glue3Sub hlink3 0x0ecc
  subst hR_bg3
  kp_prep_fast kp3EntryStack (fun rbS =>
    CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
    regsOwn (kp3Regs rbS rbS sp (pl.atomAddr keccakRcAtom.id) 0#64 sA2 sB2) ∗
    kp3EntryStack sp sA2 sB2)
  · rfl
  · rfl
  · rfl
  · rfl
  refine step_kp3_loop _ _ sA2 sB2 hsp16 fun rbS3 => ?_
  generalize hsA3 : keccakF1600 sA2 = sA3
  generalize hsB3 : keccakF1600 sB2 = sB3
  rcases rbS3 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only [kp3Regs, kp3ExitStack]; keccak_open_scratches
  -- 5. Glue 4 (`+0x11f4 .. +0x12a0`) + `KP#4` (`+0x12a0 .. +0x15d0`)
  kp_pull_fast (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn _)
  rw [Carbon.sepConj_assoc]
  refine reaches_enter_named_subAtom (start := 0x11f4) (len := 0x00ac)
    glue4Sub rfl generateKeypairAtom_len (by decide +kernel) fun pl4 hlink4 => ?_
  kp_focus_offs sp [0x290, 0x2a0, 0x2b0, 0x2c0, 0x2d0, 0x2e0, 0x2f0, 0x300, 0x310, 0x320, 0x330, 0x340, 0x430, 0x440, 0x450, 0x460, 0x470, 0x480, 0x490, 0x4a0, 0x4b0, 0x4c0, 0x4d0, 0x4e0, 0x580, 0x590, 0x5a0, 0x5f0, 0x600, 0x610, 0x620, 0x630, 0x750, 0x790, 0x7a0, 0x7b0, 0x7c0, 0x7d0, 0x7e0, 0x820, 0x830, 0x840, 0x850, 0x870, 0x890, 0x8b0, 0x8c0]
  intro R_bg4 hR_bg4
  kp_sub_steps to 0x0ac
  kp_exit_sub_fast glue4Sub hlink4 0x12a0
  subst hR_bg4
  kp_prep_fast kp4EntryStack (fun rbS =>
    CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
    regsOwn (kp4Regs rbS rbS sp (pl.atomAddr keccakRcAtom.id) 0#64 sC1 sC1) ∗
    kp4EntryStack sp sC1 sC1)
  · rfl
  · rfl
  · rfl
  refine step_kp4_loop _ _ sC1 sC1 hsp16 fun rbS4 => ?_
  generalize hsC2 : keccakF1600 sC1 = sC2
  rcases rbS4 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only [kp4Regs, kp4ExitStack]; keccak_open_scratches
  -- 6. Glue 5 (`+0x15d0 .. +0x1664`) + `KP#5` (`+0x1664 .. +0x198c`)
  kp_pull_fast (CodeAtomLoaded generateKeypairAtom pl ∗ regsOwn _)
  rw [Carbon.sepConj_assoc]
  refine reaches_enter_named_subAtom (start := 0x15d0) (len := 0x0094)
    glue5Sub rfl generateKeypairAtom_len (by decide +kernel) fun pl5 hlink5 => ?_
  kp_focus_offs sp [0xb0, 0xc0, 0xd0, 0xe0, 0xf0, 0x100, 0x110, 0x120, 0x130, 0x140, 0x150, 0x160, 0x500, 0x510, 0x520, 0x530, 0x540, 0x550, 0x5a0, 0x6b0, 0x6c0, 0x6e0, 0x6f0, 0x700, 0x710, 0x770, 0x7a0, 0x860]
  intro R_bg5 hR_bg5
  kp_sub_steps to 0x094
  kp_exit_sub_fast glue5Sub hlink5 0x1664
  subst hR_bg5
  kp_pull_fast (FromSeedLoadedCtx pl ∗ regsOwn _)
  rw [Carbon.sepConj_assoc]
  refine FromSeedSubBase.bind_regs fun rb5 hrb5 => ?_
  have hrb5_mid : rb5 = kpMidGprRegs rb5 pl sp c := by rw [hrb5]; rfl
  subst hrb5
  kp_prep_fast kp5EntryStack (fun rbS =>
    CodeAtomLoaded generateKeypairAtom pl ∗ RODataAtomLoaded keccakRcAtom pl ∗
    regsOwn (kp5Regs rbS rbS sp (pl.atomAddr keccakRcAtom.id) 0#64 sC2 sC2) ∗
    kp5EntryStack sp sC2 sC2)
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  refine step_kp5_loop _ _ sC2 sC2 hsp16 fun rbS5 => ?_
  generalize hsC3 : keccakF1600 sC2 = sC3
  dsimp only [kp5ExitStack]
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  refine Reaches.mono_pre (Carbon.sepConj_elim_right _ _) ?_
  kp_pull_fast
    (ptsTo (sp + 0x2c48#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2c58#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2c68#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2c78#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2c88#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2c98#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2ca8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2cb8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2cc8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2cd8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2ce8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2cf8#64) .full (leBytes128 0#128) ∗
     ptsTo (sp + 0x2d08#64) .full (leBytes128 0#128))
  refine reaches_demote_2c48 sp ?_
  kp_prep_fast kpPostAbsorbStack (fun rbCur =>
    regsOwn rbCur ∗ kpPostAbsorbStack sp sA1 sB1 sC1 sA2 sB2 sC2 sA3 sB3 sC3)
  rotate_right 1
  · have hcont' := hcont _ rbS5 hrb5_mid
    rw [hsA1] at hcont'; rw [hsB1] at hcont'; rw [hsC1] at hcont'
    rw [hsA2] at hcont'; rw [hsB2] at hcont'; rw [hsC2] at hcont'
    rw [hsA3] at hcont'; rw [hsB3] at hcont'; rw [hsC3] at hcont'
    unfold kpConstLowSlots kpConstHighSlots rhoDupSlots at hcont'
    refine Reaches.mono_pre ?_ hcont'
    kp_perm_fast
  all_goals rfl

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSampleNttAbsorb
