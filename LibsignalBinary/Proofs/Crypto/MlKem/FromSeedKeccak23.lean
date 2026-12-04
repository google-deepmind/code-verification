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
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# 24-Round Dual-Lane `Keccak-f[1600]` Loops `KP#2..3` (`FromSeedKeccak23`)

Proves 24-round `SHAKE-128` permutation loops `KP#2..3` for Incremental
ML-KEM-768 (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak23

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Entails MachineRegs Reaches SimdRegs subPState regsOwn ptsTo)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (
  keccakRcAtom dualLane
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopDefs (
  bv64_eight_mul_succ bne_0xc0_true_of_lt
  simd_ext_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (
  scratchSlot ptsTo_to_scratchSlot keccak_branch_back keccak_branch_exit
  step_with_keccakRc step_keccak24_rounds step_keccak_parent_lift4
)

abbrev generateKeypairAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom

private theorem parent_len : generateKeypairAtom.bytes.length = 30864 := rfl

/-! ### Loop `KP#2` (`0x0b2c .. 0x0e54`, exit `0x0e58`) -/

@[expose] def kp2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0xb2c 0x32c

@[expose] def kp2SubAtom : CodeAtom := subAtom 202 kp2Bytes

@[expose] def kp2Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp
    x28 := rcBase
    x8 := off
    x9 := rbS.x9
    pstate := rbS.pstate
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
  scratchSlot (sp + 0x560#64) ∗
  scratchSlot (sp + 0x570#64) ∗
  scratchSlot (sp + 0x5b0#64) ∗
  scratchSlot (sp + 0x5c0#64) ∗
  scratchSlot (sp + 0x5d0#64) ∗
  scratchSlot (sp + 0x5e0#64) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8c0#64)

@[expose] def kp2ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x560#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x570#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  scratchSlot (sp + 0x5b0#64) ∗
  scratchSlot (sp + 0x5c0#64) ∗
  scratchSlot (sp + 0x5d0#64) ∗
  scratchSlot (sp + 0x5e0#64) ∗
  ptsTo (sp + 0x740#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8c0#64)

private theorem kp2_exit_to_entry (sp : BitVec 64) (s0 s1 : KeccakState) :
    kp2ExitStack sp s0 s1 ⊢ kp2EntryStack sp s0 s1 :=
  (Carbon.sepConj_mono (ptsTo_to_scratchSlot (sp + 0x560#64) (dualLane s0 s1 1)) (Carbon.sepConj_mono (ptsTo_to_scratchSlot (sp + 0x570#64) (dualLane s0 s1 2)) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Entails.refl _))))))))))

private theorem step_kp2_body {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} {r : Nat} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 24)
    (hcont : ∀ rbS' : MachineRegs,
      let rc := keccakRoundConstants.getD r 0#64
      Reaches onExit (plSub.atomAddr kp2SubAtom.id + 0x328#64)
        (CodeAtomLoaded kp2SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn ({ kp2Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * r) + 8#64)
            (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
          kp2ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kp2SubAtom.id)
      (CodeAtomLoaded kp2SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp2Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) s0 s1) ∗
        kp2EntryStack sp s0 s1 ∗ R) post := by
  refine step_with_keccakRc hr ?_
  unfold kp2EntryStack
  keccak_open_scratches
  unfold kp2Regs
  generalize hrc : keccakRoundConstants.getD r 0#64 = rc
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x328
  keccak_match_state kp2ExitStack (fun rbS' =>
    CodeAtomLoaded kp2SubAtom plSub ∗
      RODataAtomLoaded keccakRcAtom pl0 ∗
      regsOwn ({ kp2Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
        (BitVec.ofNat 64 (8 * r) + 8#64)
        (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
      kp2ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R)
  · dsimp only [kp2Regs]
    refine congrArg
      (fun sr => { rb0 with
        sp := sp
        x28 := pl0.atomAddr keccakRcAtom.id
        x8 := BitVec.ofNat 64 (8 * r) + 8#64
        x9 := pl0.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
        simd := sr })
      (simd_ext_eq rfl ?_ ?_ rfl ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ rfl ?_ ?_ rfl rfl rfl ?_ ?_)
    all_goals close_keccak_lane_z
  rotate_right 1
  · subst hrc; exact hcont _
  all_goals close_keccak_lane_z

private theorem step_kp2_sub_loop {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr kp2SubAtom.id + 0x32c#64)
        (CodeAtomLoaded kp2SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp2Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp2ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kp2SubAtom.id)
      (CodeAtomLoaded kp2SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp2Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp2EntryStack sp s0 s1 ∗ R) post := by
  refine step_keccak24_rounds
    (fun r rbI a0 a1 =>
      CodeAtomLoaded kp2SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp2Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) a0 a1) ∗
        kp2EntryStack sp a0 a1 ∗ R)
    (fun rbI a0 a1 =>
      CodeAtomLoaded kp2SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp2Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64 a0 a1) ∗
        kp2ExitStack sp a0 a1 ∗ R)
    (fun r hr rbI a0 a1 hRec => ?_)
    (fun rbI a0 a1 hDone => ?_)
    rbS s0 s1 hNext
  · refine step_kp2_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold kp2Regs
    sym_branch hbr
    · have hpc : plSub.atomAddr kp2SubAtom.id + 0#64 = plSub.atomAddr kp2SubAtom.id :=
        BitVec.add_zero _
      rw [hpc]
      have hoff : BitVec.ofNat 64 (8 * r) + 8#64 = BitVec.ofNat 64 (8 * (r + 1)) :=
        bv64_eight_mul_succ r
      refine Reaches.mono_pre ?_
        (hRec { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 })
      have hrg :
          { rb0 with
            sp := sp
            x28 := pl0.atomAddr keccakRcAtom.id
            x8 := BitVec.ofNat 64 (8 * r) + 8#64
            x9 := rbS'.x9
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
            simd := (kp2Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
              (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
              (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64))).simd } =
          kp2Regs rb0
            { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }
            sp (pl0.atomAddr keccakRcAtom.id) (BitVec.ofNat 64 (8 * (r + 1)))
            (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64)) := by
        dsimp only [kp2Regs]; rw [hoff]
      exact keccak_branch_back hrg (kp2_exit_to_entry sp _ _)
    · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
  · refine step_kp2_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold kp2Regs
    sym_branch hbr
    have hoff : BitVec.ofNat 64 (8 * 23) + 8#64 = 0xc0#64 := by decide
    refine Reaches.mono_pre ?_
      (hDone { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 })
    have hrg :
        { rb0 with
          sp := sp
          x28 := pl0.atomAddr keccakRcAtom.id
          x8 := BitVec.ofNat 64 (8 * 23) + 8#64
          x9 := rbS'.x9
          pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64
          simd := (kp2Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * 23) + 8#64)
            (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64))).simd } =
        kp2Regs rb0
          { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 }
          sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64
          (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
          (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64)) := by
      dsimp only [kp2Regs]; rw [hoff]
    exact keccak_branch_exit hrg

/-- Full 24-round `Keccak-f[1600]` dual-lane loop `KP#2` on `generateKeypairAtom`
    (`+0xb2c` -> `+0xe58`). -/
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
        kp2EntryStack sp s0 s1 ∗ R) post :=
  step_keccak_parent_lift4
    (codeAtomLoaded_subslice_noRelocs (len := 0x32c) rfl (by decide) (by decide) (by decide)
      (by rw [parent_len]; omega) (by decide))
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_kp2_sub_loop (pl0 := pl0) (R := R') rb0 rbS s0 s1 hsp hDone)
    hNext

/-! ### Loop `KP#3` (`0x0ecc .. 0x11f0`, exit `0x11f4`) -/

@[expose] def kp3Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0xecc 0x328

@[expose] def kp3SubAtom : CodeAtom := subAtom 203 kp3Bytes

@[expose] def kp3Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp
    x28 := rcBase
    x8 := off
    x9 := rbS.x9
    pstate := rbS.pstate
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
  scratchSlot (sp + 0x6a0#64) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  scratchSlot (sp + 0x750#64) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x830#64) ∗
  scratchSlot (sp + 0x850#64) ∗
  scratchSlot (sp + 0x880#64) ∗
  scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8c0#64)

@[expose] def kp3ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x6a0#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  scratchSlot (sp + 0x750#64) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x7f0#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  scratchSlot (sp + 0x820#64) ∗
  scratchSlot (sp + 0x830#64) ∗
  scratchSlot (sp + 0x850#64) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8c0#64)

private theorem kp3_exit_to_entry (sp : BitVec 64) (s0 s1 : KeccakState) :
    kp3ExitStack sp s0 s1 ⊢ kp3EntryStack sp s0 s1 :=
  (Carbon.sepConj_mono (ptsTo_to_scratchSlot (sp + 0x6a0#64) (dualLane s0 s1 5)) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (ptsTo_to_scratchSlot (sp + 0x880#64) (dualLane s0 s1 3)) (Carbon.sepConj_mono (Entails.refl _) (Entails.refl _)))))))))))

private theorem step_kp3_body {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} {r : Nat} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 24)
    (hcont : ∀ rbS' : MachineRegs,
      let rc := keccakRoundConstants.getD r 0#64
      Reaches onExit (plSub.atomAddr kp3SubAtom.id + 0x324#64)
        (CodeAtomLoaded kp3SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn ({ kp3Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * r) + 8#64)
            (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
          kp3ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kp3SubAtom.id)
      (CodeAtomLoaded kp3SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp3Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) s0 s1) ∗
        kp3EntryStack sp s0 s1 ∗ R) post := by
  refine step_with_keccakRc hr ?_
  unfold kp3EntryStack
  keccak_open_scratches
  unfold kp3Regs
  generalize hrc : keccakRoundConstants.getD r 0#64 = rc
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x324
  keccak_match_state kp3ExitStack (fun rbS' =>
    CodeAtomLoaded kp3SubAtom plSub ∗
      RODataAtomLoaded keccakRcAtom pl0 ∗
      regsOwn ({ kp3Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
        (BitVec.ofNat 64 (8 * r) + 8#64)
        (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
      kp3ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R)
  · dsimp only [kp3Regs]
    refine congrArg
      (fun sr => { rb0 with
        sp := sp
        x28 := pl0.atomAddr keccakRcAtom.id
        x8 := BitVec.ofNat 64 (8 * r) + 8#64
        x9 := pl0.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
        simd := sr })
      (simd_ext_eq rfl rfl rfl rfl ?_ rfl ?_ rfl ?_ rfl ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ rfl ?_ ?_ ?_)
    all_goals close_keccak_lane_z
  rotate_right 1
  · subst hrc; exact hcont _
  all_goals close_keccak_lane_z

private theorem step_kp3_sub_loop {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr kp3SubAtom.id + 0x328#64)
        (CodeAtomLoaded kp3SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (kp3Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          kp3ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (plSub.atomAddr kp3SubAtom.id)
      (CodeAtomLoaded kp3SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp3Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        kp3EntryStack sp s0 s1 ∗ R) post := by
  refine step_keccak24_rounds
    (fun r rbI a0 a1 =>
      CodeAtomLoaded kp3SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp3Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) a0 a1) ∗
        kp3EntryStack sp a0 a1 ∗ R)
    (fun rbI a0 a1 =>
      CodeAtomLoaded kp3SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (kp3Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64 a0 a1) ∗
        kp3ExitStack sp a0 a1 ∗ R)
    (fun r hr rbI a0 a1 hRec => ?_)
    (fun rbI a0 a1 hDone => ?_)
    rbS s0 s1 hNext
  · refine step_kp3_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold kp3Regs
    sym_branch hbr
    · have hpc : plSub.atomAddr kp3SubAtom.id + 0#64 = plSub.atomAddr kp3SubAtom.id :=
        BitVec.add_zero _
      rw [hpc]
      have hoff : BitVec.ofNat 64 (8 * r) + 8#64 = BitVec.ofNat 64 (8 * (r + 1)) :=
        bv64_eight_mul_succ r
      refine Reaches.mono_pre ?_
        (hRec { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 })
      have hrg :
          { rb0 with
            sp := sp
            x28 := pl0.atomAddr keccakRcAtom.id
            x8 := BitVec.ofNat 64 (8 * r) + 8#64
            x9 := rbS'.x9
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
            simd := (kp3Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
              (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
              (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64))).simd } =
          kp3Regs rb0
            { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }
            sp (pl0.atomAddr keccakRcAtom.id) (BitVec.ofNat 64 (8 * (r + 1)))
            (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64)) := by
        dsimp only [kp3Regs]; rw [hoff]
      exact keccak_branch_back hrg (kp3_exit_to_entry sp _ _)
    · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
  · refine step_kp3_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold kp3Regs
    sym_branch hbr
    have hoff : BitVec.ofNat 64 (8 * 23) + 8#64 = 0xc0#64 := by decide
    refine Reaches.mono_pre ?_
      (hDone { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 })
    have hrg :
        { rb0 with
          sp := sp
          x28 := pl0.atomAddr keccakRcAtom.id
          x8 := BitVec.ofNat 64 (8 * 23) + 8#64
          x9 := rbS'.x9
          pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64
          simd := (kp3Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * 23) + 8#64)
            (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64))).simd } =
        kp3Regs rb0
          { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 }
          sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64
          (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
          (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64)) := by
      dsimp only [kp3Regs]; rw [hoff]
    exact keccak_branch_exit hrg

/-- Full 24-round `Keccak-f[1600]` dual-lane loop `KP#3` on `generateKeypairAtom`
    (`+0xecc` -> `+0x11f4`). -/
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
        kp3EntryStack sp s0 s1 ∗ R) post :=
  step_keccak_parent_lift4
    (codeAtomLoaded_subslice_noRelocs (len := 0x328) rfl (by decide) (by decide) (by decide)
      (by rw [parent_len]; omega) (by decide))
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_kp3_sub_loop (pl0 := pl0) (R := R') rb0 rbS s0 s1 hsp hDone)
    hNext

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedKeccak23
