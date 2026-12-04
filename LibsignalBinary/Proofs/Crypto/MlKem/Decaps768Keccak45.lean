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
# 24-Round Dual-Lane `Keccak-f[1600]` Loops `DEC#4..5` (`Decaps768Keccak45`)

Proves 24-round `SHAKE-128` permutation loops `DEC#4..5` for Incremental
ML-KEM-768 (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak45

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Entails MachineRegs Reaches SimdRegs subPState regsOwn ptsTo)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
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

abbrev decapsulateNeonAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom

private theorem parent_len : decapsulateNeonAtom.bytes.length = 56724 := rfl

/-! ### Loop `DEC#4` (`0x52e0 .. 0x5604`, exit `0x5608`) -/

@[expose] def dec4Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x52e0 0x328

@[expose] def dec4SubAtom : CodeAtom := subAtom 220 dec4Bytes

@[expose] def dec4Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp
    x21 := rcBase
    x8 := off
    x9 := rbS.x9
    pstate := rbS.pstate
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
  scratchSlot (sp + 0x5b0#64) ∗
  scratchSlot (sp + 0x5c0#64) ∗
  scratchSlot (sp + 0x5d0#64) ∗
  scratchSlot (sp + 0x5e0#64) ∗
  scratchSlot (sp + 0x5f0#64) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8d0#64) ∗
  scratchSlot (sp + 0x8e0#64) ∗
  scratchSlot (sp + 0x8f0#64)

@[expose] def dec4ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x5b0#64) ∗
  scratchSlot (sp + 0x5c0#64) ∗
  scratchSlot (sp + 0x5d0#64) ∗
  scratchSlot (sp + 0x5e0#64) ∗
  scratchSlot (sp + 0x5f0#64) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x820#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8d0#64) ∗
  scratchSlot (sp + 0x8e0#64) ∗
  scratchSlot (sp + 0x8f0#64)

private theorem dec4_exit_to_entry (sp : BitVec 64) (s0 s1 : KeccakState) :
    dec4ExitStack sp s0 s1 ⊢ dec4EntryStack sp s0 s1 :=
  (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Entails.refl _)))))))))))

private theorem step_dec4_body {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} {r : Nat} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 24)
    (hcont : ∀ rbS' : MachineRegs,
      let rc := keccakRoundConstants.getD r 0#64
      Reaches onExit (plSub.atomAddr dec4SubAtom.id + 0x324#64)
        (CodeAtomLoaded dec4SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn ({ dec4Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * r) + 8#64)
            (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
          dec4ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr dec4SubAtom.id)
      (CodeAtomLoaded dec4SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec4Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) s0 s1) ∗
        dec4EntryStack sp s0 s1 ∗ R) post := by
  refine step_with_keccakRc hr ?_
  unfold dec4EntryStack
  keccak_open_scratches
  unfold dec4Regs
  generalize hrc : keccakRoundConstants.getD r 0#64 = rc
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x324
  keccak_match_state dec4ExitStack (fun rbS' =>
    CodeAtomLoaded dec4SubAtom plSub ∗
      RODataAtomLoaded keccakRcAtom pl0 ∗
      regsOwn ({ dec4Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
        (BitVec.ofNat 64 (8 * r) + 8#64)
        (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
      dec4ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R)
  · dsimp only [dec4Regs]
    refine congrArg
      (fun sr => { rb0 with
        sp := sp
        x21 := pl0.atomAddr keccakRcAtom.id
        x8 := BitVec.ofNat 64 (8 * r) + 8#64
        x9 := pl0.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
        simd := sr })
      (simd_ext_eq rfl rfl ?_ rfl ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_)
    all_goals close_keccak_lane_z
  rotate_right 1
  · subst hrc; exact hcont _
  all_goals close_keccak_lane_z

private theorem step_dec4_sub_loop {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr dec4SubAtom.id + 0x328#64)
        (CodeAtomLoaded dec4SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec4Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec4ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (plSub.atomAddr dec4SubAtom.id)
      (CodeAtomLoaded dec4SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec4Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec4EntryStack sp s0 s1 ∗ R) post := by
  refine step_keccak24_rounds
    (fun r rbI a0 a1 =>
      CodeAtomLoaded dec4SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec4Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) a0 a1) ∗
        dec4EntryStack sp a0 a1 ∗ R)
    (fun rbI a0 a1 =>
      CodeAtomLoaded dec4SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec4Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64 a0 a1) ∗
        dec4ExitStack sp a0 a1 ∗ R)
    (fun r hr rbI a0 a1 hRec => ?_)
    (fun rbI a0 a1 hDone => ?_)
    rbS s0 s1 hNext
  · refine step_dec4_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold dec4Regs
    sym_branch hbr
    · have hpc : plSub.atomAddr dec4SubAtom.id + 0#64 = plSub.atomAddr dec4SubAtom.id :=
        BitVec.add_zero _
      rw [hpc]
      have hoff : BitVec.ofNat 64 (8 * r) + 8#64 = BitVec.ofNat 64 (8 * (r + 1)) :=
        bv64_eight_mul_succ r
      refine Reaches.mono_pre ?_
        (hRec { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 })
      have hrg :
          { rb0 with
            sp := sp
            x21 := pl0.atomAddr keccakRcAtom.id
            x8 := BitVec.ofNat 64 (8 * r) + 8#64
            x9 := rbS'.x9
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
            simd := (dec4Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
              (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
              (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64))).simd } =
          dec4Regs rb0
            { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }
            sp (pl0.atomAddr keccakRcAtom.id) (BitVec.ofNat 64 (8 * (r + 1)))
            (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64)) := by
        dsimp only [dec4Regs]; rw [hoff]
      exact keccak_branch_back hrg (dec4_exit_to_entry sp _ _)
    · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
  · refine step_dec4_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold dec4Regs
    sym_branch hbr
    have hoff : BitVec.ofNat 64 (8 * 23) + 8#64 = 0xc0#64 := by decide
    refine Reaches.mono_pre ?_
      (hDone { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 })
    have hrg :
        { rb0 with
          sp := sp
          x21 := pl0.atomAddr keccakRcAtom.id
          x8 := BitVec.ofNat 64 (8 * 23) + 8#64
          x9 := rbS'.x9
          pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64
          simd := (dec4Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * 23) + 8#64)
            (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64))).simd } =
        dec4Regs rb0
          { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 }
          sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64
          (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
          (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64)) := by
      dsimp only [dec4Regs]; rw [hoff]
    exact keccak_branch_exit hrg

/-- Full 24-round `Keccak-f[1600]` dual-lane loop `DEC#4` on `decapsulateNeonAtom`
    (`+0x52e0` -> `+0x5608`). -/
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
        dec4EntryStack sp s0 s1 ∗ R) post :=
  step_keccak_parent_lift4
    (codeAtomLoaded_subslice_noRelocs (len := 0x328) rfl (by decide) (by decide) (by decide)
      (by rw [parent_len]; omega) (by decide))
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_dec4_sub_loop (pl0 := pl0) (R := R') rb0 rbS s0 s1 hsp hDone)
    hNext

/-! ### Loop `DEC#5` (`0x56a8 .. 0x59e4`, exit `0x59e8`) -/

@[expose] def dec5Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x56a8 0x340

@[expose] def dec5SubAtom : CodeAtom := subAtom 221 dec5Bytes

@[expose] def dec5Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp
    x21 := rcBase
    x8 := off
    x9 := rbS.x9
    pstate := rbS.pstate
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
  scratchSlot (sp + 0x590#64) ∗
  scratchSlot (sp + 0x5a0#64) ∗
  scratchSlot (sp + 0x740#64) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8d0#64) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  scratchSlot (sp + 0x8f0#64)

@[expose] def dec5ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x590#64) ∗
  scratchSlot (sp + 0x5a0#64) ∗
  scratchSlot (sp + 0x740#64) ∗
  ptsTo (sp + 0x750#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x760#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x810#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  ptsTo (sp + 0x850#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  ptsTo (sp + 0x870#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x880#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  scratchSlot (sp + 0x890#64) ∗
  scratchSlot (sp + 0x8d0#64) ∗
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  scratchSlot (sp + 0x8f0#64)

private theorem dec5_exit_to_entry (sp : BitVec 64) (s0 s1 : KeccakState) :
    dec5ExitStack sp s0 s1 ⊢ dec5EntryStack sp s0 s1 :=
  (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Entails.refl _))))))))))))))

private theorem step_dec5_body {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} {r : Nat} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 24)
    (hcont : ∀ rbS' : MachineRegs,
      let rc := keccakRoundConstants.getD r 0#64
      Reaches onExit (plSub.atomAddr dec5SubAtom.id + 0x33c#64)
        (CodeAtomLoaded dec5SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn ({ dec5Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * r) + 8#64)
            (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
          dec5ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr dec5SubAtom.id)
      (CodeAtomLoaded dec5SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec5Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) s0 s1) ∗
        dec5EntryStack sp s0 s1 ∗ R) post := by
  refine step_with_keccakRc hr ?_
  unfold dec5EntryStack
  keccak_open_scratches
  unfold dec5Regs
  generalize hrc : keccakRoundConstants.getD r 0#64 = rc
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x33c
  keccak_match_state dec5ExitStack (fun rbS' =>
    CodeAtomLoaded dec5SubAtom plSub ∗
      RODataAtomLoaded keccakRcAtom pl0 ∗
      regsOwn ({ dec5Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
        (BitVec.ofNat 64 (8 * r) + 8#64)
        (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
      dec5ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R)
  · dsimp only [dec5Regs]
    refine congrArg
      (fun sr => { rb0 with
        sp := sp
        x21 := pl0.atomAddr keccakRcAtom.id
        x8 := BitVec.ofNat 64 (8 * r) + 8#64
        x9 := pl0.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
        simd := sr })
      (simd_ext_eq rfl rfl rfl rfl rfl rfl ?_ rfl rfl ?_ rfl ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ rfl ?_ ?_ ?_ rfl ?_ rfl rfl rfl ?_ ?_ ?_)
    all_goals close_keccak_lane_z
  rotate_right 1
  · subst hrc; exact hcont _
  all_goals close_keccak_lane_z

private theorem step_dec5_sub_loop {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr dec5SubAtom.id + 0x340#64)
        (CodeAtomLoaded dec5SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec5Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec5ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (plSub.atomAddr dec5SubAtom.id)
      (CodeAtomLoaded dec5SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec5Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec5EntryStack sp s0 s1 ∗ R) post := by
  refine step_keccak24_rounds
    (fun r rbI a0 a1 =>
      CodeAtomLoaded dec5SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec5Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) a0 a1) ∗
        dec5EntryStack sp a0 a1 ∗ R)
    (fun rbI a0 a1 =>
      CodeAtomLoaded dec5SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec5Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64 a0 a1) ∗
        dec5ExitStack sp a0 a1 ∗ R)
    (fun r hr rbI a0 a1 hRec => ?_)
    (fun rbI a0 a1 hDone => ?_)
    rbS s0 s1 hNext
  · refine step_dec5_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold dec5Regs
    sym_branch hbr
    · have hpc : plSub.atomAddr dec5SubAtom.id + 0#64 = plSub.atomAddr dec5SubAtom.id :=
        BitVec.add_zero _
      rw [hpc]
      have hoff : BitVec.ofNat 64 (8 * r) + 8#64 = BitVec.ofNat 64 (8 * (r + 1)) :=
        bv64_eight_mul_succ r
      refine Reaches.mono_pre ?_
        (hRec { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 })
      have hrg :
          { rb0 with
            sp := sp
            x21 := pl0.atomAddr keccakRcAtom.id
            x8 := BitVec.ofNat 64 (8 * r) + 8#64
            x9 := rbS'.x9
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
            simd := (dec5Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
              (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
              (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64))).simd } =
          dec5Regs rb0
            { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }
            sp (pl0.atomAddr keccakRcAtom.id) (BitVec.ofNat 64 (8 * (r + 1)))
            (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64)) := by
        dsimp only [dec5Regs]; rw [hoff]
      exact keccak_branch_back hrg (dec5_exit_to_entry sp _ _)
    · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
  · refine step_dec5_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold dec5Regs
    sym_branch hbr
    have hoff : BitVec.ofNat 64 (8 * 23) + 8#64 = 0xc0#64 := by decide
    refine Reaches.mono_pre ?_
      (hDone { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 })
    have hrg :
        { rb0 with
          sp := sp
          x21 := pl0.atomAddr keccakRcAtom.id
          x8 := BitVec.ofNat 64 (8 * 23) + 8#64
          x9 := rbS'.x9
          pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64
          simd := (dec5Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * 23) + 8#64)
            (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64))).simd } =
        dec5Regs rb0
          { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 }
          sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64
          (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
          (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64)) := by
      dsimp only [dec5Regs]; rw [hoff]
    exact keccak_branch_exit hrg

/-- Full 24-round `Keccak-f[1600]` dual-lane loop `DEC#5` on `decapsulateNeonAtom`
    (`+0x56a8` -> `+0x59e8`). -/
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
        dec5EntryStack sp s0 s1 ∗ R) post :=
  step_keccak_parent_lift4
    (codeAtomLoaded_subslice_noRelocs (len := 0x340) rfl (by decide) (by decide) (by decide)
      (by rw [parent_len]; omega) (by decide))
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_dec5_sub_loop (pl0 := pl0) (R := R') rb0 rbS s0 s1 hsp hDone)
    hNext

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak45
