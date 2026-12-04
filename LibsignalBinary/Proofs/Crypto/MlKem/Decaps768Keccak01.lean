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
# 24-Round Dual-Lane `Keccak-f[1600]` Loops `DEC#0..1` (`Decaps768Keccak01`)

Proves 24-round `SHAKE-128` permutation loops `DEC#0..1` for Incremental
ML-KEM-768 (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak01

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

/-! ### Loop `DEC#0` (`0x43a4 .. 0x46b8`, exit `0x46bc`) -/

@[expose] def dec0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x43a4 0x318

@[expose] def dec0SubAtom : CodeAtom := subAtom 216 dec0Bytes

@[expose] def dec0Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp
    x21 := rcBase
    x8 := off
    x9 := rbS.x9
    pstate := rbS.pstate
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
  scratchSlot (sp + 0x6e0#64) ∗
  scratchSlot (sp + 0x6f0#64) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  scratchSlot (sp + 0x730#64) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64)

@[expose] def dec0ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x6e0#64) ∗
  scratchSlot (sp + 0x6f0#64) ∗
  ptsTo (sp + 0x720#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  scratchSlot (sp + 0x730#64) ∗
  ptsTo (sp + 0x7c0#64) .full (leBytes128 (dualLane s0 s1 9)) ∗
  scratchSlot (sp + 0x900#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x930#64) ∗
  scratchSlot (sp + 0x940#64)

private theorem dec0_exit_to_entry (sp : BitVec 64) (s0 s1 : KeccakState) :
    dec0ExitStack sp s0 s1 ⊢ dec0EntryStack sp s0 s1 :=
  (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Entails.refl _))))))))))

private theorem step_dec0_body {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} {r : Nat} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 24)
    (hcont : ∀ rbS' : MachineRegs,
      let rc := keccakRoundConstants.getD r 0#64
      Reaches onExit (plSub.atomAddr dec0SubAtom.id + 0x314#64)
        (CodeAtomLoaded dec0SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn ({ dec0Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * r) + 8#64)
            (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
          dec0ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr dec0SubAtom.id)
      (CodeAtomLoaded dec0SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec0Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) s0 s1) ∗
        dec0EntryStack sp s0 s1 ∗ R) post := by
  refine step_with_keccakRc hr ?_
  unfold dec0EntryStack
  keccak_open_scratches
  unfold dec0Regs
  generalize hrc : keccakRoundConstants.getD r 0#64 = rc
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x314
  keccak_match_state dec0ExitStack (fun rbS' =>
    CodeAtomLoaded dec0SubAtom plSub ∗
      RODataAtomLoaded keccakRcAtom pl0 ∗
      regsOwn ({ dec0Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
        (BitVec.ofNat 64 (8 * r) + 8#64)
        (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
      dec0ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R)
  · dsimp only [dec0Regs]
    refine congrArg
      (fun sr => { rb0 with
        sp := sp
        x21 := pl0.atomAddr keccakRcAtom.id
        x8 := BitVec.ofNat 64 (8 * r) + 8#64
        x9 := pl0.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
        simd := sr })
      (simd_ext_eq ?_ rfl rfl rfl rfl ?_ rfl ?_ ?_ rfl ?_ ?_ ?_ ?_ rfl ?_ rfl ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl)
    all_goals close_keccak_lane_z
  rotate_right 1
  · subst hrc; exact hcont _
  all_goals close_keccak_lane_z

private theorem step_dec0_sub_loop {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr dec0SubAtom.id + 0x318#64)
        (CodeAtomLoaded dec0SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec0Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec0ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (plSub.atomAddr dec0SubAtom.id)
      (CodeAtomLoaded dec0SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec0Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec0EntryStack sp s0 s1 ∗ R) post := by
  refine step_keccak24_rounds
    (fun r rbI a0 a1 =>
      CodeAtomLoaded dec0SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec0Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) a0 a1) ∗
        dec0EntryStack sp a0 a1 ∗ R)
    (fun rbI a0 a1 =>
      CodeAtomLoaded dec0SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec0Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64 a0 a1) ∗
        dec0ExitStack sp a0 a1 ∗ R)
    (fun r hr rbI a0 a1 hRec => ?_)
    (fun rbI a0 a1 hDone => ?_)
    rbS s0 s1 hNext
  · refine step_dec0_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold dec0Regs
    sym_branch hbr
    · have hpc : plSub.atomAddr dec0SubAtom.id + 0#64 = plSub.atomAddr dec0SubAtom.id :=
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
            simd := (dec0Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
              (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
              (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64))).simd } =
          dec0Regs rb0
            { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }
            sp (pl0.atomAddr keccakRcAtom.id) (BitVec.ofNat 64 (8 * (r + 1)))
            (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64)) := by
        dsimp only [dec0Regs]; rw [hoff]
      exact keccak_branch_back hrg (dec0_exit_to_entry sp _ _)
    · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
  · refine step_dec0_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold dec0Regs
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
          simd := (dec0Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * 23) + 8#64)
            (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64))).simd } =
        dec0Regs rb0
          { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 }
          sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64
          (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
          (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64)) := by
      dsimp only [dec0Regs]; rw [hoff]
    exact keccak_branch_exit hrg

/-- Full 24-round `Keccak-f[1600]` dual-lane loop `DEC#0` on `decapsulateNeonAtom`
    (`+0x43a4` -> `+0x46bc`). -/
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
        dec0EntryStack sp s0 s1 ∗ R) post :=
  step_keccak_parent_lift4
    (codeAtomLoaded_subslice_noRelocs (len := 0x318) rfl (by decide) (by decide) (by decide)
      (by rw [parent_len]; omega) (by decide))
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_dec0_sub_loop (pl0 := pl0) (R := R') rb0 rbS s0 s1 hsp hDone)
    hNext

/-! ### Loop `DEC#1` (`0x4784 .. 0x4a98`, exit `0x4a9c`) -/

@[expose] def dec1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x4784 0x318

@[expose] def dec1SubAtom : CodeAtom := subAtom 217 dec1Bytes

@[expose] def dec1Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp
    x21 := rcBase
    x8 := off
    x9 := rbS.x9
    pstate := rbS.pstate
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
  scratchSlot (sp + 0x610#64) ∗
  scratchSlot (sp + 0x620#64) ∗
  scratchSlot (sp + 0x630#64) ∗
  scratchSlot (sp + 0x690#64) ∗
  scratchSlot (sp + 0x6a0#64) ∗
  scratchSlot (sp + 0x6b0#64) ∗
  scratchSlot (sp + 0x6c0#64) ∗
  scratchSlot (sp + 0x6d0#64) ∗
  scratchSlot (sp + 0x8f0#64) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x940#64)

@[expose] def dec1ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  ptsTo (sp + 0x610#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane s0 s1 2)) ∗
  scratchSlot (sp + 0x690#64) ∗
  scratchSlot (sp + 0x6a0#64) ∗
  scratchSlot (sp + 0x6b0#64) ∗
  scratchSlot (sp + 0x6c0#64) ∗
  scratchSlot (sp + 0x6d0#64) ∗
  scratchSlot (sp + 0x8f0#64) ∗
  ptsTo (sp + 0x930#64) .full (leBytes128 (dualLane s0 s1 4)) ∗
  scratchSlot (sp + 0x940#64)

private theorem dec1_exit_to_entry (sp : BitVec 64) (s0 s1 : KeccakState) :
    dec1ExitStack sp s0 s1 ⊢ dec1EntryStack sp s0 s1 :=
  (Carbon.sepConj_mono (ptsTo_to_scratchSlot (sp + 0x610#64) (dualLane s0 s1 5)) (Carbon.sepConj_mono (ptsTo_to_scratchSlot (sp + 0x620#64) (dualLane s0 s1 1)) (Carbon.sepConj_mono (ptsTo_to_scratchSlot (sp + 0x630#64) (dualLane s0 s1 2)) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Entails.refl _)))))))))))

private theorem step_dec1_body {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} {r : Nat} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 24)
    (hcont : ∀ rbS' : MachineRegs,
      let rc := keccakRoundConstants.getD r 0#64
      Reaches onExit (plSub.atomAddr dec1SubAtom.id + 0x314#64)
        (CodeAtomLoaded dec1SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn ({ dec1Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * r) + 8#64)
            (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
          dec1ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr dec1SubAtom.id)
      (CodeAtomLoaded dec1SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec1Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) s0 s1) ∗
        dec1EntryStack sp s0 s1 ∗ R) post := by
  refine step_with_keccakRc hr ?_
  unfold dec1EntryStack
  keccak_open_scratches
  unfold dec1Regs
  generalize hrc : keccakRoundConstants.getD r 0#64 = rc
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x314
  keccak_match_state dec1ExitStack (fun rbS' =>
    CodeAtomLoaded dec1SubAtom plSub ∗
      RODataAtomLoaded keccakRcAtom pl0 ∗
      regsOwn ({ dec1Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
        (BitVec.ofNat 64 (8 * r) + 8#64)
        (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
      dec1ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R)
  · dsimp only [dec1Regs]
    refine congrArg
      (fun sr => { rb0 with
        sp := sp
        x21 := pl0.atomAddr keccakRcAtom.id
        x8 := BitVec.ofNat 64 (8 * r) + 8#64
        x9 := pl0.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
        simd := sr })
      (simd_ext_eq rfl rfl ?_ rfl ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ rfl ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_)
    all_goals close_keccak_lane_z
  rotate_right 1
  · subst hrc; exact hcont _
  all_goals close_keccak_lane_z

private theorem step_dec1_sub_loop {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr dec1SubAtom.id + 0x318#64)
        (CodeAtomLoaded dec1SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (dec1Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          dec1ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (plSub.atomAddr dec1SubAtom.id)
      (CodeAtomLoaded dec1SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec1Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        dec1EntryStack sp s0 s1 ∗ R) post := by
  refine step_keccak24_rounds
    (fun r rbI a0 a1 =>
      CodeAtomLoaded dec1SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec1Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) a0 a1) ∗
        dec1EntryStack sp a0 a1 ∗ R)
    (fun rbI a0 a1 =>
      CodeAtomLoaded dec1SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (dec1Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64 a0 a1) ∗
        dec1ExitStack sp a0 a1 ∗ R)
    (fun r hr rbI a0 a1 hRec => ?_)
    (fun rbI a0 a1 hDone => ?_)
    rbS s0 s1 hNext
  · refine step_dec1_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold dec1Regs
    sym_branch hbr
    · have hpc : plSub.atomAddr dec1SubAtom.id + 0#64 = plSub.atomAddr dec1SubAtom.id :=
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
            simd := (dec1Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
              (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
              (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64))).simd } =
          dec1Regs rb0
            { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }
            sp (pl0.atomAddr keccakRcAtom.id) (BitVec.ofNat 64 (8 * (r + 1)))
            (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64)) := by
        dsimp only [dec1Regs]; rw [hoff]
      exact keccak_branch_back hrg (dec1_exit_to_entry sp _ _)
    · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
  · refine step_dec1_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold dec1Regs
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
          simd := (dec1Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * 23) + 8#64)
            (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64))).simd } =
        dec1Regs rb0
          { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 }
          sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64
          (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
          (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64)) := by
      dsimp only [dec1Regs]; rw [hoff]
    exact keccak_branch_exit hrg

/-- Full 24-round `Keccak-f[1600]` dual-lane loop `DEC#1` on `decapsulateNeonAtom`
    (`+0x4784` -> `+0x4a9c`). -/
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
        dec1EntryStack sp s0 s1 ∗ R) post :=
  step_keccak_parent_lift4
    (codeAtomLoaded_subslice_noRelocs (len := 0x318) rfl (by decide) (by decide) (by decide)
      (by rw [parent_len]; omega) (by decide))
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_dec1_sub_loop (pl0 := pl0) (R := R') rb0 rbS s0 s1 hsp hDone)
    hNext

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Keccak01
