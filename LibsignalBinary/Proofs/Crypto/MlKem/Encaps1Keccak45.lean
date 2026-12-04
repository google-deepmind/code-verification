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
# 24-Round Dual-Lane `Keccak-f[1600]` Loops `E1#4..5` (`Encaps1Keccak45`)

Proves 24-round `SHAKE-128` permutation loops `E1#4..5` for Incremental
ML-KEM-768 (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak45

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (SepProp Entails MachineRegs Reaches SimdRegs subPState regsOwn ptsTo)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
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

abbrev encapsulate1SerializedAtom : CodeAtom :=
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom

private theorem parent_len : encapsulate1SerializedAtom.bytes.length = 31732 := rfl

/-! ### Loop `E1#4` (`0x14d4 .. 0x1808`, exit `0x180c`) -/

@[expose] def e14Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x14d4 0x338

@[expose] def e14SubAtom : CodeAtom := subAtom 212 e14Bytes

@[expose] def e14Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp
    x19 := rcBase
    x8 := off
    x9 := rbS.x9
    pstate := rbS.pstate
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
  scratchSlot (sp + 0x4b0#64) ∗
  scratchSlot (sp + 0x4c0#64) ∗
  scratchSlot (sp + 0x4d0#64) ∗
  scratchSlot (sp + 0x4e0#64) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗
  scratchSlot (sp + 0x810#64) ∗
  scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

@[expose] def e14ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4b0#64) ∗
  scratchSlot (sp + 0x4c0#64) ∗
  scratchSlot (sp + 0x4d0#64) ∗
  scratchSlot (sp + 0x4e0#64) ∗
  ptsTo (sp + 0x530#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x6b0#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  ptsTo (sp + 0x6c0#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗
  scratchSlot (sp + 0x810#64) ∗
  scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

private theorem e14_exit_to_entry (sp : BitVec 64) (s0 s1 : KeccakState) :
    e14ExitStack sp s0 s1 ⊢ e14EntryStack sp s0 s1 :=
  (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Entails.refl _))))))))))))

private theorem step_e14_body {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} {r : Nat} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 24)
    (hcont : ∀ rbS' : MachineRegs,
      let rc := keccakRoundConstants.getD r 0#64
      Reaches onExit (plSub.atomAddr e14SubAtom.id + 0x334#64)
        (CodeAtomLoaded e14SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn ({ e14Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * r) + 8#64)
            (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
          e14ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e14SubAtom.id)
      (CodeAtomLoaded e14SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e14Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) s0 s1) ∗
        e14EntryStack sp s0 s1 ∗ R) post := by
  refine step_with_keccakRc hr ?_
  unfold e14EntryStack
  keccak_open_scratches
  unfold e14Regs
  generalize hrc : keccakRoundConstants.getD r 0#64 = rc
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x334
  keccak_match_state e14ExitStack (fun rbS' =>
    CodeAtomLoaded e14SubAtom plSub ∗
      RODataAtomLoaded keccakRcAtom pl0 ∗
      regsOwn ({ e14Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
        (BitVec.ofNat 64 (8 * r) + 8#64)
        (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
      e14ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R)
  · dsimp only [e14Regs]
    refine congrArg
      (fun sr => { rb0 with
        sp := sp
        x19 := pl0.atomAddr keccakRcAtom.id
        x8 := BitVec.ofNat 64 (8 * r) + 8#64
        x9 := pl0.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
        simd := sr })
      (simd_ext_eq rfl rfl rfl rfl ?_ rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_)
    all_goals close_keccak_lane_z
  rotate_right 1
  · subst hrc; exact hcont _
  all_goals close_keccak_lane_z

private theorem step_e14_sub_loop {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr e14SubAtom.id + 0x338#64)
        (CodeAtomLoaded e14SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e14Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e14ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e14SubAtom.id)
      (CodeAtomLoaded e14SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e14Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e14EntryStack sp s0 s1 ∗ R) post := by
  refine step_keccak24_rounds
    (fun r rbI a0 a1 =>
      CodeAtomLoaded e14SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e14Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) a0 a1) ∗
        e14EntryStack sp a0 a1 ∗ R)
    (fun rbI a0 a1 =>
      CodeAtomLoaded e14SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e14Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64 a0 a1) ∗
        e14ExitStack sp a0 a1 ∗ R)
    (fun r hr rbI a0 a1 hRec => ?_)
    (fun rbI a0 a1 hDone => ?_)
    rbS s0 s1 hNext
  · refine step_e14_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold e14Regs
    sym_branch hbr
    · have hpc : plSub.atomAddr e14SubAtom.id + 0#64 = plSub.atomAddr e14SubAtom.id :=
        BitVec.add_zero _
      rw [hpc]
      have hoff : BitVec.ofNat 64 (8 * r) + 8#64 = BitVec.ofNat 64 (8 * (r + 1)) :=
        bv64_eight_mul_succ r
      refine Reaches.mono_pre ?_
        (hRec { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 })
      have hrg :
          { rb0 with
            sp := sp
            x19 := pl0.atomAddr keccakRcAtom.id
            x8 := BitVec.ofNat 64 (8 * r) + 8#64
            x9 := rbS'.x9
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
            simd := (e14Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
              (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
              (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64))).simd } =
          e14Regs rb0
            { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }
            sp (pl0.atomAddr keccakRcAtom.id) (BitVec.ofNat 64 (8 * (r + 1)))
            (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64)) := by
        dsimp only [e14Regs]; rw [hoff]
      exact keccak_branch_back hrg (e14_exit_to_entry sp _ _)
    · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
  · refine step_e14_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold e14Regs
    sym_branch hbr
    have hoff : BitVec.ofNat 64 (8 * 23) + 8#64 = 0xc0#64 := by decide
    refine Reaches.mono_pre ?_
      (hDone { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 })
    have hrg :
        { rb0 with
          sp := sp
          x19 := pl0.atomAddr keccakRcAtom.id
          x8 := BitVec.ofNat 64 (8 * 23) + 8#64
          x9 := rbS'.x9
          pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64
          simd := (e14Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * 23) + 8#64)
            (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64))).simd } =
        e14Regs rb0
          { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 }
          sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64
          (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
          (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64)) := by
      dsimp only [e14Regs]; rw [hoff]
    exact keccak_branch_exit hrg

/-- Full 24-round `Keccak-f[1600]` dual-lane loop `E1#4` on `encapsulate1SerializedAtom`
    (`+0x14d4` -> `+0x180c`). -/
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
        e14EntryStack sp s0 s1 ∗ R) post :=
  step_keccak_parent_lift4
    (codeAtomLoaded_subslice_noRelocs (len := 0x338) rfl (by decide) (by decide) (by decide)
      (by rw [parent_len]; omega) (by decide))
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_e14_sub_loop (pl0 := pl0) (R := R') rb0 rbS s0 s1 hsp hDone)
    hNext

/-! ### Loop `E1#5` (`0x18a8 .. 0x1be4`, exit `0x1be8`) -/

@[expose] def e15Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom 0x18a8 0x340

@[expose] def e15SubAtom : CodeAtom := subAtom 213 e15Bytes

@[expose] def e15Regs (rb0 rbS : MachineRegs) (sp rcBase off : BitVec 64)
    (s0 s1 : KeccakState) : MachineRegs :=
  { rb0 with
    sp := sp
    x19 := rcBase
    x8 := off
    x9 := rbS.x9
    pstate := rbS.pstate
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
  scratchSlot (sp + 0x4a0#64) ∗
  ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  scratchSlot (sp + 0x660#64) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  scratchSlot (sp + 0x7c0#64) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗
  scratchSlot (sp + 0x810#64) ∗
  scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

@[expose] def e15ExitStack (sp : BitVec 64) (s0 s1 : KeccakState) : SepProp :=
  scratchSlot (sp + 0x4a0#64) ∗
  ptsTo (sp + 0x620#64) .full (leBytes128 (dualLane s0 s1 10)) ∗
  ptsTo (sp + 0x630#64) .full (leBytes128 (dualLane s0 s1 5)) ∗
  ptsTo (sp + 0x640#64) .full (leBytes128 (dualLane s0 s1 6)) ∗
  ptsTo (sp + 0x650#64) .full (leBytes128 (dualLane s0 s1 7)) ∗
  scratchSlot (sp + 0x660#64) ∗
  ptsTo (sp + 0x670#64) .full (leBytes128 (dualLane s0 s1 13)) ∗
  ptsTo (sp + 0x680#64) .full (leBytes128 (dualLane s0 s1 3)) ∗
  ptsTo (sp + 0x780#64) .full (leBytes128 (dualLane s0 s1 8)) ∗
  scratchSlot (sp + 0x7c0#64) ∗
  ptsTo (sp + 0x7d0#64) .full (leBytes128 (dualLane s0 s1 1)) ∗
  scratchSlot (sp + 0x7f0#64) ∗
  scratchSlot (sp + 0x800#64) ∗
  scratchSlot (sp + 0x810#64) ∗
  scratchSlot (sp + 0x820#64) ∗
  ptsTo (sp + 0x8a0#64) .full (leBytes128 (dualLane s0 s1 23))

private theorem e15_exit_to_entry (sp : BitVec 64) (s0 s1 : KeccakState) :
    e15ExitStack sp s0 s1 ⊢ e15EntryStack sp s0 s1 :=
  (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Carbon.sepConj_mono (Entails.refl _) (Entails.refl _))))))))))))))))

private theorem step_e15_body {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} {r : Nat} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0) (hr : r < 24)
    (hcont : ∀ rbS' : MachineRegs,
      let rc := keccakRoundConstants.getD r 0#64
      Reaches onExit (plSub.atomAddr e15SubAtom.id + 0x33c#64)
        (CodeAtomLoaded e15SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn ({ e15Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * r) + 8#64)
            (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
          e15ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e15SubAtom.id)
      (CodeAtomLoaded e15SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e15Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) s0 s1) ∗
        e15EntryStack sp s0 s1 ∗ R) post := by
  refine step_with_keccakRc hr ?_
  unfold e15EntryStack
  keccak_open_scratches
  unfold e15Regs
  generalize hrc : keccakRoundConstants.getD r 0#64 = rc
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x33c
  keccak_match_state e15ExitStack (fun rbS' =>
    CodeAtomLoaded e15SubAtom plSub ∗
      RODataAtomLoaded keccakRcAtom pl0 ∗
      regsOwn ({ e15Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
        (BitVec.ofNat 64 (8 * r) + 8#64)
        (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) with
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }) ∗
      e15ExitStack sp (keccakF1600Round s0 rc) (keccakF1600Round s1 rc) ∗ R)
  · dsimp only [e15Regs]
    refine congrArg
      (fun sr => { rb0 with
        sp := sp
        x19 := pl0.atomAddr keccakRcAtom.id
        x8 := BitVec.ofNat 64 (8 * r) + 8#64
        x9 := pl0.atomAddr keccakRcAtom.id + BitVec.ofNat 64 (8 * r)
        pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
        simd := sr })
      (simd_ext_eq rfl rfl rfl rfl rfl rfl ?_ ?_ ?_ rfl ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ rfl ?_ rfl ?_ rfl ?_ rfl rfl ?_ rfl rfl rfl ?_ ?_)
    all_goals close_keccak_lane_z
  rotate_right 1
  · subst hrc; exact hcont _
  all_goals close_keccak_lane_z

private theorem step_e15_sub_loop {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (s0 s1 : KeccakState)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr e15SubAtom.id + 0x340#64)
        (CodeAtomLoaded e15SubAtom plSub ∗
          RODataAtomLoaded keccakRcAtom pl0 ∗
          regsOwn (e15Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            0xc0#64 (keccakF1600 s0) (keccakF1600 s1)) ∗
          e15ExitStack sp (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (plSub.atomAddr e15SubAtom.id)
      (CodeAtomLoaded e15SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e15Regs rb0 rbS sp (pl0.atomAddr keccakRcAtom.id) 0#64 s0 s1) ∗
        e15EntryStack sp s0 s1 ∗ R) post := by
  refine step_keccak24_rounds
    (fun r rbI a0 a1 =>
      CodeAtomLoaded e15SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e15Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id)
          (BitVec.ofNat 64 (8 * r)) a0 a1) ∗
        e15EntryStack sp a0 a1 ∗ R)
    (fun rbI a0 a1 =>
      CodeAtomLoaded e15SubAtom plSub ∗
        RODataAtomLoaded keccakRcAtom pl0 ∗
        regsOwn (e15Regs rb0 rbI sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64 a0 a1) ∗
        e15ExitStack sp a0 a1 ∗ R)
    (fun r hr rbI a0 a1 hRec => ?_)
    (fun rbI a0 a1 hDone => ?_)
    rbS s0 s1 hNext
  · refine step_e15_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold e15Regs
    sym_branch hbr
    · have hpc : plSub.atomAddr e15SubAtom.id + 0#64 = plSub.atomAddr e15SubAtom.id :=
        BitVec.add_zero _
      rw [hpc]
      have hoff : BitVec.ofNat 64 (8 * r) + 8#64 = BitVec.ofNat 64 (8 * (r + 1)) :=
        bv64_eight_mul_succ r
      refine Reaches.mono_pre ?_
        (hRec { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 })
      have hrg :
          { rb0 with
            sp := sp
            x19 := pl0.atomAddr keccakRcAtom.id
            x8 := BitVec.ofNat 64 (8 * r) + 8#64
            x9 := rbS'.x9
            pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64
            simd := (e15Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
              (BitVec.ofNat 64 (8 * r) + 8#64)
              (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
              (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64))).simd } =
          e15Regs rb0
            { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * r) + 8#64) 0xc0#64 }
            sp (pl0.atomAddr keccakRcAtom.id) (BitVec.ofNat 64 (8 * (r + 1)))
            (keccakF1600Round a0 (keccakRoundConstants.getD r 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD r 0#64)) := by
        dsimp only [e15Regs]; rw [hoff]
      exact keccak_branch_back hrg (e15_exit_to_entry sp _ _)
    · rw [bne_0xc0_true_of_lt (by omega)] at hbr; cases hbr
  · refine step_e15_body rb0 rbI a0 a1 hsp (by omega) fun rbS' => ?_
    dsimp only
    unfold e15Regs
    sym_branch hbr
    have hoff : BitVec.ofNat 64 (8 * 23) + 8#64 = 0xc0#64 := by decide
    refine Reaches.mono_pre ?_
      (hDone { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 })
    have hrg :
        { rb0 with
          sp := sp
          x19 := pl0.atomAddr keccakRcAtom.id
          x8 := BitVec.ofNat 64 (8 * 23) + 8#64
          x9 := rbS'.x9
          pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64
          simd := (e15Regs rb0 rbS' sp (pl0.atomAddr keccakRcAtom.id)
            (BitVec.ofNat 64 (8 * 23) + 8#64)
            (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
            (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64))).simd } =
        e15Regs rb0
          { rbS' with pstate := subPState (BitVec.ofNat 64 (8 * 23) + 8#64) 0xc0#64 }
          sp (pl0.atomAddr keccakRcAtom.id) 0xc0#64
          (keccakF1600Round a0 (keccakRoundConstants.getD 23 0#64))
          (keccakF1600Round a1 (keccakRoundConstants.getD 23 0#64)) := by
      dsimp only [e15Regs]; rw [hoff]
    exact keccak_branch_exit hrg

/-- Full 24-round `Keccak-f[1600]` dual-lane loop `E1#5` on `encapsulate1SerializedAtom`
    (`+0x18a8` -> `+0x1be8`). -/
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
        e15EntryStack sp s0 s1 ∗ R) post :=
  step_keccak_parent_lift4
    (codeAtomLoaded_subslice_noRelocs (len := 0x340) rfl (by decide) (by decide) (by decide)
      (by rw [parent_len]; omega) (by decide))
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_e15_sub_loop (pl0 := pl0) (R := R') rb0 rbS s0 s1 hsp hDone)
    hNext

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Keccak45
