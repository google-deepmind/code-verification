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
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Shared 912-Instruction `InvNTT` Tail Sub-Atom (`Decaps768InvNttB`)

Proves ONCE (in three `≤ 320`-instruction depth-1 segments `0x0000 -> 0x04a0 -> 0x09a0 -> 0x0e40`)
the shared `912`-instruction (`0x0e40` B `≤ 8192` B `WordTree`) straight-line NEON tail block
appearing byte-identically in both `InvNTT(w)` (`0x29a4 .. 0x37e4`) and `InvNTT(v')`
(`0xccb8 .. 0xdaf8`) of `mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (Dfrac SepProp Entails MachineRegs Reaches SimdRegs regsOwn ptsTo)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.SampleNttLoopKeccakBase (scratchSlot)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom vec32ToBytes vec32SlotsFrom ptsTo_vec32ToBytes_eq_slots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  Vec32 hwStage3 hwStage4 hwStage5 hwStage6 hwStage7 hwStage8Barrett
  hwInvNttTailVecs hwInvNttMidSimd hwInvNttMidPoly
)

private theorem parent_len : decapsulateNeonAtom.bytes.length = 56724 := rfl

theorem step_subAtom_lift_regs
    {onExit : ProcessOutcome → Prop} {parentAtom : CodeAtom} {pl0 : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)}
    {Pre R : SepProp} {ExitPre : MachineRegs → SepProp} {post : BitVec 64 → SepProp}
    (hSub : CodeAtomLoaded parentAtom pl0 ⊢
      CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)))
    (hExitPc : (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len =
      pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
    (hSubProof : ∀ (R' : SepProp),
      (∀ rbS' : MachineRegs,
        Reaches onExit
          ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
            (subAtom idx bs).id + BitVec.ofNat 64 len)
          (CodeAtomLoaded (subAtom idx bs)
            (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
            ExitPre rbS' ∗ R') post) →
      Reaches onExit
        ((shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)).atomAddr
          (subAtom idx bs).id)
        (CodeAtomLoaded (subAtom idx bs)
          (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗ Pre ∗ R') post)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 (start + len))
        (CodeAtomLoaded parentAtom pl0 ∗ ExitPre rbS' ∗ R) post) :
    Reaches onExit (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded parentAtom pl0 ∗ Pre ∗ R) post := by
  have hdup : (CodeAtomLoaded parentAtom pl0 ∗ Pre ∗ R) ⊢
      (CodeAtomLoaded (subAtom idx bs)
        (shiftPl pl0 (pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start)) ∗
        Pre ∗ (R ∗ CodeAtomLoaded parentAtom pl0)) := by
    conv => lhs; rw [Carbon.pers_dup (CodeAtomLoaded parentAtom pl0)]
    rw [Carbon.sepConj_assoc]
    refine Entails.trans (Carbon.sepConj_mono hSub (Entails.refl _)) ?_
    sep_perm
  refine Reaches.mono_pre hdup (hSubProof (R ∗ CodeAtomLoaded parentAtom pl0) fun rbS' => ?_)
  change Reaches onExit
    ((pl0.atomAddr parentAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len) _ post
  rw [hExitPc]
  refine Reaches.mono_pre ?_ (hNext rbS')
  sep_perm

@[expose] def invNttBBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x29a4 0x0e40

@[expose] def invNttBSubAtom : CodeAtom := subAtom 300 invNttBBytes

@[expose] def poly5160Slots (sp : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x5160#64) dq (leBytes128 (vecs ⟨0, by decide⟩)) ∗
  ptsTo (sp + 0x5170#64) dq (leBytes128 (vecs ⟨1, by decide⟩)) ∗
  ptsTo (sp + 0x5180#64) dq (leBytes128 (vecs ⟨2, by decide⟩)) ∗
  ptsTo (sp + 0x5190#64) dq (leBytes128 (vecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + 0x51a0#64) dq (leBytes128 (vecs ⟨4, by decide⟩)) ∗
  ptsTo (sp + 0x51b0#64) dq (leBytes128 (vecs ⟨5, by decide⟩)) ∗
  ptsTo (sp + 0x51c0#64) dq (leBytes128 (vecs ⟨6, by decide⟩)) ∗
  ptsTo (sp + 0x51d0#64) dq (leBytes128 (vecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + 0x51e0#64) dq (leBytes128 (vecs ⟨8, by decide⟩)) ∗
  ptsTo (sp + 0x51f0#64) dq (leBytes128 (vecs ⟨9, by decide⟩)) ∗
  ptsTo (sp + 0x5200#64) dq (leBytes128 (vecs ⟨10, by decide⟩)) ∗
  ptsTo (sp + 0x5210#64) dq (leBytes128 (vecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + 0x5220#64) dq (leBytes128 (vecs ⟨12, by decide⟩)) ∗
  ptsTo (sp + 0x5230#64) dq (leBytes128 (vecs ⟨13, by decide⟩)) ∗
  ptsTo (sp + 0x5240#64) dq (leBytes128 (vecs ⟨14, by decide⟩)) ∗
  ptsTo (sp + 0x5250#64) dq (leBytes128 (vecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + 0x5260#64) dq (leBytes128 (vecs ⟨16, by decide⟩)) ∗
  ptsTo (sp + 0x5270#64) dq (leBytes128 (vecs ⟨17, by decide⟩)) ∗
  ptsTo (sp + 0x5280#64) dq (leBytes128 (vecs ⟨18, by decide⟩)) ∗
  ptsTo (sp + 0x5290#64) dq (leBytes128 (vecs ⟨19, by decide⟩)) ∗
  ptsTo (sp + 0x52a0#64) dq (leBytes128 (vecs ⟨20, by decide⟩)) ∗
  ptsTo (sp + 0x52b0#64) dq (leBytes128 (vecs ⟨21, by decide⟩)) ∗
  ptsTo (sp + 0x52c0#64) dq (leBytes128 (vecs ⟨22, by decide⟩)) ∗
  ptsTo (sp + 0x52d0#64) dq (leBytes128 (vecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + 0x52e0#64) dq (leBytes128 (vecs ⟨24, by decide⟩)) ∗
  ptsTo (sp + 0x52f0#64) dq (leBytes128 (vecs ⟨25, by decide⟩)) ∗
  ptsTo (sp + 0x5300#64) dq (leBytes128 (vecs ⟨26, by decide⟩)) ∗
  ptsTo (sp + 0x5310#64) dq (leBytes128 (vecs ⟨27, by decide⟩)) ∗
  ptsTo (sp + 0x5320#64) dq (leBytes128 (vecs ⟨28, by decide⟩)) ∗
  ptsTo (sp + 0x5330#64) dq (leBytes128 (vecs ⟨29, by decide⟩)) ∗
  ptsTo (sp + 0x5340#64) dq (leBytes128 (vecs ⟨30, by decide⟩)) ∗
  ptsTo (sp + 0x5350#64) dq (leBytes128 (vecs ⟨31, by decide⟩))

theorem poly5160Slots_of_ptsTo (sp : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) :
    ptsTo (sp + 0x5160#64) dq (vec32ToBytes vecs) ⊢ poly5160Slots sp dq vecs := by
  rw [ptsTo_vec32ToBytes_eq_slots16 (sp + 0x5160#64) dq vecs]
  dsimp only [poly5160Slots, vec32SlotsFrom]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

theorem ptsTo_of_poly5160Slots (sp : BitVec 64) (dq : Dfrac) (vecs : Fin 32 → BitVec 128) :
    poly5160Slots sp dq vecs ⊢ ptsTo (sp + 0x5160#64) dq (vec32ToBytes vecs) := by
  rw [ptsTo_vec32ToBytes_eq_slots16 (sp + 0x5160#64) dq vecs]
  dsimp only [poly5160Slots, vec32SlotsFrom]
  simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceMod,
    BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd]
  sep_perm

@[expose] def invNttBEntryRegs (rb0 : MachineRegs) (sp : BitVec 64)
    (inVecs : Fin 32 → BitVec 128) (v1Any : BitVec 128) : MachineRegs :=
  { rb0 with
    sp := sp
    x8 := 44629#64
    simd := hwInvNttMidSimd inVecs v1Any }

@[expose] def invNttBExitRegs (rb0 rbS : MachineRegs) (sp : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp
    x8 := 64778#64
    fpsr := rbS.fpsr
    simd := rbS.simd }

@[expose] def invNttBEntryStack (sp : BitVec 64) (inVecs : Fin 32 → BitVec 128) : SepProp :=
  let s4 := hwStage4 (hwStage3 (Vec32.ofFn inVecs))
  scratchSlot (sp + 0x8e0#64) ∗
  ptsTo (sp + 0x8f0#64) .full (leBytes128 s4.v25) ∗
  ptsTo (sp + 0x910#64) .full (leBytes128 s4.v16) ∗
  ptsTo (sp + 0x920#64) .full (leBytes128 s4.v24) ∗
  ptsTo (sp + 0x940#64) .full (leBytes128 s4.v19) ∗
  ptsTo (sp + 0x5160#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨0, by decide⟩)) ∗
  ptsTo (sp + 0x5170#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨1, by decide⟩)) ∗
  ptsTo (sp + 0x5180#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨2, by decide⟩)) ∗
  ptsTo (sp + 0x5190#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨3, by decide⟩)) ∗
  ptsTo (sp + 0x51a0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨4, by decide⟩)) ∗
  ptsTo (sp + 0x51b0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨5, by decide⟩)) ∗
  ptsTo (sp + 0x51c0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨6, by decide⟩)) ∗
  ptsTo (sp + 0x51d0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨7, by decide⟩)) ∗
  ptsTo (sp + 0x51e0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨8, by decide⟩)) ∗
  ptsTo (sp + 0x51f0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨9, by decide⟩)) ∗
  ptsTo (sp + 0x5200#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨10, by decide⟩)) ∗
  ptsTo (sp + 0x5210#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨11, by decide⟩)) ∗
  ptsTo (sp + 0x5220#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨12, by decide⟩)) ∗
  ptsTo (sp + 0x5230#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨13, by decide⟩)) ∗
  ptsTo (sp + 0x5240#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨14, by decide⟩)) ∗
  ptsTo (sp + 0x5250#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨15, by decide⟩)) ∗
  ptsTo (sp + 0x5260#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨16, by decide⟩)) ∗
  ptsTo (sp + 0x5270#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨17, by decide⟩)) ∗
  ptsTo (sp + 0x5280#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨18, by decide⟩)) ∗
  ptsTo (sp + 0x5290#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨19, by decide⟩)) ∗
  ptsTo (sp + 0x52a0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨20, by decide⟩)) ∗
  ptsTo (sp + 0x52b0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨21, by decide⟩)) ∗
  ptsTo (sp + 0x52c0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨22, by decide⟩)) ∗
  ptsTo (sp + 0x52d0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨23, by decide⟩)) ∗
  ptsTo (sp + 0x52e0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨24, by decide⟩)) ∗
  ptsTo (sp + 0x52f0#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨25, by decide⟩)) ∗
  ptsTo (sp + 0x5300#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨26, by decide⟩)) ∗
  ptsTo (sp + 0x5310#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨27, by decide⟩)) ∗
  ptsTo (sp + 0x5320#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨28, by decide⟩)) ∗
  ptsTo (sp + 0x5330#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨29, by decide⟩)) ∗
  ptsTo (sp + 0x5340#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨30, by decide⟩)) ∗
  ptsTo (sp + 0x5350#64) .full (leBytes128 (hwInvNttMidPoly inVecs ⟨31, by decide⟩))

private def mid1Regs (rb0 rbS : MachineRegs) (sp : BitVec 64) (s5 : Vec32) : MachineRegs :=
  { rb0 with
    sp := sp
    x8 := 14745#64
    fpsr := rbS.fpsr
    simd := SimdRegs.mk
      (dup8x16 64019#16) (dup8x16 787#16) (simdAdd8h s5.v12 s5.v4) (simdAdd8h s5.v13 s5.v5)
      (simdSub8h s5.v15 s5.v7) (simdSqdmulh8h (simdAdd8h s5.v15 s5.v7) (dup8x16 20159#16)) (simdSqdmulh8h (simdMul8h (simdSub8h s5.v13 s5.v5) (dup8x16 787#16)) (dup8x16 3329#16)) (simdAdd8h s5.v14 s5.v6)
      rbS.simd.v8 rbS.simd.v9 rbS.simd.v10 rbS.simd.v11
      rbS.simd.v12 rbS.simd.v13 rbS.simd.v14 (dup8x16 3329#16)
      (simdAdd8h s5.v15 s5.v7) (simdSqdmulh8h (simdAdd8h s5.v14 s5.v6) (dup8x16 20159#16)) (dup8x16 62207#16) (simdSqdmulh8h (simdSub8h s5.v13 s5.v5) (dup8x16 64019#16))
      (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s5.v12 s5.v4) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s5.v13 s5.v5) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (simdSqdmulh8h (simdMul8h (simdSub8h s5.v12 s5.v4) (dup8x16 787#16)) (dup8x16 3329#16)) (simdSub8h s5.v14 s5.v6)
      s5.v25 s5.v24 s5.v21 (simdSshr8h (simdSqdmulh8h (simdSub8h s5.v12 s5.v4) (dup8x16 64019#16)) 1)
      rbS.simd.v28 (dup8x16 1024#16) (dup8x16 62207#16) (dup8x16 20159#16) }

private def mid1Stack (sp : BitVec 64) (s5 : Vec32) : SepProp :=
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
  scratchSlot (sp + 0x8f0#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x920#64) ∗
  scratchSlot (sp + 0x940#64) ∗
  ptsTo (sp + 0x5160#64) .full (leBytes128 (hwStage6 s5).v0) ∗
  ptsTo (sp + 0x5170#64) .full (leBytes128 (hwStage6 s5).v1) ∗
  ptsTo (sp + 0x5180#64) .full (leBytes128 (hwStage6 s5).v2) ∗
  ptsTo (sp + 0x5190#64) .full (leBytes128 (hwStage6 s5).v3) ∗
  scratchSlot (sp + 0x51a0#64) ∗
  scratchSlot (sp + 0x51b0#64) ∗
  scratchSlot (sp + 0x51c0#64) ∗
  scratchSlot (sp + 0x51d0#64) ∗
  ptsTo (sp + 0x51e0#64) .full (leBytes128 (hwStage6 s5).v8) ∗
  ptsTo (sp + 0x51f0#64) .full (leBytes128 (hwStage6 s5).v9) ∗
  ptsTo (sp + 0x5200#64) .full (leBytes128 (hwStage6 s5).v10) ∗
  ptsTo (sp + 0x5210#64) .full (leBytes128 (hwStage6 s5).v11) ∗
  scratchSlot (sp + 0x5220#64) ∗
  scratchSlot (sp + 0x5230#64) ∗
  scratchSlot (sp + 0x5240#64) ∗
  scratchSlot (sp + 0x5250#64) ∗
  ptsTo (sp + 0x5260#64) .full (leBytes128 s5.v16) ∗
  ptsTo (sp + 0x5270#64) .full (leBytes128 s5.v17) ∗
  ptsTo (sp + 0x5280#64) .full (leBytes128 s5.v18) ∗
  ptsTo (sp + 0x5290#64) .full (leBytes128 s5.v19) ∗
  ptsTo (sp + 0x52a0#64) .full (leBytes128 s5.v20) ∗
  scratchSlot (sp + 0x52b0#64) ∗
  ptsTo (sp + 0x52c0#64) .full (leBytes128 s5.v22) ∗
  ptsTo (sp + 0x52d0#64) .full (leBytes128 s5.v23) ∗
  scratchSlot (sp + 0x52e0#64) ∗
  scratchSlot (sp + 0x52f0#64) ∗
  ptsTo (sp + 0x5300#64) .full (leBytes128 s5.v26) ∗
  ptsTo (sp + 0x5310#64) .full (leBytes128 s5.v27) ∗
  ptsTo (sp + 0x5320#64) .full (leBytes128 s5.v28) ∗
  ptsTo (sp + 0x5330#64) .full (leBytes128 s5.v29) ∗
  ptsTo (sp + 0x5340#64) .full (leBytes128 s5.v30) ∗
  ptsTo (sp + 0x5350#64) .full (leBytes128 s5.v31)

private def mid2Regs (rb0 rbS : MachineRegs) (sp : BitVec 64) (s6 : Vec32) : MachineRegs :=
  let s7 := hwStage7 s6
  { rb0 with
    sp := sp
    x8 := 64778#64
    fpsr := rbS.fpsr
    simd := SimdRegs.mk
      (dup8x16 64778#16) (dup8x16 31498#16) (simdAdd8h s6.v26 s6.v10) (simdAdd8h s6.v27 s6.v11)
      (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s6.v24 s6.v8) (dup8x16 20159#16)) (dup8x16 1024#16)) 11) (simdAdd8h s6.v25 s6.v9) (simdAdd8h s6.v24 s6.v8) rbS.simd.v7
      rbS.simd.v8 rbS.simd.v9 rbS.simd.v10 rbS.simd.v11
      rbS.simd.v12 rbS.simd.v13 rbS.simd.v14 (dup8x16 3329#16)
      (simdSqdmulh8h (simdSub8h s6.v24 s6.v8) (dup8x16 64778#16)) (simdSqdmulh8h (simdSub8h s6.v25 s6.v9) (dup8x16 64778#16)) s7.v23 (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h s6.v25 s6.v9) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
      (simdSqdmulh8h (simdMul8h (simdSub8h s6.v24 s6.v8) (dup8x16 31498#16)) (dup8x16 3329#16)) (simdSqdmulh8h (simdMul8h (simdSub8h s6.v25 s6.v9) (dup8x16 31498#16)) (dup8x16 3329#16)) rbS.simd.v22 rbS.simd.v23
      s6.v10 s6.v11 s6.v27 s6.v26
      rbS.simd.v28 (dup8x16 1024#16) (dup8x16 62207#16) (dup8x16 20159#16) }

private def mid2Stack (sp : BitVec 64) (s6 s7 : Vec32) : SepProp :=
  ptsTo (sp + 0x5160#64) .full (leBytes128 s7.v0) ∗
  ptsTo (sp + 0x5170#64) .full (leBytes128 s7.v1) ∗
  ptsTo (sp + 0x5180#64) .full (leBytes128 s7.v2) ∗
  ptsTo (sp + 0x5190#64) .full (leBytes128 s7.v3) ∗
  ptsTo (sp + 0x51a0#64) .full (leBytes128 s7.v4) ∗
  ptsTo (sp + 0x51b0#64) .full (leBytes128 s7.v5) ∗
  ptsTo (sp + 0x51c0#64) .full (leBytes128 s7.v6) ∗
  ptsTo (sp + 0x51d0#64) .full (leBytes128 s7.v7) ∗
  scratchSlot (sp + 0x51e0#64) ∗
  scratchSlot (sp + 0x51f0#64) ∗
  scratchSlot (sp + 0x5200#64) ∗
  scratchSlot (sp + 0x5210#64) ∗
  ptsTo (sp + 0x5220#64) .full (leBytes128 s6.v12) ∗
  ptsTo (sp + 0x5230#64) .full (leBytes128 s6.v13) ∗
  ptsTo (sp + 0x5240#64) .full (leBytes128 s6.v14) ∗
  ptsTo (sp + 0x5250#64) .full (leBytes128 s6.v15) ∗
  ptsTo (sp + 0x5260#64) .full (leBytes128 s7.v16) ∗
  ptsTo (sp + 0x5270#64) .full (leBytes128 s7.v17) ∗
  ptsTo (sp + 0x5280#64) .full (leBytes128 s7.v18) ∗
  ptsTo (sp + 0x5290#64) .full (leBytes128 s7.v19) ∗
  ptsTo (sp + 0x52a0#64) .full (leBytes128 s7.v20) ∗
  ptsTo (sp + 0x52b0#64) .full (leBytes128 s7.v21) ∗
  ptsTo (sp + 0x52c0#64) .full (leBytes128 s7.v22) ∗
  scratchSlot (sp + 0x52d0#64) ∗
  scratchSlot (sp + 0x52e0#64) ∗
  scratchSlot (sp + 0x52f0#64) ∗
  scratchSlot (sp + 0x5300#64) ∗
  scratchSlot (sp + 0x5310#64) ∗
  ptsTo (sp + 0x5320#64) .full (leBytes128 s6.v28) ∗
  ptsTo (sp + 0x5330#64) .full (leBytes128 s6.v29) ∗
  ptsTo (sp + 0x5340#64) .full (leBytes128 s6.v30) ∗
  ptsTo (sp + 0x5350#64) .full (leBytes128 s6.v31)

private def exitPolyStack (sp : BitVec 64) (s8 : Vec32) : SepProp :=
  ptsTo (sp + 0x5160#64) .full (leBytes128 s8.v0) ∗
  ptsTo (sp + 0x5170#64) .full (leBytes128 s8.v1) ∗
  ptsTo (sp + 0x5180#64) .full (leBytes128 s8.v2) ∗
  ptsTo (sp + 0x5190#64) .full (leBytes128 s8.v3) ∗
  ptsTo (sp + 0x51a0#64) .full (leBytes128 s8.v4) ∗
  ptsTo (sp + 0x51b0#64) .full (leBytes128 s8.v5) ∗
  ptsTo (sp + 0x51c0#64) .full (leBytes128 s8.v6) ∗
  ptsTo (sp + 0x51d0#64) .full (leBytes128 s8.v7) ∗
  ptsTo (sp + 0x51e0#64) .full (leBytes128 s8.v8) ∗
  ptsTo (sp + 0x51f0#64) .full (leBytes128 s8.v9) ∗
  ptsTo (sp + 0x5200#64) .full (leBytes128 s8.v10) ∗
  ptsTo (sp + 0x5210#64) .full (leBytes128 s8.v11) ∗
  ptsTo (sp + 0x5220#64) .full (leBytes128 s8.v12) ∗
  ptsTo (sp + 0x5230#64) .full (leBytes128 s8.v13) ∗
  ptsTo (sp + 0x5240#64) .full (leBytes128 s8.v14) ∗
  ptsTo (sp + 0x5250#64) .full (leBytes128 s8.v15) ∗
  ptsTo (sp + 0x5260#64) .full (leBytes128 s8.v16) ∗
  ptsTo (sp + 0x5270#64) .full (leBytes128 s8.v17) ∗
  ptsTo (sp + 0x5280#64) .full (leBytes128 s8.v18) ∗
  ptsTo (sp + 0x5290#64) .full (leBytes128 s8.v19) ∗
  ptsTo (sp + 0x52a0#64) .full (leBytes128 s8.v20) ∗
  ptsTo (sp + 0x52b0#64) .full (leBytes128 s8.v21) ∗
  ptsTo (sp + 0x52c0#64) .full (leBytes128 s8.v22) ∗
  ptsTo (sp + 0x52d0#64) .full (leBytes128 s8.v23) ∗
  ptsTo (sp + 0x52e0#64) .full (leBytes128 s8.v24) ∗
  ptsTo (sp + 0x52f0#64) .full (leBytes128 s8.v25) ∗
  ptsTo (sp + 0x5300#64) .full (leBytes128 s8.v26) ∗
  ptsTo (sp + 0x5310#64) .full (leBytes128 s8.v27) ∗
  ptsTo (sp + 0x5320#64) .full (leBytes128 s8.v28) ∗
  ptsTo (sp + 0x5330#64) .full (leBytes128 s8.v29) ∗
  ptsTo (sp + 0x5340#64) .full (leBytes128 s8.v30) ∗
  ptsTo (sp + 0x5350#64) .full (leBytes128 s8.v31)

@[expose] def invNttBExitStack (sp : BitVec 64) (inVecs : Fin 32 → BitVec 128) : SepProp :=
  ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
  scratchSlot (sp + 0x8f0#64) ∗
  scratchSlot (sp + 0x910#64) ∗
  scratchSlot (sp + 0x920#64) ∗
  scratchSlot (sp + 0x940#64) ∗
  poly5160Slots sp .full (hwInvNttTailVecs inVecs)

theorem invNttBExitStack_to_ptsTo (sp : BitVec 64) (inVecs : Fin 32 → BitVec 128) :
    invNttBExitStack sp inVecs ⊢
      ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
      scratchSlot (sp + 0x8f0#64) ∗
      scratchSlot (sp + 0x910#64) ∗
      scratchSlot (sp + 0x920#64) ∗
      scratchSlot (sp + 0x940#64) ∗
      ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwInvNttTailVecs inVecs)) := by
  unfold invNttBExitStack
  exact Carbon.sepConj_mono (Entails.refl _)
    (Carbon.sepConj_mono (Entails.refl _)
      (Carbon.sepConj_mono (Entails.refl _)
        (Carbon.sepConj_mono (Entails.refl _)
          (Carbon.sepConj_mono (Entails.refl _)
            (ptsTo_of_poly5160Slots sp .full (hwInvNttTailVecs inVecs))))))

private theorem step_seg1 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} (inVecs : Fin 32 → BitVec 128) (v1Any : BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS1 : MachineRegs,
      let s5 := hwStage5 (hwStage4 (hwStage3 (Vec32.ofFn inVecs)))
      Reaches onExit (plSub.atomAddr invNttBSubAtom.id + 0x04a0#64)
        (CodeAtomLoaded invNttBSubAtom plSub ∗
          regsOwn (mid1Regs rb0 rbS1 sp s5) ∗
          mid1Stack sp s5 ∗ R) post) :
    Reaches onExit (plSub.atomAddr invNttBSubAtom.id)
      (CodeAtomLoaded invNttBSubAtom plSub ∗
        regsOwn (invNttBEntryRegs rb0 sp inVecs v1Any) ∗
        invNttBEntryStack sp inVecs ∗ R) post := by
  unfold invNttBEntryStack
  dsimp only [hwInvNttMidPoly, Vec32.get, Nat.reduceLT, ↓reduceIte]
  keccak_open_scratches
  unfold invNttBEntryRegs hwInvNttMidSimd
  dsimp only
  generalize hs3 : hwStage3 (Vec32.ofFn inVecs) = s3
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x04a0
  keccak_match_state mid1Stack (fun rbS1 =>
    CodeAtomLoaded invNttBSubAtom plSub ∗
      regsOwn (mid1Regs rb0 rbS1 sp (hwStage5 (hwStage4 s3))) ∗
      mid1Stack sp (hwStage5 (hwStage4 s3)) ∗ R)
  rotate_right 1
  · subst hs3; exact hNext _
  all_goals rfl

private theorem step_seg2 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 rbS1 : MachineRegs) {sp : BitVec 64} (s5 : Vec32)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS2 : MachineRegs,
      Reaches onExit (plSub.atomAddr invNttBSubAtom.id + 0x09a0#64)
        (CodeAtomLoaded invNttBSubAtom plSub ∗
          regsOwn (mid2Regs rb0 rbS2 sp (hwStage6 s5)) ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          scratchSlot (sp + 0x8f0#64) ∗
          scratchSlot (sp + 0x910#64) ∗
          scratchSlot (sp + 0x920#64) ∗
          scratchSlot (sp + 0x940#64) ∗
          mid2Stack sp (hwStage6 s5) (hwStage7 (hwStage6 s5)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr invNttBSubAtom.id + 0x04a0#64)
      (CodeAtomLoaded invNttBSubAtom plSub ∗
        regsOwn (mid1Regs rb0 rbS1 sp s5) ∗
        mid1Stack sp s5 ∗ R) post := by
  unfold mid1Stack
  keccak_open_scratches
  unfold mid1Regs
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x09a0
  keccak_match_state mid2Stack (fun rbS2 =>
    CodeAtomLoaded invNttBSubAtom plSub ∗
      regsOwn (mid2Regs rb0 rbS2 sp (hwStage6 s5)) ∗
      ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
      scratchSlot (sp + 0x8f0#64) ∗
      scratchSlot (sp + 0x910#64) ∗
      scratchSlot (sp + 0x920#64) ∗
      scratchSlot (sp + 0x940#64) ∗
      mid2Stack sp (hwStage6 s5) (hwStage7 (hwStage6 s5)) ∗ R)
  rotate_right 1
  · exact hNext _
  all_goals rfl

private theorem step_seg3 {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 rbS2 : MachineRegs) {sp : BitVec 64} (s6 : Vec32)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS3 : MachineRegs,
      Reaches onExit (plSub.atomAddr invNttBSubAtom.id + 0x0e40#64)
        (CodeAtomLoaded invNttBSubAtom plSub ∗
          regsOwn (invNttBExitRegs rb0 rbS3 sp) ∗
          exitPolyStack sp (hwStage8Barrett (hwStage7 s6)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr invNttBSubAtom.id + 0x09a0#64)
      (CodeAtomLoaded invNttBSubAtom plSub ∗
        regsOwn (mid2Regs rb0 rbS2 sp s6) ∗
        mid2Stack sp s6 (hwStage7 s6) ∗ R) post := by
  unfold mid2Stack
  keccak_open_scratches
  unfold mid2Regs
  dsimp only
  ntt768_chunk_steps (chunk := 64, latch := auto) to 0x0e40
  keccak_match_state exitPolyStack (fun rbS3 =>
    CodeAtomLoaded invNttBSubAtom plSub ∗
      regsOwn (invNttBExitRegs rb0 rbS3 sp) ∗
      exitPolyStack sp (hwStage8Barrett (hwStage7 s6)) ∗ R)
  rotate_right 1
  · exact hNext _
  all_goals rfl

private theorem step_invNttB_sub {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} (inVecs : Fin 32 → BitVec 128) (v1Any : BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr invNttBSubAtom.id + 0x0e40#64)
        (CodeAtomLoaded invNttBSubAtom plSub ∗
          (regsOwn (invNttBExitRegs rb0 rbS' sp) ∗
            invNttBExitStack sp inVecs) ∗ R) post) :
    Reaches onExit (plSub.atomAddr invNttBSubAtom.id)
      (CodeAtomLoaded invNttBSubAtom plSub ∗
        (regsOwn (invNttBEntryRegs rb0 sp inVecs v1Any) ∗
          invNttBEntryStack sp inVecs) ∗ R) post := by
  rw [Carbon.sepConj_assoc (regsOwn _)]
  refine step_seg1 rb0 inVecs v1Any hsp fun rbS1 => ?_
  dsimp only
  refine step_seg2 rb0 rbS1 (hwStage5 (hwStage4 (hwStage3 (Vec32.ofFn inVecs)))) hsp fun rbS2 => ?_
  let s6 := hwStage6 (hwStage5 (hwStage4 (hwStage3 (Vec32.ofFn inVecs))))
  have hfr :
      (CodeAtomLoaded invNttBSubAtom plSub ∗
        regsOwn (mid2Regs rb0 rbS2 sp s6) ∗
        ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
        scratchSlot (sp + 0x8f0#64) ∗
        scratchSlot (sp + 0x910#64) ∗
        scratchSlot (sp + 0x920#64) ∗
        scratchSlot (sp + 0x940#64) ∗
        mid2Stack sp s6 (hwStage7 s6) ∗ R) ⊢
      (CodeAtomLoaded invNttBSubAtom plSub ∗
        regsOwn (mid2Regs rb0 rbS2 sp s6) ∗
        mid2Stack sp s6 (hwStage7 s6) ∗
        (ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          scratchSlot (sp + 0x8f0#64) ∗
          scratchSlot (sp + 0x910#64) ∗
          scratchSlot (sp + 0x920#64) ∗
          scratchSlot (sp + 0x940#64) ∗ R)) := by sep_perm
  refine Reaches.mono_pre hfr (step_seg3 rb0 rbS2 s6 hsp fun rbS3 => ?_)
  have hex : exitPolyStack sp (hwStage8Barrett (hwStage7 s6)) =
      poly5160Slots sp .full (hwInvNttTailVecs inVecs) := rfl
  rw [hex]
  refine Reaches.mono_pre ?_ (hNext rbS3)
  unfold invNttBExitStack
  sep_perm

/-- Shared tail contract instantiated at `InvNTT(w)` (`+0x29a4` -> `+0x37e4`). -/
theorem step_invNttB_w {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} (inVecs : Fin 32 → BitVec 128) (v1Any : BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x37e4#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          regsOwn (invNttBExitRegs rb0 rbS' sp) ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          scratchSlot (sp + 0x8f0#64) ∗
          scratchSlot (sp + 0x910#64) ∗
          scratchSlot (sp + 0x920#64) ∗
          scratchSlot (sp + 0x940#64) ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwInvNttTailVecs inVecs)) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x29a4#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn (invNttBEntryRegs rb0 sp inVecs v1Any) ∗
        invNttBEntryStack sp inVecs ∗ R) post := by
  rw [← Carbon.sepConj_assoc (regsOwn _)]
  refine step_subAtom_lift_regs
    (codeAtomLoaded_subslice_noRelocs (len := 0x0e40) rfl (by decide) (by decide) (by decide)
      (by rw [parent_len]; omega) (by decide))
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_invNttB_sub rb0 inVecs v1Any hsp hDone)
    fun rbS' => ?_
  refine Reaches.mono_pre ?_ (hNext rbS')
  refine Entails.trans
    (Carbon.sepConj_mono (Entails.refl _)
      (Carbon.sepConj_mono
        (Carbon.sepConj_mono (Entails.refl _) (invNttBExitStack_to_ptsTo sp inVecs))
        (Entails.refl _))) ?_
  sep_perm

/-- Shared tail contract instantiated at `InvNTT(v')` (`+0xccb8` -> `+0xdaf8`). -/
theorem step_invNttB_v {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} (inVecs : Fin 32 → BitVec 128) (v1Any : BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : sp.toNat % 16 = 0)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xdaf8#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          regsOwn (invNttBExitRegs rb0 rbS' sp) ∗
          ptsTo (sp + 0x8e0#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          scratchSlot (sp + 0x8f0#64) ∗
          scratchSlot (sp + 0x910#64) ∗
          scratchSlot (sp + 0x920#64) ∗
          scratchSlot (sp + 0x940#64) ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwInvNttTailVecs inVecs)) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xccb8#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        regsOwn (invNttBEntryRegs rb0 sp inVecs v1Any) ∗
        invNttBEntryStack sp inVecs ∗ R) post := by
  rw [← Carbon.sepConj_assoc (regsOwn _)]
  refine step_subAtom_lift_regs
    (codeAtomLoaded_subslice_noRelocs (len := 0x0e40) rfl (by decide) (by decide) (by decide)
      (by rw [parent_len]; omega) (by decide))
    (by rw [BitVec.add_assoc]; rfl)
    (fun R' hDone => step_invNttB_sub rb0 inVecs v1Any hsp hDone)
    fun rbS' => ?_
  refine Reaches.mono_pre ?_ (hNext rbS')
  refine Entails.trans
    (Carbon.sepConj_mono (Entails.refl _)
      (Carbon.sepConj_mono
        (Carbon.sepConj_mono (Entails.refl _) (invNttBExitStack_to_ptsTo sp inVecs))
        (Entails.refl _))) ?_
  sep_perm

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB
