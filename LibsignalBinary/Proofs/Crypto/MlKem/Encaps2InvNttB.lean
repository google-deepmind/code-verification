/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttA
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB1
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB2
meta import GeneratedLean.CryptoAtoms

/-!
# Phase `P8` Assembly (`+0x1078 .. +0x28c4`) & Combined `P0..P8` (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB`)

Composes `step_p8a1..step_p8d2` across the 1,554 straight-line NEON butterfly instructions
(`+0x1078..+0x28c0`) and steps `+0x28c0: bl memcpy`, establishing `ptsTo (sp + 0xd70#64) .full
(poly16ToBytes (neonInvNttMontgomery16 dot))` at `+0x28c4` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 262144

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon.Pure (leBytes128_length)
open Carbon (AbiCallOk Dfrac SepProp SepPersistent Entails MachineRegs Reaches
  ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add
  regsOwn StackBelow sepConj_mono sepConj_mono_left)
open Carbon.ObjLink (LinkPlacement CodeAtom CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open CryptoGames.MLKEM (
  Poly16 byteDecodeRaw bytesToPoly16 decodeAndDecompress
  neonPolyNttMul16 neonInvNttStage16 neonInvNttMontgomery16
)
open LibsignalBinary.Generated.Crypto (
  cst16_off3b70Atom cst16_off3b80Atom cst16_off3b90Atom cst16_off3ba0Atom
  lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdSqdmulh8h simdSshr8h
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2SimdBase (shiftPl)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  pairSlots pairSlots_congr pairSlots_eq_ptsTo poly16ToBytes poly16ToBytes_length
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom bind_regs2 drop_pers calleeSaveFrame with_subAtom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop (polyPairFn)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttA (step_encaps2_p0_p7)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  polyVec128_eq_st0 st0 st1 st2 st3 stOut stOut_eq_inv_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB1 (
  segP8a segP8b subslice_p8a subslice_p8b step_p8a1 step_p8a2 step_p8b1 step_p8b2
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB2 (
  segP8c segP8d segP8d2 subslice_p8c subslice_p8d subslice_p8d2 step_p8c1 step_p8c2 step_p8d1 step_p8d2
)

attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
attribute [local irreducible] CodeAtomLoaded RODataAtomLoaded StackBelow calleeSaveFrame

private theorem drop_code {a : CodeAtom} {pl : LinkPlacement} {Q : SepProp} :
    CodeAtomLoaded a pl ∗ Q ⊢ Q := drop_pers

private theorem with_codeAtom {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P : SepProp} [SepPersistent ctx] {pc : BitVec 64} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hhas_ctx : P ⊢ ctx ∗ P := by sep_cancel)
    (hk : Reaches onExit pc (CodeAtomLoaded encaps2Atom pl ∗ P) post) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (Entails.trans hhas_ctx (sepConj_mono_left P hcode)) hk

/-! ## 1. Slot Unfolding/Folding & Combined `P0..P8` (`+0x0000 .. +0x28c4`) -/

private theorem pairSlots16_to_st0 (sp : BitVec 64) (p : Poly16) :
    pairSlots 16 (sp + 0xb70#64) (polyPairFn p) =
      (ptsTo (sp + 0xb70#64) .full (leBytes128 (st0 p 0)) ∗
       ptsTo (sp + 0xb80#64) .full (leBytes128 (st0 p 1)) ∗
       ptsTo (sp + 0xb90#64) .full (leBytes128 (st0 p 2)) ∗
       ptsTo (sp + 0xba0#64) .full (leBytes128 (st0 p 3)) ∗
       ptsTo (sp + 0xbb0#64) .full (leBytes128 (st0 p 4)) ∗
       ptsTo (sp + 0xbc0#64) .full (leBytes128 (st0 p 5)) ∗
       ptsTo (sp + 0xbd0#64) .full (leBytes128 (st0 p 6)) ∗
       ptsTo (sp + 0xbe0#64) .full (leBytes128 (st0 p 7)) ∗
       ptsTo (sp + 0xbf0#64) .full (leBytes128 (st0 p 8)) ∗
       ptsTo (sp + 0xc00#64) .full (leBytes128 (st0 p 9)) ∗
       ptsTo (sp + 0xc10#64) .full (leBytes128 (st0 p 10)) ∗
       ptsTo (sp + 0xc20#64) .full (leBytes128 (st0 p 11)) ∗
       ptsTo (sp + 0xc30#64) .full (leBytes128 (st0 p 12)) ∗
       ptsTo (sp + 0xc40#64) .full (leBytes128 (st0 p 13)) ∗
       ptsTo (sp + 0xc50#64) .full (leBytes128 (st0 p 14)) ∗
       ptsTo (sp + 0xc60#64) .full (leBytes128 (st0 p 15)) ∗
       ptsTo (sp + 0xc70#64) .full (leBytes128 (st0 p 16)) ∗
       ptsTo (sp + 0xc80#64) .full (leBytes128 (st0 p 17)) ∗
       ptsTo (sp + 0xc90#64) .full (leBytes128 (st0 p 18)) ∗
       ptsTo (sp + 0xca0#64) .full (leBytes128 (st0 p 19)) ∗
       ptsTo (sp + 0xcb0#64) .full (leBytes128 (st0 p 20)) ∗
       ptsTo (sp + 0xcc0#64) .full (leBytes128 (st0 p 21)) ∗
       ptsTo (sp + 0xcd0#64) .full (leBytes128 (st0 p 22)) ∗
       ptsTo (sp + 0xce0#64) .full (leBytes128 (st0 p 23)) ∗
       ptsTo (sp + 0xcf0#64) .full (leBytes128 (st0 p 24)) ∗
       ptsTo (sp + 0xd00#64) .full (leBytes128 (st0 p 25)) ∗
       ptsTo (sp + 0xd10#64) .full (leBytes128 (st0 p 26)) ∗
       ptsTo (sp + 0xd20#64) .full (leBytes128 (st0 p 27)) ∗
       ptsTo (sp + 0xd30#64) .full (leBytes128 (st0 p 28)) ∗
       ptsTo (sp + 0xd40#64) .full (leBytes128 (st0 p 29)) ∗
       ptsTo (sp + 0xd50#64) .full (leBytes128 (st0 p 30)) ∗
       ptsTo (sp + 0xd60#64) .full (leBytes128 (st0 p 31))) := by
  have hcongr : pairSlots 16 (sp + 0xb70#64) (polyPairFn p) =
      pairSlots 16 (sp + 0xb70#64) (fun c => (st0 p (2 * c), st0 p (2 * c + 1))) := by
    refine pairSlots_congr 16 _ fun c hc => Prod.ext ?_ ?_
    · dsimp only [polyPairFn]; rw [← polyVec128_eq_st0 p (2 * c) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
    · dsimp only [polyPairFn]; rw [← polyVec128_eq_st0 p (2 * c + 1) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
  rw [hcongr]
  dsimp only [pairSlots]
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, Carbon.sepConj_emp]
  rfl

private theorem stOut_slots_to_ptsTo (sp : BitVec 64) {dot : Poly16} (hdot : dot.size = 256)
    (hva : (sp + 0xb70#64).toNat + 512 ≤ 2 ^ 64) :
    let s1 := (neonInvNttStage16 2 127 true dot).1
    let s2 := (neonInvNttStage16 4 63 false s1).1
    (ptsTo (sp + 0xb70#64) .full (leBytes128 (stOut s2 0)) ∗
     ptsTo (sp + 0xb80#64) .full (leBytes128 (stOut s2 1)) ∗
     ptsTo (sp + 0xb90#64) .full (leBytes128 (stOut s2 2)) ∗
     ptsTo (sp + 0xba0#64) .full (leBytes128 (stOut s2 3)) ∗
     ptsTo (sp + 0xbb0#64) .full (leBytes128 (stOut s2 4)) ∗
     ptsTo (sp + 0xbc0#64) .full (leBytes128 (stOut s2 5)) ∗
     ptsTo (sp + 0xbd0#64) .full (leBytes128 (stOut s2 6)) ∗
     ptsTo (sp + 0xbe0#64) .full (leBytes128 (stOut s2 7)) ∗
     ptsTo (sp + 0xbf0#64) .full (leBytes128 (stOut s2 8)) ∗
     ptsTo (sp + 0xc00#64) .full (leBytes128 (stOut s2 9)) ∗
     ptsTo (sp + 0xc10#64) .full (leBytes128 (stOut s2 10)) ∗
     ptsTo (sp + 0xc20#64) .full (leBytes128 (stOut s2 11)) ∗
     ptsTo (sp + 0xc30#64) .full (leBytes128 (stOut s2 12)) ∗
     ptsTo (sp + 0xc40#64) .full (leBytes128 (stOut s2 13)) ∗
     ptsTo (sp + 0xc50#64) .full (leBytes128 (stOut s2 14)) ∗
     ptsTo (sp + 0xc60#64) .full (leBytes128 (stOut s2 15)) ∗
     ptsTo (sp + 0xc70#64) .full (leBytes128 (stOut s2 16)) ∗
     ptsTo (sp + 0xc80#64) .full (leBytes128 (stOut s2 17)) ∗
     ptsTo (sp + 0xc90#64) .full (leBytes128 (stOut s2 18)) ∗
     ptsTo (sp + 0xca0#64) .full (leBytes128 (stOut s2 19)) ∗
     ptsTo (sp + 0xcb0#64) .full (leBytes128 (stOut s2 20)) ∗
     ptsTo (sp + 0xcc0#64) .full (leBytes128 (stOut s2 21)) ∗
     ptsTo (sp + 0xcd0#64) .full (leBytes128 (stOut s2 22)) ∗
     ptsTo (sp + 0xce0#64) .full (leBytes128 (stOut s2 23)) ∗
     ptsTo (sp + 0xcf0#64) .full (leBytes128 (stOut s2 24)) ∗
     ptsTo (sp + 0xd00#64) .full (leBytes128 (stOut s2 25)) ∗
     ptsTo (sp + 0xd10#64) .full (leBytes128 (stOut s2 26)) ∗
     ptsTo (sp + 0xd20#64) .full (leBytes128 (stOut s2 27)) ∗
     ptsTo (sp + 0xd30#64) .full (leBytes128 (stOut s2 28)) ∗
     ptsTo (sp + 0xd40#64) .full (leBytes128 (stOut s2 29)) ∗
     ptsTo (sp + 0xd50#64) .full (leBytes128 (stOut s2 30)) ∗
     ptsTo (sp + 0xd60#64) .full (leBytes128 (stOut s2 31))) =
    ptsTo (sp + 0xb70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) := by
  intro s1 s2
  have hpoly : poly16ToBytes (neonInvNttMontgomery16 dot) =
      Encaps2Defs.pairSlotsBytes 16 (polyPairFn (neonInvNttMontgomery16 dot)) := rfl
  rw [hpoly, ← pairSlots_eq_ptsTo 16 (sp + 0xb70#64) (polyPairFn (neonInvNttMontgomery16 dot)) hva]
  have hcongr : pairSlots 16 (sp + 0xb70#64) (polyPairFn (neonInvNttMontgomery16 dot)) =
      pairSlots 16 (sp + 0xb70#64) (fun c => (stOut s2 (2 * c), stOut s2 (2 * c + 1))) := by
    refine pairSlots_congr 16 _ fun c hc => Prod.ext ?_ ?_
    · dsimp only [polyPairFn]; rw [stOut_eq_inv_polyVec128 hdot (2 * c) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
    · dsimp only [polyPairFn]; rw [stOut_eq_inv_polyVec128 hdot (2 * c + 1) (by omega)]
      congr 1; ext; exact Nat.mod_eq_of_lt (by omega)
  rw [hcongr]
  dsimp only [pairSlots]
  simp only [Nat.zero_add, Nat.reduceAdd, Nat.reduceMul, BitVec.add_assoc, Carbon.sepConj_emp]
  rfl

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p8_cd {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16} {rb : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hx8 : rb.x8 = 44629#64)
    (hv0 : rb.simd.v0 = st2 p 16) (hv2 : rb.simd.v2 = dup8x16 1024#16)
    (hv3 : rb.simd.v3 = st2 p 17) (hv4 : rb.simd.v4 = st2 p 20)
    (hv5 : rb.simd.v5 = dup8x16 20159#16) (hv6 : rb.simd.v6 = st2 p 18)
    (hv7 : rb.simd.v7 = st2 p 22) (hv9 : rb.simd.v9 = st2 p 15)
    (hv10 : rb.simd.v10 = dup8x16 65365#16)
    (hv11 : rb.simd.v11 = simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 13) (st2 p 9)) (dup8x16 28191#16)) (dup8x16 3329#16))
    (hv12 : rb.simd.v12 = simdSub8h (st1 p 31) (st1 p 29))
    (hv13 : rb.simd.v13 = st2 p 10) (hv14 : rb.simd.v14 = st2 p 14)
    (hv15 : rb.simd.v15 = dup8x16 3329#16) (hv16 : rb.simd.v16 = st2 p 21)
    (hv17 : rb.simd.v17 = st2 p 27) (hv18 : rb.simd.v18 = st2 p 26)
    (hv19 : rb.simd.v19 = st2 p 23) (hv20 : rb.simd.v20 = st2 p 28)
    (hv21 : rb.simd.v21 = simdAdd8h (st1 p 31) (st1 p 29))
    (hv22 : rb.simd.v22 = st2 p 11) (hv23 : rb.simd.v23 = st3 p 9)
    (hv24 : rb.simd.v24 = simdAdd8h (st2 p 14) (st2 p 10))
    (hv25 : rb.simd.v25 = st3 p 8)
    (hv26 : rb.simd.v26 = simdSshr8h (simdSqdmulh8h (simdSub8h (st2 p 12) (st2 p 8)) (dup8x16 287#16)) 1)
    (hv27 : rb.simd.v27 = dup8x16 28191#16) (hv28 : rb.simd.v28 = dup8x16 287#16)
    (hv29 : rb.simd.v29 = simdSub8h (st1 p 30) (st1 p 28))
    (hv30 : rb.simd.v30 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 12) (st2 p 8)) (dup8x16 28191#16)) (dup8x16 3329#16)) 1)
    (hv31 : rb.simd.v31 = simdSshr8h (simdSqdmulh8h (simdSub8h (st2 p 13) (st2 p 9)) (dup8x16 287#16)) 1)
    (hcont : ∀ rbd : MachineRegs,
      rbd.sp = sp → rbd.x0 = rb.x0 → rbd.x1 = rb.x1 → rbd.x2 = rb.x2 →
      rbd.x20 = rb.x20 → rbd.x19 = rb.x19 →
      rbd.x24 = rb.x24 ∧ rbd.x25 = rb.x25 ∧ rbd.x26 = rb.x26 ∧ rbd.x27 = rb.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x28c0#64)
        (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rbd ∗
          ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsTo (sp + 0x70#64) .full (leBytes128 (st2 p 25)) ∗
          ptsTo (sp + 0xa0#64) .full (leBytes128 (st2 p 24)) ∗
          ptsTo (sp + 0xc0#64) .full (leBytes128 (st2 p 19)) ∗
          ptsTo (sp + 0xb70#64) .full (leBytes128 (stOut p 0)) ∗
          ptsTo (sp + 0xb80#64) .full (leBytes128 (stOut p 1)) ∗
          ptsTo (sp + 0xb90#64) .full (leBytes128 (stOut p 2)) ∗
          ptsTo (sp + 0xba0#64) .full (leBytes128 (stOut p 3)) ∗
          ptsTo (sp + 0xbb0#64) .full (leBytes128 (stOut p 4)) ∗
          ptsTo (sp + 0xbc0#64) .full (leBytes128 (stOut p 5)) ∗
          ptsTo (sp + 0xbd0#64) .full (leBytes128 (stOut p 6)) ∗
          ptsTo (sp + 0xbe0#64) .full (leBytes128 (stOut p 7)) ∗
          ptsTo (sp + 0xbf0#64) .full (leBytes128 (stOut p 8)) ∗
          ptsTo (sp + 0xc00#64) .full (leBytes128 (stOut p 9)) ∗
          ptsTo (sp + 0xc10#64) .full (leBytes128 (stOut p 10)) ∗
          ptsTo (sp + 0xc20#64) .full (leBytes128 (stOut p 11)) ∗
          ptsTo (sp + 0xc30#64) .full (leBytes128 (stOut p 12)) ∗
          ptsTo (sp + 0xc40#64) .full (leBytes128 (stOut p 13)) ∗
          ptsTo (sp + 0xc50#64) .full (leBytes128 (stOut p 14)) ∗
          ptsTo (sp + 0xc60#64) .full (leBytes128 (stOut p 15)) ∗
          ptsTo (sp + 0xc70#64) .full (leBytes128 (stOut p 16)) ∗
          ptsTo (sp + 0xc80#64) .full (leBytes128 (stOut p 17)) ∗
          ptsTo (sp + 0xc90#64) .full (leBytes128 (stOut p 18)) ∗
          ptsTo (sp + 0xca0#64) .full (leBytes128 (stOut p 19)) ∗
          ptsTo (sp + 0xcb0#64) .full (leBytes128 (stOut p 20)) ∗
          ptsTo (sp + 0xcc0#64) .full (leBytes128 (stOut p 21)) ∗
          ptsTo (sp + 0xcd0#64) .full (leBytes128 (stOut p 22)) ∗
          ptsTo (sp + 0xce0#64) .full (leBytes128 (stOut p 23)) ∗
          ptsTo (sp + 0xcf0#64) .full (leBytes128 (stOut p 24)) ∗
          ptsTo (sp + 0xd00#64) .full (leBytes128 (stOut p 25)) ∗
          ptsTo (sp + 0xd10#64) .full (leBytes128 (stOut p 26)) ∗
          ptsTo (sp + 0xd20#64) .full (leBytes128 (stOut p 27)) ∗
          ptsTo (sp + 0xd30#64) .full (leBytes128 (stOut p 28)) ∗
          ptsTo (sp + 0xd40#64) .full (leBytes128 (stOut p 29)) ∗
          ptsTo (sp + 0xd50#64) .full (leBytes128 (stOut p 30)) ∗
          ptsTo (sp + 0xd60#64) .full (leBytes128 (stOut p 31)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x1aa0#64)
      (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rb ∗
        ptsToUninit (sp + 0x60#64) 16 ∗
        ptsTo (sp + 0x70#64) .full (leBytes128 (st2 p 25)) ∗
        ptsTo (sp + 0xa0#64) .full (leBytes128 (st2 p 24)) ∗
        ptsTo (sp + 0xc0#64) .full (leBytes128 (st2 p 19)) ∗
        ptsTo (sp + 0xb70#64) .full (leBytes128 (st3 p 0)) ∗
        ptsTo (sp + 0xb80#64) .full (leBytes128 (st3 p 1)) ∗
        ptsTo (sp + 0xb90#64) .full (leBytes128 (st3 p 2)) ∗
        ptsTo (sp + 0xba0#64) .full (leBytes128 (st3 p 3)) ∗
        ptsTo (sp + 0xbb0#64) .full (leBytes128 (st3 p 4)) ∗
        ptsTo (sp + 0xbc0#64) .full (leBytes128 (st3 p 5)) ∗
        ptsTo (sp + 0xbd0#64) .full (leBytes128 (st3 p 6)) ∗
        ptsTo (sp + 0xbe0#64) .full (leBytes128 (st3 p 7)) ∗
        ptsTo (sp + 0xbf0#64) .full (leBytes128 (st2 p 8)) ∗
        ptsTo (sp + 0xc00#64) .full (leBytes128 (st2 p 9)) ∗
        ptsTo (sp + 0xc10#64) .full (leBytes128 (st2 p 10)) ∗
        ptsTo (sp + 0xc20#64) .full (leBytes128 (st2 p 11)) ∗
        ptsTo (sp + 0xc30#64) .full (leBytes128 (st2 p 12)) ∗
        ptsTo (sp + 0xc40#64) .full (leBytes128 (st2 p 13)) ∗
        ptsTo (sp + 0xc50#64) .full (leBytes128 (st2 p 14)) ∗
        ptsTo (sp + 0xc60#64) .full (leBytes128 (st2 p 15)) ∗
        ptsTo (sp + 0xc70#64) .full (leBytes128 (st1 p 16)) ∗
        ptsTo (sp + 0xc80#64) .full (leBytes128 (st1 p 17)) ∗
        ptsTo (sp + 0xc90#64) .full (leBytes128 (st1 p 18)) ∗
        ptsTo (sp + 0xca0#64) .full (leBytes128 (st1 p 19)) ∗
        ptsTo (sp + 0xcb0#64) .full (leBytes128 (st1 p 20)) ∗
        ptsTo (sp + 0xcc0#64) .full (leBytes128 (st1 p 21)) ∗
        ptsTo (sp + 0xcd0#64) .full (leBytes128 (st1 p 22)) ∗
        ptsTo (sp + 0xce0#64) .full (leBytes128 (st1 p 23)) ∗
        ptsTo (sp + 0xcf0#64) .full (leBytes128 (st1 p 24)) ∗
        ptsTo (sp + 0xd00#64) .full (leBytes128 (st1 p 25)) ∗
        ptsTo (sp + 0xd10#64) .full (leBytes128 (st1 p 26)) ∗
        ptsTo (sp + 0xd20#64) .full (leBytes128 (st1 p 27)) ∗
        ptsTo (sp + 0xd30#64) .full (leBytes128 (st1 p 28)) ∗
        ptsTo (sp + 0xd40#64) .full (leBytes128 (st1 p 29)) ∗
        ptsTo (sp + 0xd50#64) .full (leBytes128 (st1 p 30)) ∗
        ptsTo (sp + 0xd60#64) .full (leBytes128 (st1 p 31)) ∗ R) post := by
  have hcode0 : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded encaps2Atom pl := Entails.rfl
  refine with_subAtom hcode0 (subslice_p8c pl) (hstep := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p8c1 (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1aa0#64)) (p := p) (rb := rb)
      hsp hsp_al hx8 hv0 hv2 hv3 hv4 hv5 hv6 hv7 hv9 hv10 hv11 hv12 hv13 hv14 hv15 hv16 hv17 hv18
      hv19 hv20 hv21 hv22 hv23 hv24 hv25 hv26 hv27 hv28 hv29 hv30 hv31
      fun rbc1 hspc1 hx0_c1 hx1_c1 hx2_c1 hx20_c1 hx19_c1 hx24_c1 hx8_c1 hv0_c1 hv1_c1 hv2_c1 hv3_c1 hv5_c1 hv6_c1 hv7_c1 hv15_c1 hv16_c1 hv17_c1 hv18_c1 hv19_c1 hv20_c1 hv21_c1 hv22_c1 hv23_c1 hv25_c1 hv27_c1 hv28_c1 hv30_c1 hv31_c1 => ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p8c2 (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1aa0#64)) (p := p) (rb := rbc1)
      hspc1 hsp_al hx8_c1 hv0_c1 hv1_c1 hv2_c1 hv3_c1 hv5_c1 hv6_c1 hv7_c1 hv15_c1 hv16_c1 hv17_c1 hv18_c1 hv19_c1 hv20_c1 hv21_c1 hv22_c1 hv23_c1 hv25_c1 hv27_c1 hv28_c1 hv30_c1 hv31_c1
      fun rbc hspc hx0_c hx1_c hx2_c hx20_c hx19_c hx24_c hx8_c hv0_c hv1_c hv2_c hv4_c hv5_c hv6_c hv7_c hv15_c hv17_c hv18_c hv19_c hv20_c hv21_c hv22_c hv23_c hv24_c hv25_c hv26_c hv27_c hv29_c hv30_c hv31_c => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1aa0#64)).atomAddr segP8c.id + 0x0660#64 =
      pl.atomAddr encaps2Atom.id + 0x2100#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_code ?_
  refine with_subAtom hcode0 (subslice_p8d pl) (hstep := ?_)
  refine step_p8d1 (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x2100#64)) (p := p) (rb := rbc)
    hspc hsp_al hx8_c hv0_c hv1_c hv2_c hv4_c hv5_c hv6_c hv7_c hv15_c hv17_c hv18_c hv19_c hv20_c hv21_c hv22_c hv23_c hv24_c hv25_c hv26_c hv27_c hv29_c hv30_c hv31_c
    fun rbd1 hspd1 hx0_d1 hx1_d1 hx2_d1 hx20_d1 hx19_d1 hx24_d1 hv0_d1 hv1_d1 hv4_d1 hv5_d1 hv6_d1 hv7_d1 hv15_d1 hv16_d1 hv17_d1 hv18_d1 hv19_d1 hv20_d1 hv21_d1 hv22_d1 hv23_d1 hv24_d1 hv25_d1 hv26_d1 hv27_d1 hv29_d1 hv30_d1 hv31_d1 => ?_
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x2100#64)).atomAddr segP8d.id + 0x0400#64 =
      pl.atomAddr encaps2Atom.id + 0x2500#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_code ?_
  refine with_subAtom hcode0 (subslice_p8d2 pl) (hstep := ?_)
  refine step_p8d2 (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x2500#64)) (p := p) (rb := rbd1)
    hspd1 hsp_al hv0_d1 hv1_d1 hv4_d1 hv5_d1 hv6_d1 hv7_d1 hv15_d1 hv16_d1 hv17_d1 hv18_d1 hv19_d1 hv20_d1 hv21_d1 hv22_d1 hv23_d1 hv24_d1 hv25_d1 hv26_d1 hv27_d1 hv29_d1 hv30_d1 hv31_d1
    fun rbd hspd hx0_d hx1_d hx2_d hx20_d hx19_d hx24_d => ?_
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x2500#64)).atomAddr segP8d2.id + 0x03c0#64 =
      pl.atomAddr encaps2Atom.id + 0x28c0#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_code ?_
  refine Reaches.mono_pre (by sep_cancel)
    (hcont rbd hspd
      (hx0_d.trans (hx0_d1.trans (hx0_c.trans hx0_c1)))
      (hx1_d.trans (hx1_d1.trans (hx1_c.trans hx1_c1)))
      (hx2_d.trans (hx2_d1.trans (hx2_c.trans hx2_c1)))
      (hx20_d.trans (hx20_d1.trans (hx20_c.trans hx20_c1)))
      (hx19_d.trans (hx19_d1.trans (hx19_c.trans hx19_c1)))
      ⟨hx24_d.1.trans (hx24_d1.1.trans (hx24_c.1.trans hx24_c1.1)),
       hx24_d.2.1.trans (hx24_d1.2.1.trans (hx24_c.2.1.trans hx24_c1.2.1)),
       hx24_d.2.2.1.trans (hx24_d1.2.2.1.trans (hx24_c.2.2.1.trans hx24_c1.2.2.1)),
       hx24_d.2.2.2.trans (hx24_d1.2.2.2.trans (hx24_c.2.2.2.trans hx24_c1.2.2.2))⟩)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p8_ab {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {p : Poly16} {rb7 : MachineRegs} {sp : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp7 : rb7.sp = sp) (hsp_al : sp.toNat % 16 = 0)
    (hcont : ∀ rbb : MachineRegs,
      rbb.sp = sp → rbb.x19 = rb7.x19 →
      (rbb.x24 = rb7.x24 ∧ rbb.x25 = rb7.x25 ∧ rbb.x26 = rb7.x26 ∧ rbb.x27 = rb7.x27) →
      rbb.x0 = sp + 0xd70#64 → rbb.x1 = sp + 0xb70#64 → rbb.x2 = 0x200#64 →
      rbb.x8 = 44629#64 → rbb.x20 = sp + 0xd70#64 →
      rbb.simd.v0 = st2 p 16 → rbb.simd.v2 = dup8x16 1024#16 →
      rbb.simd.v3 = st2 p 17 → rbb.simd.v4 = st2 p 20 →
      rbb.simd.v5 = dup8x16 20159#16 → rbb.simd.v6 = st2 p 18 →
      rbb.simd.v7 = st2 p 22 → rbb.simd.v9 = st2 p 15 →
      rbb.simd.v10 = dup8x16 65365#16 →
      rbb.simd.v11 = simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 13) (st2 p 9)) (dup8x16 28191#16)) (dup8x16 3329#16) →
      rbb.simd.v12 = simdSub8h (st1 p 31) (st1 p 29) →
      rbb.simd.v13 = st2 p 10 → rbb.simd.v14 = st2 p 14 →
      rbb.simd.v15 = dup8x16 3329#16 → rbb.simd.v16 = st2 p 21 →
      rbb.simd.v17 = st2 p 27 → rbb.simd.v18 = st2 p 26 →
      rbb.simd.v19 = st2 p 23 → rbb.simd.v20 = st2 p 28 →
      rbb.simd.v21 = simdAdd8h (st1 p 31) (st1 p 29) →
      rbb.simd.v22 = st2 p 11 → rbb.simd.v23 = st3 p 9 →
      rbb.simd.v24 = simdAdd8h (st2 p 14) (st2 p 10) →
      rbb.simd.v25 = st3 p 8 →
      rbb.simd.v26 = simdSshr8h (simdSqdmulh8h (simdSub8h (st2 p 12) (st2 p 8)) (dup8x16 287#16)) 1 →
      rbb.simd.v27 = dup8x16 28191#16 → rbb.simd.v28 = dup8x16 287#16 →
      rbb.simd.v29 = simdSub8h (st1 p 30) (st1 p 28) →
      rbb.simd.v30 = simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h (st2 p 12) (st2 p 8)) (dup8x16 28191#16)) (dup8x16 3329#16)) 1 →
      rbb.simd.v31 = simdSshr8h (simdSqdmulh8h (simdSub8h (st2 p 13) (st2 p 9)) (dup8x16 287#16)) 1 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x1aa0#64)
        (CodeAtomLoaded encaps2Atom pl ∗ regsOwn rbb ∗
          ptsTo (sp + 0x70#64) .full (leBytes128 (st2 p 25)) ∗
          ptsTo (sp + 0x80#64) .full (leBytes128 (st2 p 17) ++ leBytes128 (st2 p 16)) ∗
          ptsTo (sp + 0xa0#64) .full (leBytes128 (st2 p 24)) ∗
          ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsTo (sp + 0xc0#64) .full (leBytes128 (st2 p 19)) ∗
          ptsTo (sp + 0xb70#64) .full (leBytes128 (st3 p 0)) ∗ ptsTo (sp + 0xb80#64) .full (leBytes128 (st3 p 1)) ∗
          ptsTo (sp + 0xb90#64) .full (leBytes128 (st3 p 2)) ∗ ptsTo (sp + 0xba0#64) .full (leBytes128 (st3 p 3)) ∗
          ptsTo (sp + 0xbb0#64) .full (leBytes128 (st3 p 4)) ∗ ptsTo (sp + 0xbc0#64) .full (leBytes128 (st3 p 5)) ∗
          ptsTo (sp + 0xbd0#64) .full (leBytes128 (st3 p 6)) ∗ ptsTo (sp + 0xbe0#64) .full (leBytes128 (st3 p 7)) ∗
          ptsTo (sp + 0xbf0#64) .full (leBytes128 (st2 p 8)) ∗ ptsTo (sp + 0xc00#64) .full (leBytes128 (st2 p 9)) ∗
          ptsTo (sp + 0xc10#64) .full (leBytes128 (st2 p 10)) ∗ ptsTo (sp + 0xc20#64) .full (leBytes128 (st2 p 11)) ∗
          ptsTo (sp + 0xc30#64) .full (leBytes128 (st2 p 12)) ∗ ptsTo (sp + 0xc40#64) .full (leBytes128 (st2 p 13)) ∗
          ptsTo (sp + 0xc50#64) .full (leBytes128 (st2 p 14)) ∗ ptsTo (sp + 0xc60#64) .full (leBytes128 (st2 p 15)) ∗
          ptsTo (sp + 0xc70#64) .full (leBytes128 (st1 p 16)) ∗ ptsTo (sp + 0xc80#64) .full (leBytes128 (st1 p 17)) ∗
          ptsTo (sp + 0xc90#64) .full (leBytes128 (st1 p 18)) ∗ ptsTo (sp + 0xca0#64) .full (leBytes128 (st1 p 19)) ∗
          ptsTo (sp + 0xcb0#64) .full (leBytes128 (st1 p 20)) ∗ ptsTo (sp + 0xcc0#64) .full (leBytes128 (st1 p 21)) ∗
          ptsTo (sp + 0xcd0#64) .full (leBytes128 (st1 p 22)) ∗ ptsTo (sp + 0xce0#64) .full (leBytes128 (st1 p 23)) ∗
          ptsTo (sp + 0xcf0#64) .full (leBytes128 (st1 p 24)) ∗ ptsTo (sp + 0xd00#64) .full (leBytes128 (st1 p 25)) ∗
          ptsTo (sp + 0xd10#64) .full (leBytes128 (st1 p 26)) ∗ ptsTo (sp + 0xd20#64) .full (leBytes128 (st1 p 27)) ∗
          ptsTo (sp + 0xd30#64) .full (leBytes128 (st1 p 28)) ∗ ptsTo (sp + 0xd40#64) .full (leBytes128 (st1 p 29)) ∗
          ptsTo (sp + 0xd50#64) .full (leBytes128 (st1 p 30)) ∗ ptsTo (sp + 0xd60#64) .full (leBytes128 (st1 p 31)) ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id + 0x1078#64)
      (regsOwn rb7 ∗
        ptsToUninit (sp + 0x70#64) 32 ∗ ptsToUninit (sp + 0x90#64) 16 ∗
        ptsToUninit (sp + 0xa0#64) 16 ∗ ptsToUninit (sp + 0xc0#64) 16 ∗
        ptsTo (sp + 0xb70#64) .full (leBytes128 (st0 p 0)) ∗ ptsTo (sp + 0xb80#64) .full (leBytes128 (st0 p 1)) ∗
        ptsTo (sp + 0xb90#64) .full (leBytes128 (st0 p 2)) ∗ ptsTo (sp + 0xba0#64) .full (leBytes128 (st0 p 3)) ∗
        ptsTo (sp + 0xbb0#64) .full (leBytes128 (st0 p 4)) ∗ ptsTo (sp + 0xbc0#64) .full (leBytes128 (st0 p 5)) ∗
        ptsTo (sp + 0xbd0#64) .full (leBytes128 (st0 p 6)) ∗ ptsTo (sp + 0xbe0#64) .full (leBytes128 (st0 p 7)) ∗
        ptsTo (sp + 0xbf0#64) .full (leBytes128 (st0 p 8)) ∗ ptsTo (sp + 0xc00#64) .full (leBytes128 (st0 p 9)) ∗
        ptsTo (sp + 0xc10#64) .full (leBytes128 (st0 p 10)) ∗ ptsTo (sp + 0xc20#64) .full (leBytes128 (st0 p 11)) ∗
        ptsTo (sp + 0xc30#64) .full (leBytes128 (st0 p 12)) ∗ ptsTo (sp + 0xc40#64) .full (leBytes128 (st0 p 13)) ∗
        ptsTo (sp + 0xc50#64) .full (leBytes128 (st0 p 14)) ∗ ptsTo (sp + 0xc60#64) .full (leBytes128 (st0 p 15)) ∗
        ptsTo (sp + 0xc70#64) .full (leBytes128 (st0 p 16)) ∗ ptsTo (sp + 0xc80#64) .full (leBytes128 (st0 p 17)) ∗
        ptsTo (sp + 0xc90#64) .full (leBytes128 (st0 p 18)) ∗ ptsTo (sp + 0xca0#64) .full (leBytes128 (st0 p 19)) ∗
        ptsTo (sp + 0xcb0#64) .full (leBytes128 (st0 p 20)) ∗ ptsTo (sp + 0xcc0#64) .full (leBytes128 (st0 p 21)) ∗
        ptsTo (sp + 0xcd0#64) .full (leBytes128 (st0 p 22)) ∗ ptsTo (sp + 0xce0#64) .full (leBytes128 (st0 p 23)) ∗
        ptsTo (sp + 0xcf0#64) .full (leBytes128 (st0 p 24)) ∗ ptsTo (sp + 0xd00#64) .full (leBytes128 (st0 p 25)) ∗
        ptsTo (sp + 0xd10#64) .full (leBytes128 (st0 p 26)) ∗ ptsTo (sp + 0xd20#64) .full (leBytes128 (st0 p 27)) ∗
        ptsTo (sp + 0xd30#64) .full (leBytes128 (st0 p 28)) ∗ ptsTo (sp + 0xd40#64) .full (leBytes128 (st0 p 29)) ∗
        ptsTo (sp + 0xd50#64) .full (leBytes128 (st0 p 30)) ∗ ptsTo (sp + 0xd60#64) .full (leBytes128 (st0 p 31)) ∗
        ptsToUninit (sp + 0xb0#64) 16 ∗ CodeAtomLoaded encaps2Atom pl ∗ R) post := by
  have hcode0 : CodeAtomLoaded encaps2Atom pl ⊢ CodeAtomLoaded encaps2Atom pl := Entails.rfl
  refine with_subAtom hcode0 (subslice_p8a pl) (hstep := ?_)
  refine step_p8a1 (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1078#64)) (p := p) (rb := rb7) hsp7 hsp_al
    fun rba1 hspa1 hx19_a1 hx24_a1 hx8_a1 hv0_a1 hv2_a1 hv3_a1 hv4_a1 hv5_a1 hv9_a1 hv10_a1 hv11_a1 hv12_a1 hv13_a1 hv14_a1 hv16_a1 hv17_a1 hv18_a1 hv19_a1 hv20_a1 hv21_a1 hv22_a1 hv23_a1 hv24_a1 hv25_a1 hv26_a1 hv28_a1 hv29_a1 hv30_a1 hv31_a1 => ?_
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p8a2 (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1078#64)) (p := p) (rb := rba1) hspa1 hsp_al hx8_a1 hv0_a1 hv2_a1 hv3_a1 hv4_a1 hv5_a1 hv9_a1 hv10_a1 hv11_a1 hv12_a1 hv13_a1 hv14_a1 hv16_a1 hv17_a1 hv18_a1 hv19_a1 hv20_a1 hv21_a1 hv22_a1 hv23_a1 hv24_a1 hv25_a1 hv26_a1 hv28_a1 hv29_a1 hv30_a1 hv31_a1
      fun rba hspa hx19_a hx24_a hx8_a hv0_a hv1_a hv2_a hv4_a hv6_a hv7_a hv8_a hv10_a hv15_a hv16_a hv17_a hv18_a hv20_a hv21_a hv22_a hv23_a hv25_a hv26_a hv27_a hv28_a hv29_a hv31_a => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1078#64)).atomAddr segP8a.id + 0x06d8#64 =
      pl.atomAddr encaps2Atom.id + 0x1750#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_code ?_
  have hsplit_70 : ptsTo (sp + 0x70#64) .full (leBytes128 (st1 p 27) ++ leBytes128 (st1 p 26)) =
      (ptsTo (sp + 0x70#64) .full (leBytes128 (st1 p 27)) ∗
       ptsTo (sp + 0x80#64) .full (leBytes128 (st1 p 26))) := by
    rw [ptsTo_append (by simp), leBytes128_length,
        show (sp + 0x70#64) + BitVec.ofNat 64 16 = sp + 0x80#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [hsplit_70]
  refine with_subAtom hcode0 (subslice_p8b pl) (hstep := ?_)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p8b1 (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1750#64)) (p := p) (rb := rba) hspa hsp_al hx8_a hv0_a hv1_a hv2_a hv4_a hv6_a hv7_a hv8_a hv10_a hv15_a hv16_a hv17_a hv18_a hv20_a hv21_a hv22_a hv23_a hv25_a hv26_a hv27_a hv28_a hv29_a hv31_a
      fun rbb1 hspb1 hx19_b1 hx24_b1 hv0_b1 hv1_b1 hv3_b1 hv4_b1 hv5_b1 hv7_b1 hv8_b1 hv10_b1 hv13_b1 hv15_b1 hv16_b1 hv17_b1 hv18_b1 hv19_b1 hv20_b1 hv21_b1 hv22_b1 hv23_b1 hv24_b1 hv25_b1 hv26_b1 hv28_b1 hv29_b1 hv30_b1 => ?_)
  have hjoin_80 : (ptsTo (sp + 0x80#64) .full (leBytes128 (st1 p 26)) ∗
      ptsTo (sp + 0x90#64) .full (leBytes128 (st1 p 13))) =
      ptsTo (sp + 0x80#64) .full (leBytes128 (st1 p 26) ++ leBytes128 (st1 p 13)) := by
    rw [ptsTo_append (by simp), leBytes128_length,
        show (sp + 0x80#64) + BitVec.ofNat 64 16 = sp + 0x90#64 by rw [BitVec.add_assoc]; rfl]
  sep_rw [hjoin_80]
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p8b2 (pl := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1750#64)) (p := p) (rb := rbb1) hspb1 hsp_al hv0_b1 hv1_b1 hv3_b1 hv4_b1 hv5_b1 hv7_b1 hv8_b1 hv10_b1 hv13_b1 hv15_b1 hv16_b1 hv17_b1 hv18_b1 hv19_b1 hv20_b1 hv21_b1 hv22_b1 hv23_b1 hv24_b1 hv25_b1 hv26_b1 hv28_b1 hv29_b1 hv30_b1
      fun rbb hspb hx19_b hx24_b hx0_b hx1_b hx2_b hx8_b hx20_b hv0_b hv2_b hv3_b hv4_b hv5_b hv6_b hv7_b hv9_b hv10_b hv11_b hv12_b hv13_b hv14_b hv15_b hv16_b hv17_b hv18_b hv19_b hv20_b hv21_b hv22_b hv23_b hv24_b hv25_b hv26_b hv27_b hv28_b hv29_b hv30_b hv31_b => ?_)
  rw [show (shiftPl pl (pl.atomAddr encaps2Atom.id + 0x1750#64)).atomAddr segP8b.id + 0x0350#64 =
      pl.atomAddr encaps2Atom.id + 0x1aa0#64 by dsimp [shiftPl]; rw [BitVec.add_assoc]; rfl]
  refine Reaches.mono_pre drop_code ?_
  refine Reaches.mono_pre (by sep_cancel)
    (hcont rbb hspb (hx19_b.trans (hx19_b1.trans (hx19_a.trans hx19_a1)))
      ⟨hx24_b.1.trans (hx24_b1.1.trans (hx24_a.1.trans hx24_a1.1)),
       hx24_b.2.1.trans (hx24_b1.2.1.trans (hx24_a.2.1.trans hx24_a1.2.1)),
       hx24_b.2.2.1.trans (hx24_b1.2.2.1.trans (hx24_a.2.2.1.trans hx24_a1.2.2.1)),
       hx24_b.2.2.2.trans (hx24_b1.2.2.2.trans (hx24_a.2.2.2.trans hx24_a1.2.2.2))⟩
      hx0_b hx1_b hx2_b hx8_b hx20_b
      hv0_b hv2_b hv3_b hv4_b hv5_b hv6_b hv7_b hv9_b hv10_b hv11_b hv12_b hv13_b hv14_b hv15_b
      hv16_b hv17_b hv18_b hv19_b hv20_b hv21_b hv22_b hv23_b hv24_b hv25_b hv26_b hv27_b hv28_b
      hv29_b hv30_b hv31_b)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_encaps2_p0_p8 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {dqEs dqEk : Dfrac} {es ek : List (BitVec 8)}
    {rb0 : MachineRegs} {cap : Nat} {sretPtr esPtr ekPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hro_3b70 : ctx ⊢ RODataAtomLoaded cst16_off3b70Atom pl)
    (hro_3b80 : ctx ⊢ RODataAtomLoaded cst16_off3b80Atom pl)
    (hro_3b90 : ctx ⊢ RODataAtomLoaded cst16_off3b90Atom pl)
    (hro_3ba0 : ctx ⊢ RODataAtomLoaded cst16_off3ba0Atom pl)
    (hro_zetas : ctx ⊢ RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven0 : pl.veneerAt encaps2Atom.id 0x051c = none)
    (hven1 : pl.veneerAt encaps2Atom.id 0x0610 = none)
    (hven2 : pl.veneerAt encaps2Atom.id 0x070c = none)
    (hven3 : pl.veneerAt encaps2Atom.id 0x28c0 = none)
    (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hcap : 6128 ≤ cap)
    (hesLen : es.length = 2080) (hekLen : ek.length = 1152)
    (hx8 : rb0.x8 = sretPtr) (hx0 : rb0.x0 = esPtr) (hx1 : rb0.x1 = ekPtr)
    (hcont : ∀ rb : MachineRegs,
      let spCS := rb0.sp - 128#64
      let sp := (spCS - 4096#64) - 0x770#64
      let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
      let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
        bytesToPoly16 ((es.drop (512 * i)).take 512)
      let msgPoly : Poly16 := (decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·)
      let dot : Poly16 := (List.range 3).foldl
        (fun acc j =>
          let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
          Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
        (Array.replicate 256 0#16)
      let inv : Poly16 := neonInvNttMontgomery16 dot
      sp.toNat + 6128 ≤ 2 ^ 64 →
      sp.toNat % 16 = 0 →
      rb.sp = sp →
      rb.x19 = sretPtr →
      rb.x20 = sp + 0xd70#64 →
      rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x28c4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp (cap - 6128) ∗
          calleeSaveFrame spCS rb0 ∗
          ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
          ptsToUninit sp 0x60 ∗
          ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
          ptsToUninit (sp + 0x70#64) 0x40 ∗
          ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
          ptsToUninit (sp + 0xc0#64) 16 ∗
          ptsTo (sp + 0xd0#64) .full es ∗
          ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
          ptsTo (sp + 0x970#64) .full (poly16ToBytes msgPoly) ∗
          ptsToUninit (sp + 0xb70#64) 512 ∗
          ptsTo (sp + 0xd70#64) .full (poly16ToBytes inv) ∗
          ptsToUninit (sp + 0xf70#64) 2048 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ R) post := by
  refine step_encaps2_p0_p7 hcode hmc_code hro_3b70 hro_3b80 hro_3b90 hro_3ba0 hro_zetas
    hsym_mc hven0 hven1 hven2 hsp0_al hcap hesLen hekLen hx8 hx0 hx1
    fun rb7 hsp_va hsp_al hsp7 hx19_7 hx24_7 => ?_
  set spCS := rb0.sp - 128#64
  set sp := (spCS - 4096#64) - 0x770#64
  have hsp_va' : sp.toNat + 6128 ≤ 2 ^ 64 := hsp_va
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
  let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    bytesToPoly16 ((es.drop (512 * i)).take 512)
  let dot : Poly16 := (List.range 3).foldl
    (fun acc j =>
      let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
      Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
    (Array.replicate 256 0#16)
  have hdot_sz : dot.size = 256 := by
    have hr3 : List.range 3 = [0, 1, 2] := rfl
    dsimp only [dot]; rw [hr3]; simp
  let s1 : Poly16 := (neonInvNttStage16 2 127 true dot).1
  let s2 : Poly16 := (neonInvNttStage16 4 63 false s1).1
  have hva_b70 : (sp + 0xb70#64).toNat + 512 ≤ 2 ^ 64 := by rw [hsp_off 0xb70 (by decide)]; omega
  have hva_d70 : (sp + 0xd70#64).toNat + 512 ≤ 2 ^ 64 := by rw [hsp_off 0xd70 (by decide)]; omega
  have hd0_split : ptsToUninit sp 0xd0 =
      (ptsToUninit sp 0x60 ∗ ptsToUninit (sp + 0x60#64) 16 ∗ ptsToUninit (sp + 0x70#64) 32 ∗
       ptsToUninit (sp + 0x90#64) 16 ∗ ptsToUninit (sp + 0xa0#64) 16 ∗
       ptsToUninit (sp + 0xb0#64) 16 ∗ ptsToUninit (sp + 0xc0#64) 16) := by
    rw [show (0xd0 : Nat) = 0x60 + (16 + (32 + (16 + (16 + (16 + 16))))) from rfl]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hb70_in := pairSlots16_to_st0 sp s2
  refine with_codeAtom hcode (hk := ?_)
  sep_rw [hd0_split]
  sep_rw [hb70_in]
  -- Step `segP8a` + `segP8b` (`+0x1078 .. +0x1aa0`)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p8_ab (pl := pl) (p := s2) (rb7 := rb7) hsp7 hsp_al
      fun rbb hspb hx19_ab hx24_ab hx0_b hx1_b hx2_b hx8_b hx20_b
          hv0_b hv2_b hv3_b hv4_b hv5_b hv6_b hv7_b hv9_b hv10_b hv11_b hv12_b hv13_b hv14_b hv15_b
          hv16_b hv17_b hv18_b hv19_b hv20_b hv21_b hv22_b hv23_b hv24_b hv25_b hv26_b hv27_b hv28_b
          hv29_b hv30_b hv31_b => ?_)
  -- Step `segP8c` + `segP8d` + `segP8d2` (`+0x1aa0 .. +0x28c0`)
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl)
    (step_p8_cd (pl := pl) (p := s2) (rb := rbb) hspb hsp_al hx8_b
      hv0_b hv2_b hv3_b hv4_b hv5_b hv6_b hv7_b hv9_b hv10_b hv11_b hv12_b hv13_b hv14_b hv15_b
      hv16_b hv17_b hv18_b hv19_b hv20_b hv21_b hv22_b hv23_b hv24_b hv25_b hv26_b hv27_b hv28_b
      hv29_b hv30_b hv31_b
      fun rbd hspd hx0_cd hx1_cd hx2_cd hx20_cd hx19_cd hx24_cd => ?_)
  -- Fold all 32 stOut slots into `ptsTo (sp + 0xb70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot))`
  have hb70_out := stOut_slots_to_ptsTo sp hdot_sz hva_b70
  dsimp only at hb70_out
  sep_rw [hb70_out]
  -- Set rbd.sp, x0, x1, x2, x20 for `+0x28c0: bl memcpy`
  have hx0_d' : rbd.x0 = sp + 0xd70#64 := hx0_cd.trans hx0_b
  have hx1_d' : rbd.x1 = sp + 0xb70#64 := hx1_cd.trans hx1_b
  have hx2_d' : rbd.x2 = 0x200#64 := hx2_cd.trans hx2_b
  have hx20_d' : rbd.x20 = sp + 0xd70#64 := hx20_cd.trans hx20_b
  have hrbd_eq : rbd = { rbd with sp := sp, x0 := sp + 0xd70#64, x1 := sp + 0xb70#64, x2 := 0x200#64, x20 := sp + 0xd70#64 } := by
    cases rbd; dsimp only at hspd hx0_d' hx1_d' hx2_d' hx20_d'; subst hspd hx0_d' hx1_d' hx2_d' hx20_d'; rfl
  rw [hrbd_eq]
  have hmc3 := AbiCallOk.mono_ctx hmc_code
    (memcpy_uninit_sym_ok (onExit := onExit) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) hsym_mc)
  have hlen_inv : (poly16ToBytes (neonInvNttMontgomery16 dot)).length = 512 := poly16ToBytes_length _
  sym_call hmc3
  repeat refine Reaches.mono_pre drop_code ?_
  apply bind_regs2; intro rb8 hrb8
  let sp70v := leBytes128 (st2 s2 25)
  let sp80v := leBytes128 (st2 s2 17) ++ leBytes128 (st2 s2 16)
  let spa0v := leBytes128 (st2 s2 24)
  let spc0v := leBytes128 (st2 s2 19)
  have hbupd_p8 :
      (ptsTo (sp + 0x70#64) .full sp70v ∗ ptsTo (sp + 0x80#64) .full sp80v ∗
       ptsTo (sp + 0xa0#64) .full spa0v ∗ ptsTo (sp + 0xc0#64) .full spc0v ∗
       ptsTo (sp + 0xb70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot))) ⊢
      Carbon.bupd (ptsToUninit (sp + 0x70#64) 0x40 ∗ ptsToUninit (sp + 0xc0#64) 16 ∗
        ptsToUninit (sp + 0xb70#64) 512) := by
    have h70_a0 : (ptsTo (sp + 0x70#64) .full sp70v ∗ ptsTo (sp + 0x80#64) .full sp80v ∗
        ptsTo (sp + 0xa0#64) .full spa0v) ⊢ Carbon.bupd (ptsToUninit (sp + 0x70#64) 0x40) := by
      have hjoin : ptsTo (sp + 0x70#64) .full (sp70v ++ (sp80v ++ spa0v)) =
          (ptsTo (sp + 0x70#64) .full sp70v ∗ ptsTo (sp + 0x80#64) .full sp80v ∗ ptsTo (sp + 0xa0#64) .full spa0v) := by
        have hl70 : sp70v.length = 16 := leBytes128_length _
        have hl80 : sp80v.length = 32 := by simp [sp80v]
        have hla0 : spa0v.length = 16 := leBytes128_length _
        rw [ptsTo_append (by rw [hl70, List.length_append, hl80, hla0]; decide),
            hl70, show (sp + 0x70#64) + BitVec.ofNat 64 16 = sp + 0x80#64 by rw [BitVec.add_assoc]; rfl,
            ptsTo_append (by rw [hl80, hla0]; decide),
            hl80, show (sp + 0x80#64) + BitVec.ofNat 64 32 = sp + 0xa0#64 by rw [BitVec.add_assoc]; rfl]
      rw [← hjoin]
      refine Entails.trans (ptsTo_uninit_of_full _ _) ?_
      have htot : (sp70v ++ (sp80v ++ spa0v)).length = 0x40 := by simp [sp70v, sp80v, spa0v]
      rw [htot]; exact Entails.rfl
    have hc0 : ptsTo (sp + 0xc0#64) .full spc0v ⊢ Carbon.bupd (ptsToUninit (sp + 0xc0#64) 16) := by
      refine Entails.trans (ptsTo_uninit_of_full _ _) ?_; simp [spc0v]; exact Entails.rfl
    have hb70 : ptsTo (sp + 0xb70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) ⊢
        Carbon.bupd (ptsToUninit (sp + 0xb70#64) 512) := by
      refine Entails.trans (ptsTo_uninit_of_full _ _) ?_; rw [hlen_inv]; exact Entails.rfl
    refine Entails.trans (by sep_perm : _ ⊢ (ptsTo (sp + 0x70#64) .full sp70v ∗ ptsTo (sp + 0x80#64) .full sp80v ∗ ptsTo (sp + 0xa0#64) .full spa0v) ∗ (ptsTo (sp + 0xc0#64) .full spc0v ∗ ptsTo (sp + 0xb70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)))) ?_
    exact Entails.trans (sepConj_mono h70_a0 (Entails.trans (sepConj_mono hc0 hb70) (Carbon.bupd_sepConj _ _))) (Carbon.bupd_sepConj _ _)
  refine Carbon.Reaches.bupd_left (Q :=
    (ptsToUninit (sp + 0x70#64) 0x40 ∗ ptsToUninit (sp + 0xc0#64) 16 ∗ ptsToUninit (sp + 0xb70#64) 512) ∗
      (ctx ∗ regsOwn rb8 ∗ StackBelow sp (cap - 6128) ∗
       calleeSaveFrame spCS rb0 ∗
       ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
       ptsToUninit sp 0x60 ∗
       ptsTo (sp + 0x60#64) .full (leBytes128 (dup8x16 20159#16)) ∗
       ptsTo (sp + 0xb0#64) .full (leBytes128 (dup8x16 3329#16)) ∗
       ptsTo (sp + 0xd0#64) .full es ∗
       ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
       ptsTo (sp + 0x970#64) .full (poly16ToBytes ((decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·))) ∗
       ptsTo (sp + 0xd70#64) .full (poly16ToBytes (neonInvNttMontgomery16 dot)) ∗
       ptsToUninit (sp + 0xf70#64) 2048 ∗ R)) ?_ ?_
  · refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left _ hbupd_p8) (Carbon.bupd_frame_r _ _))
    sep_cancel
  have hx19_all : rb8.x19 = sretPtr := by
    subst hrb8
    exact hx19_cd.trans (hx19_ab.trans hx19_7)
  have hx24_all : rb8.x24 = rb0.x24 ∧ rb8.x25 = rb0.x25 ∧ rb8.x26 = rb0.x26 ∧ rb8.x27 = rb0.x27 := by
    subst hrb8
    exact ⟨hx24_cd.1.trans (hx24_ab.1.trans hx24_7.1),
           hx24_cd.2.1.trans (hx24_ab.2.1.trans hx24_7.2.1),
           hx24_cd.2.2.1.trans (hx24_ab.2.2.1.trans hx24_7.2.2.1),
           hx24_cd.2.2.2.trans (hx24_ab.2.2.2.trans hx24_7.2.2.2)⟩
  refine Reaches.mono_pre (by sep_cancel)
    (hcont rb8 hsp_va hsp_al (by subst hrb8; rfl) hx19_all (by subst hrb8; rfl) hx24_all)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttB
