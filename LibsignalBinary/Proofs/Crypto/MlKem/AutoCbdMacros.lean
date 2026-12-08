/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd -- proof-setup: allow-public-import

/-!
# Generalized ML-KEM `e1`/`e2` AdvSIMD `cbd2` Suite Macros & Loop Combinators (`AutoCbdMacros`)

Provides reusable command macros generating the per-routine `e1` (`partA`/`partB`/`half`/`copy`/
`zero`/`body`/`iter`) and `e2` (`partA`/`partB`/`half`/`zero`/`cbd2_sub`) proof suites plus
parametric 3-iteration and 4-iteration `e1` loop combinators shared across ML-KEM-768 and
ML-KEM-1024 `encapsulate` and `decapsulate` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros

open Arm64 (leBytes128 word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Entails MachineRegs Reaches SepProp ptsTo ptsToUninit regsOwn subPState)
open AtomSep.ObjLink (CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Cbd (neonCbd2Poly16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbdPure (hwCbd2OutVec)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseCbd (
  ptsTo_split128_64 ptsTo_four_q128_eq_bs64)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdEngine (
  fin2_cases fin3_cases fin4_cases pass_hNext
  cbdE1PartARegs cbdE2PartARegs
  cbdUninit8 cbdUninit32
  cbdHalfSlots cbdPoly32Slots cbdPairsUninit cbdPairsPts
  cbdHalves_eq_poly32Slots cbd_two_halves_generic cbd_e1_iter_step)

/-! ## 1. 64-Byte Quad-Slot Bundle & 3/4-Iteration `e1` Loop Combinators -/

/-- Four contiguous `16`-byte `leBytes128` slots covering a 64-byte PRF half at `sp + off`. -/
@[expose] def cbdBs64Slots (sp : BitVec 64) (off : Nat) (bs64 : List (BitVec 8)) : SepProp :=
  ptsTo (sp + BitVec.ofNat 64 off) .full (leBytes128 (word128OfBytesLE bs64 0)) ∗
  ptsTo (sp + BitVec.ofNat 64 (off + 0x10)) .full (leBytes128 (word128OfBytesLE bs64 16)) ∗
  ptsTo (sp + BitVec.ofNat 64 (off + 0x20)) .full (leBytes128 (word128OfBytesLE bs64 32)) ∗
  ptsTo (sp + BitVec.ofNat 64 (off + 0x30)) .full (leBytes128 (word128OfBytesLE bs64 48))

theorem cbdBs64Slots_eq_ptsTo (sp : BitVec 64) (off : Nat) {bs64 : List (BitVec 8)}
    (hbs : bs64.length = 64) :
    cbdBs64Slots sp off bs64 = ptsTo (sp + BitVec.ofNat 64 off) .full bs64 := by
  have h := ptsTo_four_q128_eq_bs64 (sp + BitVec.ofNat 64 off) .full hbs
  simpa only [cbdBs64Slots, BitVec.add_assoc, ← BitVec.ofNat_add] using h

section LoopCombinators
attribute [local irreducible] cbdUninit32 cbdPairsUninit cbdPairsPts neonCbd2Poly16 PolyVec128

/-- Generic 3-iteration `e1[0..2]` `cbd2` loop combiner over any `step_*_e1_iter`. -/
theorem cbd_e1_loop3_generic {onExit : ProcessOutcome → Prop}
    {code : CodeAtom} {plSub : LinkPlacement}
    {sp : BitVec 64} {stagOff dstBase prfBase x13A : Nat}
    {Cst Scratch R' : SepProp} {post : BitVec 64 → SepProp}
    {p0 p1 p2 : List (BitVec 8)} (rb0 : MachineRegs)
    (hp0 : p0.length = 128) (hp1 : p1.length = 128) (hp2 : p2.length = 128)
    (hIter : ∀ (iter : Fin 3) (rb : MachineRegs) (bs : List (BitVec 8)) (Rf : SepProp),
      rb.sp = rb0.sp → rb.x19 = rb0.x19 → rb.x20 = rb0.x20 → rb.x21 = rb0.x21 →
      rb.x8 = BitVec.ofNat 64 iter.val →
      rb.x9 = sp + BitVec.ofNat 64 (prfBase + 0x80 * iter.val) →
      bs.length = 128 →
      (∀ rbC : MachineRegs,
        Reaches onExit (if iter.val < 2 then plSub.atomAddr code.id
                        else plSub.atomAddr code.id + 0x06a8#64)
          (CodeAtomLoaded code plSub ∗
            regsOwn { rb with
              x8 := BitVec.ofNat 64 (iter.val + 1),
              x9 := sp + BitVec.ofNat 64 (prfBase + 0x80 * (iter.val + 1)),
              x10 := BitVec.ofNat 64 (iter.val + 1),
              x11 := sp + BitVec.ofNat 64 (dstBase + 0x200 * iter.val),
              x12 := sp + BitVec.ofNat 64 (prfBase + 0x80 * (iter.val + 1)),
              x13 := sp + BitVec.ofNat 64 (stagOff + 0x100),
              x14 := sp + BitVec.ofNat 64 x13A,
              pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 3#64,
              fpsr := rbC.fpsr, simd := rbC.simd } ∗
            Cst ∗ Scratch ∗ cbdUninit32 sp stagOff ∗
            cbdPairsPts sp (dstBase + 0x200 * iter.val) (PolyVec128 (neonCbd2Poly16 bs)) ∗
            ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80 * iter.val)) .full bs ∗ Rf) post) →
      Reaches onExit (plSub.atomAddr code.id)
        (CodeAtomLoaded code plSub ∗ regsOwn rb ∗
          Cst ∗ Scratch ∗ cbdUninit32 sp stagOff ∗
          cbdPairsUninit sp (dstBase + 0x200 * iter.val) ∗
          ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80 * iter.val)) .full bs ∗ Rf) post)
    (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + BitVec.ofNat 64 prfBase)
    (hDone : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr code.id + 0x06a8#64)
        (CodeAtomLoaded code plSub ∗
          regsOwn { rb0 with
            x8 := 3#64, x9 := sp + BitVec.ofNat 64 (prfBase + 0x180), x10 := 3#64,
            x11 := sp + BitVec.ofNat 64 (dstBase + 0x400),
            x12 := sp + BitVec.ofNat 64 (prfBase + 0x180),
            x13 := sp + BitVec.ofNat 64 (stagOff + 0x100),
            x14 := sp + BitVec.ofNat 64 x13A,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          Cst ∗ Scratch ∗ cbdUninit32 sp stagOff ∗
          cbdPairsPts sp dstBase (PolyVec128 (neonCbd2Poly16 p0)) ∗
          cbdPairsPts sp (dstBase + 0x200) (PolyVec128 (neonCbd2Poly16 p1)) ∗
          cbdPairsPts sp (dstBase + 0x400) (PolyVec128 (neonCbd2Poly16 p2)) ∗
          ptsTo (sp + BitVec.ofNat 64 prfBase) .full p0 ∗
          ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80)) .full p1 ∗
          ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x100)) .full p2 ∗ R') post) :
    Reaches onExit (plSub.atomAddr code.id)
      (CodeAtomLoaded code plSub ∗ regsOwn rb0 ∗
        Cst ∗ Scratch ∗ cbdUninit32 sp stagOff ∗
        cbdPairsUninit sp dstBase ∗ cbdPairsUninit sp (dstBase + 0x200) ∗
        cbdPairsUninit sp (dstBase + 0x400) ∗
        ptsTo (sp + BitVec.ofNat 64 prfBase) .full p0 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80)) .full p1 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x100)) .full p2 ∗ R') post := by
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
    (hIter ⟨0, by decide⟩ rb0 p0
      (cbdPairsUninit sp (dstBase + 0x200) ∗ cbdPairsUninit sp (dstBase + 0x400) ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80)) .full p1 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x100)) .full p2 ∗ R')
      rfl rfl rfl rfl hr8 (by simpa only [Nat.mul_zero, Nat.add_zero] using hr9) hp0 fun r0 => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd]; sep_perm)
    (hIter ⟨1, by decide⟩
      ({ rb0 with x8 := 1#64, x9 := sp + BitVec.ofNat 64 (prfBase + 0x80), x10 := 1#64,
                  x11 := sp + BitVec.ofNat 64 dstBase, x12 := sp + BitVec.ofNat 64 (prfBase + 0x80),
                  x13 := sp + BitVec.ofNat 64 (stagOff + 0x100), x14 := sp + BitVec.ofNat 64 x13A,
                  pstate := subPState 1#64 3#64, fpsr := r0.fpsr, simd := r0.simd }) p1
      (cbdPairsPts sp dstBase (PolyVec128 (neonCbd2Poly16 p0)) ∗
        cbdPairsUninit sp (dstBase + 0x400) ∗
        ptsTo (sp + BitVec.ofNat 64 prfBase) .full p0 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x100)) .full p2 ∗ R')
      rfl rfl rfl rfl rfl rfl hp1 fun r1 => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_one, Nat.reduceMul, Nat.reduceAdd]; sep_perm)
    (hIter ⟨2, by decide⟩
      ({ rb0 with x8 := 2#64, x9 := sp + BitVec.ofNat 64 (prfBase + 0x100), x10 := 2#64,
                  x11 := sp + BitVec.ofNat 64 (dstBase + 0x200), x12 := sp + BitVec.ofNat 64 (prfBase + 0x100),
                  x13 := sp + BitVec.ofNat 64 (stagOff + 0x100), x14 := sp + BitVec.ofNat 64 x13A,
                  pstate := subPState 2#64 3#64, fpsr := r1.fpsr, simd := r1.simd }) p2
      (cbdPairsPts sp dstBase (PolyVec128 (neonCbd2Poly16 p0)) ∗
        cbdPairsPts sp (dstBase + 0x200) (PolyVec128 (neonCbd2Poly16 p1)) ∗
        ptsTo (sp + BitVec.ofNat 64 prfBase) .full p0 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80)) .full p1 ∗ R')
      rfl rfl rfl rfl rfl rfl hp2 fun r2 => ?_)
  exact Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]; sep_perm)
    (hDone { r2 with pstate := subPState 3#64 3#64 })

/-- Generic 4-iteration `e1[0..3]` `cbd2` loop combiner over any `step_*_e1_iter`. -/
theorem cbd_e1_loop4_generic {onExit : ProcessOutcome → Prop}
    {code : CodeAtom} {plSub : LinkPlacement}
    {sp : BitVec 64} {stagOff dstBase prfBase x13A : Nat}
    {Cst Scratch R' : SepProp} {post : BitVec 64 → SepProp}
    {p0 p1 p2 p3 : List (BitVec 8)} (rb0 : MachineRegs)
    (hp0 : p0.length = 128) (hp1 : p1.length = 128) (hp2 : p2.length = 128) (hp3 : p3.length = 128)
    (hIter : ∀ (iter : Fin 4) (rb : MachineRegs) (bs : List (BitVec 8)) (Rf : SepProp),
      rb.sp = rb0.sp → rb.x19 = rb0.x19 → rb.x20 = rb0.x20 → rb.x21 = rb0.x21 →
      rb.x8 = BitVec.ofNat 64 iter.val →
      rb.x9 = sp + BitVec.ofNat 64 (prfBase + 0x80 * iter.val) →
      bs.length = 128 →
      (∀ rbC : MachineRegs,
        Reaches onExit (if iter.val < 3 then plSub.atomAddr code.id
                        else plSub.atomAddr code.id + 0x06a8#64)
          (CodeAtomLoaded code plSub ∗
            regsOwn { rb with
              x8 := BitVec.ofNat 64 (iter.val + 1),
              x9 := sp + BitVec.ofNat 64 (prfBase + 0x80 * (iter.val + 1)),
              x10 := BitVec.ofNat 64 (iter.val + 1),
              x11 := sp + BitVec.ofNat 64 (dstBase + 0x200 * iter.val),
              x12 := sp + BitVec.ofNat 64 (prfBase + 0x80 * (iter.val + 1)),
              x13 := sp + BitVec.ofNat 64 (stagOff + 0x100),
              x14 := sp + BitVec.ofNat 64 x13A,
              pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) 4#64,
              fpsr := rbC.fpsr, simd := rbC.simd } ∗
            Cst ∗ Scratch ∗ cbdUninit32 sp stagOff ∗
            cbdPairsPts sp (dstBase + 0x200 * iter.val) (PolyVec128 (neonCbd2Poly16 bs)) ∗
            ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80 * iter.val)) .full bs ∗ Rf) post) →
      Reaches onExit (plSub.atomAddr code.id)
        (CodeAtomLoaded code plSub ∗ regsOwn rb ∗
          Cst ∗ Scratch ∗ cbdUninit32 sp stagOff ∗
          cbdPairsUninit sp (dstBase + 0x200 * iter.val) ∗
          ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80 * iter.val)) .full bs ∗ Rf) post)
    (hr8 : rb0.x8 = 0#64) (hr9 : rb0.x9 = sp + BitVec.ofNat 64 prfBase)
    (hDone : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr code.id + 0x06a8#64)
        (CodeAtomLoaded code plSub ∗
          regsOwn { rb0 with
            x8 := 4#64, x9 := sp + BitVec.ofNat 64 (prfBase + 0x200), x10 := 4#64,
            x11 := sp + BitVec.ofNat 64 (dstBase + 0x600),
            x12 := sp + BitVec.ofNat 64 (prfBase + 0x200),
            x13 := sp + BitVec.ofNat 64 (stagOff + 0x100),
            x14 := sp + BitVec.ofNat 64 x13A,
            pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
          Cst ∗ Scratch ∗ cbdUninit32 sp stagOff ∗
          cbdPairsPts sp dstBase (PolyVec128 (neonCbd2Poly16 p0)) ∗
          cbdPairsPts sp (dstBase + 0x200) (PolyVec128 (neonCbd2Poly16 p1)) ∗
          cbdPairsPts sp (dstBase + 0x400) (PolyVec128 (neonCbd2Poly16 p2)) ∗
          cbdPairsPts sp (dstBase + 0x600) (PolyVec128 (neonCbd2Poly16 p3)) ∗
          ptsTo (sp + BitVec.ofNat 64 prfBase) .full p0 ∗
          ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80)) .full p1 ∗
          ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x100)) .full p2 ∗
          ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x180)) .full p3 ∗ R') post) :
    Reaches onExit (plSub.atomAddr code.id)
      (CodeAtomLoaded code plSub ∗ regsOwn rb0 ∗
        Cst ∗ Scratch ∗ cbdUninit32 sp stagOff ∗
        cbdPairsUninit sp dstBase ∗ cbdPairsUninit sp (dstBase + 0x200) ∗
        cbdPairsUninit sp (dstBase + 0x400) ∗ cbdPairsUninit sp (dstBase + 0x600) ∗
        ptsTo (sp + BitVec.ofNat 64 prfBase) .full p0 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80)) .full p1 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x100)) .full p2 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x180)) .full p3 ∗ R') post := by
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm)
    (hIter ⟨0, by decide⟩ rb0 p0
      (cbdPairsUninit sp (dstBase + 0x200) ∗ cbdPairsUninit sp (dstBase + 0x400) ∗
        cbdPairsUninit sp (dstBase + 0x600) ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80)) .full p1 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x100)) .full p2 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x180)) .full p3 ∗ R')
      rfl rfl rfl rfl hr8 (by simpa only [Nat.mul_zero, Nat.add_zero] using hr9) hp0 fun r0 => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd]; sep_perm)
    (hIter ⟨1, by decide⟩
      ({ rb0 with x8 := 1#64, x9 := sp + BitVec.ofNat 64 (prfBase + 0x80), x10 := 1#64,
                  x11 := sp + BitVec.ofNat 64 dstBase, x12 := sp + BitVec.ofNat 64 (prfBase + 0x80),
                  x13 := sp + BitVec.ofNat 64 (stagOff + 0x100), x14 := sp + BitVec.ofNat 64 x13A,
                  pstate := subPState 1#64 4#64, fpsr := r0.fpsr, simd := r0.simd }) p1
      (cbdPairsPts sp dstBase (PolyVec128 (neonCbd2Poly16 p0)) ∗
        cbdPairsUninit sp (dstBase + 0x400) ∗ cbdPairsUninit sp (dstBase + 0x600) ∗
        ptsTo (sp + BitVec.ofNat 64 prfBase) .full p0 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x100)) .full p2 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x180)) .full p3 ∗ R')
      rfl rfl rfl rfl rfl rfl hp1 fun r1 => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.mul_one, Nat.reduceMul, Nat.reduceAdd]; sep_perm)
    (hIter ⟨2, by decide⟩
      ({ rb0 with x8 := 2#64, x9 := sp + BitVec.ofNat 64 (prfBase + 0x100), x10 := 2#64,
                  x11 := sp + BitVec.ofNat 64 (dstBase + 0x200), x12 := sp + BitVec.ofNat 64 (prfBase + 0x100),
                  x13 := sp + BitVec.ofNat 64 (stagOff + 0x100), x14 := sp + BitVec.ofNat 64 x13A,
                  pstate := subPState 2#64 4#64, fpsr := r1.fpsr, simd := r1.simd }) p2
      (cbdPairsPts sp dstBase (PolyVec128 (neonCbd2Poly16 p0)) ∗
        cbdPairsPts sp (dstBase + 0x200) (PolyVec128 (neonCbd2Poly16 p1)) ∗
        cbdPairsUninit sp (dstBase + 0x600) ∗
        ptsTo (sp + BitVec.ofNat 64 prfBase) .full p0 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80)) .full p1 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x180)) .full p3 ∗ R')
      rfl rfl rfl rfl rfl rfl hp2 fun r2 => ?_)
  refine Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_perm)
    (hIter ⟨3, by decide⟩
      ({ rb0 with x8 := 3#64, x9 := sp + BitVec.ofNat 64 (prfBase + 0x180), x10 := 3#64,
                  x11 := sp + BitVec.ofNat 64 (dstBase + 0x400), x12 := sp + BitVec.ofNat 64 (prfBase + 0x180),
                  x13 := sp + BitVec.ofNat 64 (stagOff + 0x100), x14 := sp + BitVec.ofNat 64 x13A,
                  pstate := subPState 3#64 4#64, fpsr := r2.fpsr, simd := r2.simd }) p3
      (cbdPairsPts sp dstBase (PolyVec128 (neonCbd2Poly16 p0)) ∗
        cbdPairsPts sp (dstBase + 0x200) (PolyVec128 (neonCbd2Poly16 p1)) ∗
        cbdPairsPts sp (dstBase + 0x400) (PolyVec128 (neonCbd2Poly16 p2)) ∗
        ptsTo (sp + BitVec.ofNat 64 prfBase) .full p0 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x80)) .full p1 ∗
        ptsTo (sp + BitVec.ofNat 64 (prfBase + 0x100)) .full p2 ∗ R')
      rfl rfl rfl rfl rfl rfl hp3 fun r3 => ?_)
  exact Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]; sep_perm)
    (hDone { r3 with pstate := subPState 4#64 4#64 })

end LoopCombinators

/-! ## 2. Command Macros for `e1` and `e2` AdvSIMD `cbd2` Suites -/

/-- Helper tactic: case-split a `Fin 3` or `Fin 4` loop index without macro-hygienizing `rfl`. -/
syntax "cbd_split_iter " num ident : tactic
macro_rules
  | `(tactic| cbd_split_iter 3 $x) => `(tactic| (rcases fin3_cases $x with h | h | h <;> subst h))
  | `(tactic| cbd_split_iter 4 $x) => `(tactic| (rcases fin4_cases $x with h | h | h | h <;> subst h))

/-- Emits private `e1` stepping lemmas (`partA`, `partB`, `half`, `copy`, `zero`) for a
    standard `0x06a8`-byte `e1` `cbd2` sub-atom (`3` or `4` iterations). -/
macro "mk_cbd_e1_steps "
    partA:ident partB:ident halfN:ident copyN:ident zeroN:ident
    subAtomN:ident bytesN:ident atomId:num
    cstId:ident cstOff:num scratchId:ident scratchOff:num
    stagOff:num dstBase:num prfBase:num x13A:num x14A:num
    stagReg:ident nIters:num nMinus1:num : command => `(
  set_option maxHeartbeats 400000 in
  set_option maxRecDepth 500000 in
  private theorem $partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
      (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
      (hrsp : rb0.sp = sp) (hr12 : rb0.x12 = curPtr) (hbs64 : bs64.length = 64)
      (hNext : ∀ rbS : MachineRegs,
        Reaches onExit (plSub.atomAddr ($subAtomN).id + 0x01b4#64)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
              (sp + BitVec.ofNat 64 $x13A) (sp + BitVec.ofNat 64 $x14A) bs64) ∗
            $cstId sp $cstOff ∗ ptsTo curPtr .full bs64 ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id + 0x0090#64)
        (CodeAtomLoaded $subAtomN plSub ∗
          regsOwn rb0 ∗ $cstId sp $cstOff ∗ ptsTo curPtr .full bs64 ∗ R) post := by
    have hrb : rb0 = { rb0 with sp := sp, x12 := curPtr } := by cases rb0; simp_all
    dsimp only [$subAtomN:term]; rw [hrb]; dsimp only [$cstId:term, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
    ntt768_chunk_steps to 0x01b4
    bupd_match_state [$cstId] (fun rbS =>
      CodeAtomLoaded (subAtom $atomId $bytesN) plSub ∗
        regsOwn (cbdE1PartARegs rb0 rbS (curPtr + 0x40#64)
          (sp + BitVec.ofNat 64 $x13A) (sp + BitVec.ofNat 64 $x14A) bs64) ∗
        $cstId sp $cstOff ∗ ptsTo curPtr .full bs64 ∗ R)
    rotate_right 1
    · exact hNext _
    · unfold cbdE1PartARegs; rw [hrsp]; rfl
    all_goals rfl

  set_option maxHeartbeats 800000 in
  set_option maxRecDepth 500000 in
  private theorem $partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
      (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
      (hsp : sp.toNat % 16 = 0)
      (hrsp : rb0.sp = sp) (hrStag : rb0.$stagReg = sp + BitVec.ofNat 64 $stagOff)
      (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val))
      (hNext : ∀ rbSB : MachineRegs,
        Reaches onExit (plSub.atomAddr ($subAtomN).id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn { rb0 with
              x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := nextPtr,
              x13 := sp + BitVec.ofNat 64 ($stagOff + 0x100 * half.val),
              x14 := sp + BitVec.ofNat 64 $x13A,
              pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
              fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
            $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
            cbdHalfSlots sp ($stagOff + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id + 0x01b4#64)
        (CodeAtomLoaded $subAtomN plSub ∗
          regsOwn (cbdE1PartARegs rb0 rbSA nextPtr
            (sp + BitVec.ofNat 64 $x13A) (sp + BitVec.ofNat 64 $x14A) bs64) ∗
          $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
          cbdHalfSlots sp ($stagOff + 0x100 * half.val) initH ∗ R) post := by
    let x11In := BitVec.ofNat 64 (0x100 * half.val)
    let x11Out := BitVec.ofNat 64 (0x100 * (half.val + 1))
    let dstOff := $stagOff + 0x100 * half.val
    rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
    all_goals
      dsimp only [x11In, x11Out, dstOff, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at *
      have hrb : rb0 = { rb0 with sp := sp, $stagReg:ident := sp + BitVec.ofNat 64 $stagOff, x11 := x11In } := by
        cases rb0; simp_all [x11In]
      dsimp only [$subAtomN:term]; unfold cbdE1PartARegs; rw [hrb]
      dsimp only [x11In, $cstId:term, $scratchId:term, cbdHalfSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
      ntt768_chunk_steps to 0x05d0
      bupd_match_state [$cstId, $scratchId, cbdHalfSlots] (fun rbSB =>
        CodeAtomLoaded (subAtom $atomId $bytesN) plSub ∗
          regsOwn { rb0 with
            x11 := x11Out, x12 := nextPtr,
            x13 := sp + BitVec.ofNat 64 dstOff, x14 := sp + BitVec.ofNat 64 $x13A,
            pstate := subPState x11Out 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
          cbdHalfSlots sp dstOff (hwCbd2OutVec bs64) ∗ R)
      rotate_right 1
      · dsimp only [x11Out, dstOff, Nat.mul_zero, Nat.add_zero,
          Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
        sym_branch hbr
        dsimp only [$subAtomN:term, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat] at hNext ⊢
        refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
        subst hr; exact Entails.refl _
      close_bupd_eqs

  private theorem $halfN {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
      {post : BitVec 64 → SepProp}
      (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
      (hrsp : rb0.sp = sp) (hrStag : rb0.$stagReg = sp + BitVec.ofNat 64 $stagOff)
      (hr11 : rb0.x11 = BitVec.ofNat 64 (0x100 * half.val)) (hr12 : rb0.x12 = curPtr)
      (hbs64 : bs64.length = 64)
      (hNext : ∀ rbSB : MachineRegs,
        Reaches onExit (plSub.atomAddr ($subAtomN).id + if half.val = 0 then 0x0090#64 else 0x05d4#64)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn { rb0 with
              x11 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x12 := curPtr + 0x40#64,
              x13 := sp + BitVec.ofNat 64 ($stagOff + 0x100 * half.val),
              x14 := sp + BitVec.ofNat 64 $x13A,
              pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
              fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
            $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
            cbdHalfSlots sp ($stagOff + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
            ptsTo curPtr .full bs64 ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id + 0x0090#64)
        (CodeAtomLoaded $subAtomN plSub ∗
          regsOwn rb0 ∗ $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
          cbdHalfSlots sp ($stagOff + 0x100 * half.val) initH ∗
          ptsTo curPtr .full bs64 ∗ R) post := by
    refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
      ($partA rb0 hsp hrsp hr12 hbs64 fun rbSA =>
        Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
          ($partB half rb0 rbSA bs64 initH hsp hrsp hrStag hr11 fun rbSB =>
            Reaches.mono_pre (by sep_perm) (hNext rbSB)))

  set_option maxHeartbeats 800000 in
  set_option maxRecDepth 500000 in
  private theorem $copyN {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      (iter : Fin $nIters) {sp : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
      (rb0 : MachineRegs) (vecs : Fin 32 → BitVec 128) (hsp : sp.toNat % 16 = 0)
      (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 $dstBase)
      (hr8 : rb0.x8 = BitVec.ofNat 64 iter.val)
      (hr9 : rb0.x9 = sp + BitVec.ofNat 64 ($prfBase + 0x80 * iter.val))
      (hr10 : rb0.x10 = BitVec.ofNat 64 (iter.val + 1))
      (hNext : ∀ rbC : MachineRegs,
        Reaches onExit (if iter.val < $nMinus1 then plSub.atomAddr ($subAtomN).id
                        else plSub.atomAddr ($subAtomN).id + 0x06a8#64)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn { rb0 with
              x8 := BitVec.ofNat 64 (iter.val + 1),
              x9 := sp + BitVec.ofNat 64 ($prfBase + 0x80 * (iter.val + 1)),
              x11 := sp + BitVec.ofNat 64 ($dstBase + 0x200 * iter.val),
              pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) (BitVec.ofNat 64 $nIters),
              fpsr := rbC.fpsr, simd := rbC.simd } ∗
            cbdUninit32 sp $stagOff ∗ cbdPairsPts sp ($dstBase + 0x200 * iter.val) vecs ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id + 0x05d4#64)
        (CodeAtomLoaded $subAtomN plSub ∗
          regsOwn rb0 ∗ cbdPoly32Slots sp $stagOff vecs ∗
          cbdPairsUninit sp ($dstBase + 0x200 * iter.val) ∗ R) post := by
    let x8In := BitVec.ofNat 64 iter.val
    let x8Out := BitVec.ofNat 64 (iter.val + 1)
    let inOff := $prfBase + 0x80 * iter.val
    let inOffN := $prfBase + 0x80 * (iter.val + 1)
    let dstOff := $dstBase + 0x200 * iter.val
    cbd_split_iter $nIters iter
    all_goals
      dsimp only [x8In, x8Out, inOff, inOffN, dstOff, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at *
      have hrb : rb0 = { rb0 with
          sp := sp, x19 := sp + BitVec.ofNat 64 $dstBase, x8 := x8In,
          x9 := sp + BitVec.ofNat 64 inOff, x10 := x8Out } := by
        cases rb0; simp_all [x8In, x8Out, inOff]
      dsimp only [$subAtomN:term]; rw [hrb]
      dsimp only [x8In, x8Out, inOff, cbdPoly32Slots, cbdPairsUninit, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
      ntt768_chunk_steps to 0x06a4
      bupd_match_state [cbdUninit32, cbdPairsPts] (fun rbC =>
        CodeAtomLoaded (subAtom $atomId $bytesN) plSub ∗
          regsOwn { rb0 with
            x8 := x8Out, x9 := sp + BitVec.ofNat 64 inOffN, x11 := sp + BitVec.ofNat 64 dstOff,
            pstate := subPState x8Out (BitVec.ofNat 64 $nIters), fpsr := rbC.fpsr, simd := rbC.simd } ∗
          cbdUninit32 sp $stagOff ∗ cbdPairsPts sp dstOff vecs ∗ R)
      rotate_right 1
      · dsimp only [x8Out, inOffN, dstOff, Nat.mul_zero, Nat.add_zero,
          Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
        sym_branch hbr; try simp only [BitVec.add_zero]
        dsimp only [$subAtomN:term, Nat.reduceLT, ↓reduceIte, BitVec.ofNat_eq_ofNat] at hNext ⊢
        refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
        subst hr; exact Entails.refl _
      close_bupd_eqs

  set_option maxHeartbeats 400000 in
  set_option maxRecDepth 500000 in
  private theorem $zeroN {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      (rb0 : MachineRegs) {sp inPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
      (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
      (hrStag : rb0.$stagReg = sp + BitVec.ofNat 64 $stagOff) (hr9 : rb0.x9 = inPtr)
      (hNext : ∀ rbH : MachineRegs,
        Reaches onExit (plSub.atomAddr ($subAtomN).id + 0x0090#64)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn { rb0 with
              x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
              pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
            cbdHalfSlots sp $stagOff (fun _ => 0#128) ∗
            cbdHalfSlots sp ($stagOff + 0x100) (fun _ => 0#128) ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id)
        (CodeAtomLoaded $subAtomN plSub ∗ regsOwn rb0 ∗ cbdUninit32 sp $stagOff ∗ R) post := by
    have hrb : rb0 = { rb0 with sp := sp, $stagReg:ident := sp + BitVec.ofNat 64 $stagOff, x9 := inPtr } := by
      cases rb0; simp_all
    dsimp only [$subAtomN:term]; rw [hrb]; unfold cbdUninit32; dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
    ntt768_chunk_steps to 0x0090
    bupd_match_state [cbdHalfSlots] (fun rbH =>
      CodeAtomLoaded (subAtom $atomId $bytesN) plSub ∗
        regsOwn { rb0 with
          x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
          pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
        cbdHalfSlots sp $stagOff (fun _ => 0#128) ∗
        cbdHalfSlots sp ($stagOff + 0x100) (fun _ => 0#128) ∗ R)
    rotate_right 1
    · refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
      subst hr; dsimp only [$subAtomN:term]; exact Entails.refl _
    close_bupd_eqs
)

/-- Emits private `e1` combinator lemmas (`body`, `iter`) inside an irreducible `SubCombineE1` section. -/
macro "mk_cbd_e1_comb "
    bodyN:ident iterN:ident zeroN:ident halfN:ident copyN:ident
    subAtomN:ident cstId:ident cstOff:num scratchId:ident scratchOff:num
    stagOff:num dstBase:num prfBase:num x13A:num
    stagReg:ident nIters:num nMinus1:num : command => `(
  private theorem $bodyN {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      (rb0 : MachineRegs) {sp inPtr : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
      {post : BitVec 64 → SepProp}
      (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
      (hrStag : rb0.$stagReg = sp + BitVec.ofNat 64 $stagOff) (hr9 : rb0.x9 = inPtr)
      (hbs : bs.length = 128)
      (hNext : ∀ rbS' : MachineRegs,
        Reaches onExit (plSub.atomAddr ($subAtomN).id + 0x05d4#64)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn { rb0 with
              x10 := rb0.x8 + 1#64, x11 := 0x200#64, x12 := inPtr + 0x80#64,
              x13 := sp + BitVec.ofNat 64 ($stagOff + 0x100), x14 := sp + BitVec.ofNat 64 $x13A,
              pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
            $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
            cbdPoly32Slots sp $stagOff (PolyVec128 (neonCbd2Poly16 bs)) ∗
            ptsTo inPtr .full bs ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id)
        (CodeAtomLoaded $subAtomN plSub ∗
          regsOwn rb0 ∗ $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
          cbdUninit32 sp $stagOff ∗ ptsTo inPtr .full bs ∗ R) post := by
    have ht64 : (bs.take 64).length = 64 := by rw [List.length_take]; omega
    have hd64 : (bs.drop 64).length = 64 := by rw [List.length_drop]; omega
    have hp80 : (inPtr + 0x40#64) + 0x40#64 = inPtr + 0x80#64 := by rw [BitVec.add_assoc]; rfl
    refine Reaches.mono_pre (by sep_perm)
      (cbd_two_halves_generic (Cst := $cstId sp $cstOff) (Scratch := $scratchId sp $scratchOff)
        (Extra := AtomSep.emp) (inPtr := inPtr) (R := R)
        (mkInit := fun rbH => { rb0 with
          x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
          pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
        (mkH0 := fun rb0' => { rb0 with
          x10 := rb0.x8 + 1#64, x11 := 0x100#64, x12 := inPtr + 0x40#64,
          x13 := sp + BitVec.ofNat 64 $stagOff, x14 := sp + BitVec.ofNat 64 $x13A,
          pstate := subPState 0x100#64 0x200#64, fpsr := rb0'.fpsr, simd := rb0'.simd })
        (mkH1 := fun rb1' => { rb0 with
          x10 := rb0.x8 + 1#64, x11 := 0x200#64, x12 := inPtr + 0x80#64,
          x13 := sp + BitVec.ofNat 64 ($stagOff + 0x100), x14 := sp + BitVec.ofNat 64 $x13A,
          pstate := rb1'.pstate, fpsr := rb1'.fpsr, simd := rb1'.simd })
        hbs
        (fun R' h => $zeroN rb0 hsp hrsp hrStag hr9 h)
        (fun rbH R' h => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_frame; exact AtomSep.Entails.refl _)
          ($halfN ⟨0, by decide⟩
            ({ rb0 with x10 := rb0.x8 + 1#64, x11 := 0#64, x12 := inPtr,
                        pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
            (fun _ => 0#128) hsp hrsp hrStag rfl rfl ht64
            fun r => Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_perm) (h r)))
        (fun rb0' R' h => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; sep_frame; exact AtomSep.Entails.refl _)
          ($halfN ⟨1, by decide⟩
            ({ rb0 with x10 := rb0.x8 + 1#64, x11 := 0x100#64, x12 := inPtr + 0x40#64,
                        x13 := sp + BitVec.ofNat 64 $stagOff, x14 := sp + BitVec.ofNat 64 $x13A,
                        pstate := subPState 0x100#64 0x200#64, fpsr := rb0'.fpsr, simd := rb0'.simd })
            (fun _ => 0#128) hsp hrsp hrStag rfl rfl hd64
            fun r => Reaches.mono_pre (by dsimp only [Nat.reduceMul, Nat.reduceAdd]; rw [hp80]; sep_perm)
              (h { r with pstate := subPState 0x200#64 0x200#64 })))
        (fun rb1' => Reaches.mono_pre (by sep_perm) (hNext rb1')))

  private theorem $iterN {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      (iter : Fin $nIters) (rb0 : MachineRegs) {sp : BitVec 64} {bs : List (BitVec 8)} {R : SepProp}
      {post : BitVec 64 → SepProp}
      (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
      (hr19 : rb0.x19 = sp + BitVec.ofNat 64 $dstBase)
      (hrStag : rb0.$stagReg = sp + BitVec.ofNat 64 $stagOff)
      (hr8 : rb0.x8 = BitVec.ofNat 64 iter.val)
      (hr9 : rb0.x9 = sp + BitVec.ofNat 64 ($prfBase + 0x80 * iter.val)) (hbs : bs.length = 128)
      (hNext : ∀ rbC : MachineRegs,
        Reaches onExit (if iter.val < $nMinus1 then plSub.atomAddr ($subAtomN).id
                        else plSub.atomAddr ($subAtomN).id + 0x06a8#64)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn { rb0 with
              x8 := BitVec.ofNat 64 (iter.val + 1),
              x9 := sp + BitVec.ofNat 64 ($prfBase + 0x80 * (iter.val + 1)),
              x10 := BitVec.ofNat 64 (iter.val + 1),
              x11 := sp + BitVec.ofNat 64 ($dstBase + 0x200 * iter.val),
              x12 := sp + BitVec.ofNat 64 ($prfBase + 0x80 * (iter.val + 1)),
              x13 := sp + BitVec.ofNat 64 ($stagOff + 0x100),
              x14 := sp + BitVec.ofNat 64 $x13A,
              pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) (BitVec.ofNat 64 $nIters),
              fpsr := rbC.fpsr, simd := rbC.simd } ∗
            $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗ cbdUninit32 sp $stagOff ∗
            cbdPairsPts sp ($dstBase + 0x200 * iter.val) (PolyVec128 (neonCbd2Poly16 bs)) ∗
            ptsTo (sp + BitVec.ofNat 64 ($prfBase + 0x80 * iter.val)) .full bs ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id)
        (CodeAtomLoaded $subAtomN plSub ∗ regsOwn rb0 ∗
          $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗ cbdUninit32 sp $stagOff ∗
          cbdPairsUninit sp ($dstBase + 0x200 * iter.val) ∗
          ptsTo (sp + BitVec.ofNat 64 ($prfBase + 0x80 * iter.val)) .full bs ∗ R) post := by
    have hx10 : rb0.x8 + 1#64 = BitVec.ofNat 64 (iter.val + 1) := by rw [hr8, ← BitVec.ofNat_add]
    have hx12 : (sp + BitVec.ofNat 64 ($prfBase + 0x80 * iter.val)) + 0x80#64 =
        sp + BitVec.ofNat 64 ($prfBase + 0x80 * (iter.val + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add,
          show $prfBase + 0x80 * iter.val + 0x80 = $prfBase + 0x80 * (iter.val + 1) by omega]
    exact cbd_e1_iter_step
      (mkMid := fun rbB => { rb0 with
        x10 := BitVec.ofNat 64 (iter.val + 1), x11 := 0x200#64,
        x12 := sp + BitVec.ofNat 64 ($prfBase + 0x80 * (iter.val + 1)),
        x13 := sp + BitVec.ofNat 64 ($stagOff + 0x100), x14 := sp + BitVec.ofNat 64 $x13A,
        pstate := rbB.pstate, fpsr := rbB.fpsr, simd := rbB.simd })
      (mkOut := fun rbC => { rb0 with
        x8 := BitVec.ofNat 64 (iter.val + 1),
        x9 := sp + BitVec.ofNat 64 ($prfBase + 0x80 * (iter.val + 1)),
        x10 := BitVec.ofNat 64 (iter.val + 1),
        x11 := sp + BitVec.ofNat 64 ($dstBase + 0x200 * iter.val),
        x12 := sp + BitVec.ofNat 64 ($prfBase + 0x80 * (iter.val + 1)),
        x13 := sp + BitVec.ofNat 64 ($stagOff + 0x100), x14 := sp + BitVec.ofNat 64 $x13A,
        pstate := subPState (BitVec.ofNat 64 (iter.val + 1)) (BitVec.ofNat 64 $nIters),
        fpsr := rbC.fpsr, simd := rbC.simd })
      (fun R' h => $bodyN rb0 hsp hrsp hrStag hr9 hbs fun r => by rw [hx10, hx12]; exact h r)
      (fun rbB R' h => $copyN iter
        ({ rb0 with
          x10 := BitVec.ofNat 64 (iter.val + 1), x11 := 0x200#64,
          x12 := sp + BitVec.ofNat 64 ($prfBase + 0x80 * (iter.val + 1)),
          x13 := sp + BitVec.ofNat 64 ($stagOff + 0x100), x14 := sp + BitVec.ofNat 64 $x13A,
          pstate := rbB.pstate, fpsr := rbB.fpsr, simd := rbB.simd })
        (PolyVec128 (neonCbd2Poly16 bs)) hsp hrsp hr19 hr8 hr9 rfl h)
      hNext
)

/-- Emits private `e2` stepping lemmas (`partA`, `partB`, `half`) for any `e2` `cbd2` sub-atom
    (supports both `0x00d0..0x0614` and `0x0000..0x0544` layouts). -/
macro "mk_cbd_e2_steps "
    partA:ident partB:ident halfN:ident
    subAtomN:ident bytesN:ident atomId:num
    cstId:ident cstOff:num scratchId:ident scratchOff:num
    stagOff:num x10A:num x11A:num
    loopOff:num midOff:num brOff:num exitOff:num : command => `(
  set_option maxHeartbeats 400000 in
  set_option maxRecDepth 500000 in
  private theorem $partA {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp} {post : BitVec 64 → SepProp}
      (rb0 : MachineRegs) (hsp : sp.toNat % 16 = 0)
      (hrsp : rb0.sp = sp) (hr9 : rb0.x9 = curPtr) (hbs64 : bs64.length = 64)
      (hNext : ∀ rbS : MachineRegs,
        Reaches onExit (plSub.atomAddr ($subAtomN).id + BitVec.ofNat 64 $midOff)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
              (sp + BitVec.ofNat 64 $x10A) (sp + BitVec.ofNat 64 $x11A) bs64) ∗
            $cstId sp $cstOff ∗ ptsTo curPtr .full bs64 ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id + BitVec.ofNat 64 $loopOff)
        (CodeAtomLoaded $subAtomN plSub ∗
          regsOwn rb0 ∗ $cstId sp $cstOff ∗ ptsTo curPtr .full bs64 ∗ R) post := by
    have hrb : rb0 = { rb0 with sp := sp, x9 := curPtr } := by cases rb0; simp_all
    dsimp only [$subAtomN:term]; rw [hrb]; dsimp only [$cstId:term, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
    try simp only [BitVec.add_zero]
    ntt768_chunk_steps to $midOff
    bupd_match_state [$cstId] (fun rbS =>
      CodeAtomLoaded (subAtom $atomId $bytesN) plSub ∗
        regsOwn (cbdE2PartARegs rb0 rbS (curPtr + 0x40#64)
          (sp + BitVec.ofNat 64 $x10A) (sp + BitVec.ofNat 64 $x11A) bs64) ∗
        $cstId sp $cstOff ∗ ptsTo curPtr .full bs64 ∗ R)
    rotate_right 1
    · exact hNext _
    · unfold cbdE2PartARegs; rw [hrsp]; rfl
    all_goals rfl

  set_option maxHeartbeats 800000 in
  set_option maxRecDepth 500000 in
  private theorem $partB {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      (half : Fin 2) {sp nextPtr : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
      (rb0 rbSA : MachineRegs) (bs64 : List (BitVec 8)) (initH : Fin 16 → BitVec 128)
      (hsp : sp.toNat % 16 = 0)
      (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 $stagOff)
      (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val))
      (hNext : ∀ rbSB : MachineRegs,
        Reaches onExit (plSub.atomAddr ($subAtomN).id +
            if half.val = 0 then BitVec.ofNat 64 $loopOff else BitVec.ofNat 64 $exitOff)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn { rb0 with
              x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := nextPtr,
              x10 := sp + BitVec.ofNat 64 ($stagOff + 0x100 * half.val),
              x11 := sp + BitVec.ofNat 64 $x10A,
              pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
              fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
            $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
            cbdHalfSlots sp ($stagOff + 0x100 * half.val) (hwCbd2OutVec bs64) ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id + BitVec.ofNat 64 $midOff)
        (CodeAtomLoaded $subAtomN plSub ∗
          regsOwn (cbdE2PartARegs rb0 rbSA nextPtr
            (sp + BitVec.ofNat 64 $x10A) (sp + BitVec.ofNat 64 $x11A) bs64) ∗
          $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
          cbdHalfSlots sp ($stagOff + 0x100 * half.val) initH ∗ R) post := by
    let x8In := BitVec.ofNat 64 (0x100 * half.val)
    let x8Out := BitVec.ofNat 64 (0x100 * (half.val + 1))
    let dstOff := $stagOff + 0x100 * half.val
    rcases fin2_cases half with hHalf | hHalf <;> subst hHalf
    all_goals
      dsimp only [x8In, x8Out, dstOff, Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat] at *
      have hrb : rb0 = { rb0 with sp := sp, x19 := sp + BitVec.ofNat 64 $stagOff, x8 := x8In } := by
        cases rb0; simp_all [x8In]
      dsimp only [$subAtomN:term]; unfold cbdE2PartARegs; rw [hrb]
      dsimp only [x8In, $cstId:term, $scratchId:term, cbdHalfSlots, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
      ntt768_chunk_steps to $brOff
      bupd_match_state [$cstId, $scratchId, cbdHalfSlots] (fun rbSB =>
        CodeAtomLoaded (subAtom $atomId $bytesN) plSub ∗
          regsOwn { rb0 with
            x8 := x8Out, x9 := nextPtr,
            x10 := sp + BitVec.ofNat 64 dstOff, x11 := sp + BitVec.ofNat 64 $x10A,
            pstate := subPState x8Out 0x200#64, fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
          $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
          cbdHalfSlots sp dstOff (hwCbd2OutVec bs64) ∗ R)
      rotate_right 1
      · dsimp only [x8Out, dstOff, Nat.mul_zero, Nat.add_zero,
          Nat.reduceMul, Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
        sym_branch hbr
        dsimp only [$subAtomN:term, Nat.reduceEqDiff, ↓reduceIte, BitVec.ofNat_eq_ofNat] at hNext ⊢
        try simp only [BitVec.add_zero] at hNext ⊢
        refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
        subst hr; exact Entails.refl _
      close_bupd_eqs

  private theorem $halfN {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      (half : Fin 2) {sp curPtr : BitVec 64} {bs64 : List (BitVec 8)} {R : SepProp}
      {post : BitVec 64 → SepProp}
      (rb0 : MachineRegs) (initH : Fin 16 → BitVec 128) (hsp : sp.toNat % 16 = 0)
      (hrsp : rb0.sp = sp) (hr19 : rb0.x19 = sp + BitVec.ofNat 64 $stagOff)
      (hr8 : rb0.x8 = BitVec.ofNat 64 (0x100 * half.val)) (hr9 : rb0.x9 = curPtr)
      (hbs64 : bs64.length = 64)
      (hNext : ∀ rbSB : MachineRegs,
        Reaches onExit (plSub.atomAddr ($subAtomN).id +
            if half.val = 0 then BitVec.ofNat 64 $loopOff else BitVec.ofNat 64 $exitOff)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn { rb0 with
              x8 := BitVec.ofNat 64 (0x100 * (half.val + 1)), x9 := curPtr + 0x40#64,
              x10 := sp + BitVec.ofNat 64 ($stagOff + 0x100 * half.val),
              x11 := sp + BitVec.ofNat 64 $x10A,
              pstate := subPState (BitVec.ofNat 64 (0x100 * (half.val + 1))) 0x200#64,
              fpsr := rbSB.fpsr, simd := rbSB.simd } ∗
            $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
            cbdHalfSlots sp ($stagOff + 0x100 * half.val) (hwCbd2OutVec bs64) ∗
            ptsTo curPtr .full bs64 ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id + BitVec.ofNat 64 $loopOff)
        (CodeAtomLoaded $subAtomN plSub ∗
          regsOwn rb0 ∗ $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
          cbdHalfSlots sp ($stagOff + 0x100 * half.val) initH ∗
          ptsTo curPtr .full bs64 ∗ R) post := by
    refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
      ($partA rb0 hsp hrsp hr9 hbs64 fun rbSA =>
        Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
          ($partB half rb0 rbSA bs64 initH hsp hrsp hr19 hr8 fun rbSB =>
            Reaches.mono_pre (by sep_perm) (hNext rbSB)))
)

/-- Emits private `e2_zero` + `e2_cbd2_sub` for the 3 `0x00d0..0x0614` `e2` routines. -/
macro "mk_cbd_e2_zero_comb "
    zeroN:ident subN:ident halfN:ident
    subAtomN:ident bytesN:ident atomId:num
    cstId:ident cstOff:num scratchId:ident scratchOff:num
    stagOff:num x10A:num prfOff:num copyOff:num : command => `(
  set_option maxHeartbeats 400000 in
  set_option maxRecDepth 500000 in
  private theorem $zeroN {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
      {post : BitVec 64 → SepProp}
      (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
      (hr19 : rb0.x19 = sp + BitVec.ofNat 64 $stagOff) (hp : prfE2.length = 128)
      (hNext : ∀ rbH : MachineRegs,
        Reaches onExit (plSub.atomAddr ($subAtomN).id + 0x00d0#64)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn { rb0 with
              x8 := 0#64, x9 := sp + BitVec.ofNat 64 $copyOff,
              pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
            cbdHalfSlots sp $stagOff (fun _ => 0#128) ∗
            cbdHalfSlots sp ($stagOff + 0x100) (fun _ => 0#128) ∗
            ptsTo (sp + BitVec.ofNat 64 $copyOff) .full (prfE2.take 64) ∗
            ptsTo (sp + BitVec.ofNat 64 ($copyOff + 0x40)) .full (prfE2.drop 64) ∗
            ptsTo (sp + BitVec.ofNat 64 $prfOff) .full prfE2 ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id)
        (CodeAtomLoaded $subAtomN plSub ∗ regsOwn rb0 ∗
          cbdUninit32 sp $stagOff ∗ cbdUninit8 sp $copyOff ∗
          ptsTo (sp + BitVec.ofNat 64 $prfOff) .full prfE2 ∗ R) post := by
    have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
    have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
    have hrb : rb0 = { rb0 with sp := sp, x19 := sp + BitVec.ofNat 64 $stagOff } := by cases rb0; simp_all
    dsimp only [$subAtomN:term]
    rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 $prfOff) .full hp,
        show (sp + BitVec.ofNat 64 $prfOff) + 0x40#64 = sp + BitVec.ofNat 64 ($prfOff + 0x40) by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add],
        ← cbdBs64Slots_eq_ptsTo sp $prfOff ht64, ← cbdBs64Slots_eq_ptsTo sp ($prfOff + 0x40) hd64, hrb]
    unfold cbdUninit32 cbdUninit8 cbdBs64Slots
    dsimp only [Nat.reduceAdd, BitVec.ofNat_eq_ofNat]
    ntt768_chunk_steps to 0x00d0
    bupd_match_state [cbdHalfSlots, cbdBs64Slots] (fun rbH =>
      CodeAtomLoaded (subAtom $atomId $bytesN) plSub ∗
        regsOwn { rb0 with
          x8 := 0#64, x9 := sp + BitVec.ofNat 64 $copyOff,
          pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd } ∗
        cbdHalfSlots sp $stagOff (fun _ => 0#128) ∗
        cbdHalfSlots sp ($stagOff + 0x100) (fun _ => 0#128) ∗
        cbdBs64Slots sp $copyOff (prfE2.take 64) ∗
        cbdBs64Slots sp ($copyOff + 0x40) (prfE2.drop 64) ∗
        cbdBs64Slots sp $prfOff (prfE2.take 64) ∗
        cbdBs64Slots sp ($prfOff + 0x40) (prfE2.drop 64) ∗ R)
    rotate_right 1
    · rw [cbdBs64Slots_eq_ptsTo sp $copyOff ht64, cbdBs64Slots_eq_ptsTo sp ($copyOff + 0x40) hd64,
          cbdBs64Slots_eq_ptsTo sp $prfOff ht64, cbdBs64Slots_eq_ptsTo sp ($prfOff + 0x40) hd64]
      refine pass_hNext fun r hr => Reaches.mono_pre ?_ (hNext r)
      subst hr; dsimp only [$subAtomN:term]
      rw [ptsTo_split128_64 (sp + BitVec.ofNat 64 $prfOff) .full hp,
          show (sp + BitVec.ofNat 64 $prfOff) + 0x40#64 = sp + BitVec.ofNat 64 ($prfOff + 0x40) by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add]]
      sep_perm
    close_bupd_eqs

  private theorem $subN {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
      (rb0 : MachineRegs) {sp : BitVec 64} {prfE2 : List (BitVec 8)} {R : SepProp}
      {post : BitVec 64 → SepProp}
      (hsp : sp.toNat % 16 = 0) (hrsp : rb0.sp = sp)
      (hr19 : rb0.x19 = sp + BitVec.ofNat 64 $stagOff) (hp : prfE2.length = 128)
      (hNext : ∀ rbS' : MachineRegs,
        Reaches onExit (plSub.atomAddr ($subAtomN).id + 0x0614#64)
          (CodeAtomLoaded $subAtomN plSub ∗
            regsOwn { rb0 with
              x8 := 0x200#64, x9 := sp + BitVec.ofNat 64 ($copyOff + 0x80),
              x10 := sp + BitVec.ofNat 64 ($stagOff + 0x100), x11 := sp + BitVec.ofNat 64 $x10A,
              pstate := rbS'.pstate, fpsr := rbS'.fpsr, simd := rbS'.simd } ∗
            $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
            cbdPoly32Slots sp $stagOff (PolyVec128 (neonCbd2Poly16 prfE2)) ∗
            ptsTo (sp + BitVec.ofNat 64 $copyOff) .full prfE2 ∗
            ptsTo (sp + BitVec.ofNat 64 $prfOff) .full prfE2 ∗ R) post) :
      Reaches onExit (plSub.atomAddr ($subAtomN).id)
        (CodeAtomLoaded $subAtomN plSub ∗
          regsOwn rb0 ∗ $cstId sp $cstOff ∗ $scratchId sp $scratchOff ∗
          cbdUninit32 sp $stagOff ∗ cbdUninit8 sp $copyOff ∗
          ptsTo (sp + BitVec.ofNat 64 $prfOff) .full prfE2 ∗ R) post := by
    have ht64 : (prfE2.take 64).length = 64 := by rw [List.length_take]; omega
    have hd64 : (prfE2.drop 64).length = 64 := by rw [List.length_drop]; omega
    have ha0 : (sp + BitVec.ofNat 64 $copyOff) + 0x40#64 = sp + BitVec.ofNat 64 ($copyOff + 0x40) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have ha1 : (sp + BitVec.ofNat 64 ($copyOff + 0x40)) + 0x40#64 = sp + BitVec.ofNat 64 ($copyOff + 0x80) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine Reaches.mono_pre (by sep_frame; exact AtomSep.Entails.refl _)
      ($zeroN rb0 hsp hrsp hr19 hp fun rbH => ?_)
    refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero]; sep_frame; exact AtomSep.Entails.refl _)
      ($halfN ⟨0, by decide⟩
        ({ rb0 with x8 := 0#64, x9 := sp + BitVec.ofNat 64 $copyOff,
                    pstate := rbH.pstate, fpsr := rbH.fpsr, simd := rbH.simd })
        (fun _ => 0#128) hsp hrsp hr19 rfl rfl ht64 fun rbSB0 => ?_)
    refine Reaches.mono_pre (by dsimp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd]; rw [ha0]; sep_frame; exact AtomSep.Entails.refl _)
      ($halfN ⟨1, by decide⟩
        ({ rb0 with x8 := 0x100#64, x9 := sp + BitVec.ofNat 64 ($copyOff + 0x40),
                    x10 := sp + BitVec.ofNat 64 $stagOff, x11 := sp + BitVec.ofNat 64 $x10A,
                    pstate := subPState 0x100#64 0x200#64, fpsr := rbSB0.fpsr, simd := rbSB0.simd })
        (fun _ => 0#128) hsp hrsp hr19 rfl rfl hd64 fun rbSB1 => ?_)
    refine Reaches.mono_pre ?_ (hNext { rbSB1 with pstate := subPState 0x200#64 0x200#64 })
    dsimp only [Nat.reduceMul, Nat.reduceAdd]
    rw [ha1, ← cbdHalves_eq_poly32Slots sp $stagOff,
        ptsTo_split128_64 (sp + BitVec.ofNat 64 $copyOff) .full hp, ha0]
    sep_perm
)

end LibsignalBinary.Proofs.Crypto.MlKem.AutoCbdMacros
