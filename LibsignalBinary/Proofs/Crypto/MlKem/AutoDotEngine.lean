/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine -- proof-setup: allow-public-import

/-!
# Unified 4-Iteration Kyber-1024 NEON Dot-Product Engine (`AutoDotEngine`)

Provides the shared 4-quarter `mul` driver (`step_dot_mul_4quarters`) and complete 4-iteration
dot-product loop drivers for memory-accumulated (`step_dot4_mem_full`) and hybrid
register/spill-accumulated (`step_dot4_hybrid_full`) Kyber-1024 dot products (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoDotEngine

open Arm64.Process (ProcessOutcome)
open AtomSep (
  Dfrac SepProp Reaches regsOwn MachineRegs ptsTo ptsToUninit subPState
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open CryptoGames.MLKEM (Poly Poly16 zeroPoly neonPolyNttMul16 vecDotNtt bytesToPoly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv polyAdd16 neonVecDotNtt4_spec
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (zetaAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024FwdBase (
  poly32Bytes poly32Bytes_length poly32Bytes_polyVec128_bytesToPoly16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Dot0 (
  reaches_with_scratch512 reaches_restore_scratch512
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024DotCommon (
  SubLink reaches_dupl_br_subAtom
  reaches_enter_named_subAtom_zetaQ reaches_exit_named_subAtom_zetaQ
  polyQ0Bytes polyQ1Bytes polyQ2Bytes polyQ3Bytes ptsTo_poly32Bytes_quarters
  zetaQ0Bytes zetaQ1Bytes zetaQ2Bytes zetaQ3Bytes zetaQuartersSep
  neonDot4Poly16 zeroPoly16 replicate512_eq_poly32Bytes_zeroPoly16
  dot4_accum_from_zero bytesToPoly16_poly32Bytes_dot4
  HybridZeroRegs HybridAccRegs hybridAccRegs_of_zero
  spill13Bytes replicate208_eq_spill13Bytes_zeroPoly16 reaches_restore_spill208
)

/-- Generic 4-quarter NEON `poly_basemul` driver across `q0..q3` of a `512`-byte polynomial. -/
theorem step_dot_mul_4quarters
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {parentAtom mulAtom : CodeAtom} {idx start len endOff plen : Nat} {bs : List (BitVec 8)}
    {aCur bCur sBase : BitVec 64} {dA dB : Dfrac} {a b : Poly16}
    {rb0 : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (Step : MachineRegs → MachineRegs → Prop)
    (QState : Nat → MachineRegs → Prop)
    (hSubEq : mulAtom = Ntt1024Base.subAtom idx bs)
    (hParLen : parentAtom.bytes.length = plen)
    (hBs : bs = (parentAtom.bytes.drop start).take len)
    (hEnd : start + len = endOff)
    (hTrans : ∀ {x y z}, Step x y → Step y z → Step x z)
    (hQ0Init : QState 0 rb0)
    (hQ0 : ∀ (plMul : LinkPlacement) (rb : MachineRegs) (R' : SepProp),
      QState 0 rb →
      (∀ rb1 : MachineRegs, Step rb rb1 → QState 1 rb1 →
        Reaches onExit (plMul.atomAddr mulAtom.id + 0#64)
          (CodeAtomLoaded mulAtom plMul ∗ regsOwn rb1 ∗
           ptsTo (pl.atomAddr zetaAtom.id + 0x80#64) .discarded zetaQ0Bytes ∗
           ptsTo aCur dA (polyQ0Bytes (PolyVec128 a)) ∗
           ptsTo bCur dB (polyQ0Bytes (PolyVec128 b)) ∗
           ptsTo sBase .full (polyQ0Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R') post) →
      Reaches onExit (plMul.atomAddr mulAtom.id + 0#64)
        (CodeAtomLoaded mulAtom plMul ∗ regsOwn rb ∗
         ptsTo (pl.atomAddr zetaAtom.id + 0x80#64) .discarded zetaQ0Bytes ∗
         ptsTo aCur dA (polyQ0Bytes (PolyVec128 a)) ∗
         ptsTo bCur dB (polyQ0Bytes (PolyVec128 b)) ∗
         ptsTo sBase .full (polyQ0Bytes (fun _ => 0#128)) ∗ R') post)
    (hQ1 : ∀ (plMul : LinkPlacement) (rb : MachineRegs) (R' : SepProp),
      Step rb0 rb → QState 1 rb →
      (∀ rb1 : MachineRegs, Step rb rb1 → QState 2 rb1 →
        Reaches onExit (plMul.atomAddr mulAtom.id + 0#64)
          (CodeAtomLoaded mulAtom plMul ∗ regsOwn rb1 ∗
           ptsTo (pl.atomAddr zetaAtom.id + 0xa0#64) .discarded zetaQ1Bytes ∗
           ptsTo (aCur + 0x80#64) dA (polyQ1Bytes (PolyVec128 a)) ∗
           ptsTo (bCur + 0x80#64) dB (polyQ1Bytes (PolyVec128 b)) ∗
           ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R') post) →
      Reaches onExit (plMul.atomAddr mulAtom.id + 0#64)
        (CodeAtomLoaded mulAtom plMul ∗ regsOwn rb ∗
         ptsTo (pl.atomAddr zetaAtom.id + 0xa0#64) .discarded zetaQ1Bytes ∗
         ptsTo (aCur + 0x80#64) dA (polyQ1Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x80#64) dB (polyQ1Bytes (PolyVec128 b)) ∗
         ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (fun _ => 0#128)) ∗ R') post)
    (hQ2 : ∀ (plMul : LinkPlacement) (rb : MachineRegs) (R' : SepProp),
      Step rb0 rb → QState 2 rb →
      (∀ rb1 : MachineRegs, Step rb rb1 → QState 3 rb1 →
        Reaches onExit (plMul.atomAddr mulAtom.id + 0#64)
          (CodeAtomLoaded mulAtom plMul ∗ regsOwn rb1 ∗
           ptsTo (pl.atomAddr zetaAtom.id + 0xc0#64) .discarded zetaQ2Bytes ∗
           ptsTo (aCur + 0x100#64) dA (polyQ2Bytes (PolyVec128 a)) ∗
           ptsTo (bCur + 0x100#64) dB (polyQ2Bytes (PolyVec128 b)) ∗
           ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R') post) →
      Reaches onExit (plMul.atomAddr mulAtom.id + 0#64)
        (CodeAtomLoaded mulAtom plMul ∗ regsOwn rb ∗
         ptsTo (pl.atomAddr zetaAtom.id + 0xc0#64) .discarded zetaQ2Bytes ∗
         ptsTo (aCur + 0x100#64) dA (polyQ2Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x100#64) dB (polyQ2Bytes (PolyVec128 b)) ∗
         ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (fun _ => 0#128)) ∗ R') post)
    (hQ3 : ∀ (plMul : LinkPlacement) (rb : MachineRegs) (R' : SepProp),
      Step rb0 rb → QState 3 rb →
      (∀ rb1 : MachineRegs, Step rb rb1 →
        Reaches onExit (plMul.atomAddr mulAtom.id + BitVec.ofNat 64 len)
          (CodeAtomLoaded mulAtom plMul ∗ regsOwn rb1 ∗
           ptsTo (pl.atomAddr zetaAtom.id + 0xe0#64) .discarded zetaQ3Bytes ∗
           ptsTo (aCur + 0x180#64) dA (polyQ3Bytes (PolyVec128 a)) ∗
           ptsTo (bCur + 0x180#64) dB (polyQ3Bytes (PolyVec128 b)) ∗
           ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ R') post) →
      Reaches onExit (plMul.atomAddr mulAtom.id + 0#64)
        (CodeAtomLoaded mulAtom plMul ∗ regsOwn rb ∗
         ptsTo (pl.atomAddr zetaAtom.id + 0xe0#64) .discarded zetaQ3Bytes ∗
         ptsTo (aCur + 0x180#64) dA (polyQ3Bytes (PolyVec128 a)) ∗
         ptsTo (bCur + 0x180#64) dB (polyQ3Bytes (PolyVec128 b)) ∗
         ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (fun _ => 0#128)) ∗ R') post)
    (hCont : ∀ rb4 : MachineRegs, Step rb0 rb4 →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 endOff)
        (CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb4 ∗
         (ptsTo aCur dA (poly32Bytes (PolyVec128 a)) ∗
          ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
          ptsTo sBase .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗ Rest)) post)
    (hlen4 : len % 4 = 0 := by decide +kernel)
    (hstart4 : start % 4 = 0 := by decide +kernel)
    (halign : Nat.max parentAtom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : start + len ≤ plen := by decide +kernel)
    (hrel : parentAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true :=
      by decide +kernel) :
    Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb0 ∗
       (ptsTo aCur dA (poly32Bytes (PolyVec128 a)) ∗
        ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
        ptsTo sBase .full (poly32Bytes (fun _ => 0#128)) ∗ Rest)) post := by
  refine reaches_enter_named_subAtom_zetaQ mulAtom hSubEq (start := start) (len := len)
    hParLen hBs (fun plMul hlinkMul => ?_) hlen4 hstart4 halign hbnd hrel
  let cMul := CodeAtomLoaded mulAtom plMul
  let zb := pl.atomAddr zetaAtom.id
  let z0 := ptsTo (zb + 0x80#64) .discarded zetaQ0Bytes
  let z1 := ptsTo (zb + 0xa0#64) .discarded zetaQ1Bytes
  let z2 := ptsTo (zb + 0xc0#64) .discarded zetaQ2Bytes
  let z3 := ptsTo (zb + 0xe0#64) .discarded zetaQ3Bytes
  let aQ0 := ptsTo aCur dA (polyQ0Bytes (PolyVec128 a))
  let aQ1 := ptsTo (aCur + 0x80#64) dA (polyQ1Bytes (PolyVec128 a))
  let aQ2 := ptsTo (aCur + 0x100#64) dA (polyQ2Bytes (PolyVec128 a))
  let aQ3 := ptsTo (aCur + 0x180#64) dA (polyQ3Bytes (PolyVec128 a))
  let bQ0 := ptsTo bCur dB (polyQ0Bytes (PolyVec128 b))
  let bQ1 := ptsTo (bCur + 0x80#64) dB (polyQ1Bytes (PolyVec128 b))
  let bQ2 := ptsTo (bCur + 0x100#64) dB (polyQ2Bytes (PolyVec128 b))
  let bQ3 := ptsTo (bCur + 0x180#64) dB (polyQ3Bytes (PolyVec128 b))
  let sZ0 := ptsTo sBase .full (polyQ0Bytes (fun _ => 0#128))
  let sZ1 := ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (fun _ => 0#128))
  let sZ2 := ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (fun _ => 0#128))
  let sZ3 := ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (fun _ => 0#128))
  let prod := neonPolyNttMul16 a b
  let sP0 := ptsTo sBase .full (polyQ0Bytes (PolyVec128 prod))
  let sP1 := ptsTo (sBase + 0x80#64) .full (polyQ1Bytes (PolyVec128 prod))
  let sP2 := ptsTo (sBase + 0x100#64) .full (polyQ2Bytes (PolyVec128 prod))
  let sP3 := ptsTo (sBase + 0x180#64) .full (polyQ3Bytes (PolyVec128 prod))
  let tail := CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ Rest
  dsimp only [zetaQuartersSep]
  rw [ptsTo_poly32Bytes_quarters aCur, ptsTo_poly32Bytes_quarters bCur,
      ptsTo_poly32Bytes_quarters sBase]
  refine Reaches.mono_pre (by dsimp only [tail]; sep_perm)
    (hQ0 plMul rb0 (z1 ∗ z2 ∗ z3 ∗ aQ1 ∗ aQ2 ∗ aQ3 ∗ bQ1 ∗ bQ2 ∗ bQ3 ∗ sZ1 ∗ sZ2 ∗ sZ3 ∗ tail) hQ0Init
      fun rb1 h1 hq1 => ?_)
  refine Reaches.mono_pre (by sep_perm)
    (hQ1 plMul rb1 (z0 ∗ z2 ∗ z3 ∗ aQ0 ∗ aQ2 ∗ aQ3 ∗ bQ0 ∗ bQ2 ∗ bQ3 ∗ sP0 ∗ sZ2 ∗ sZ3 ∗ tail) h1 hq1
      fun rb2 h2 hq2 => ?_)
  have h12 := hTrans h1 h2
  refine Reaches.mono_pre (by sep_perm)
    (hQ2 plMul rb2 (z0 ∗ z1 ∗ z3 ∗ aQ0 ∗ aQ1 ∗ aQ3 ∗ bQ0 ∗ bQ1 ∗ bQ3 ∗ sP0 ∗ sP1 ∗ sZ3 ∗ tail) h12 hq2
      fun rb3 h3 hq3 => ?_)
  have h13 := hTrans h12 h3
  refine Reaches.mono_pre (by sep_perm)
    (hQ3 plMul rb3 (z0 ∗ z1 ∗ z2 ∗ aQ0 ∗ aQ1 ∗ aQ2 ∗ bQ0 ∗ bQ1 ∗ bQ2 ∗ sP0 ∗ sP1 ∗ sP2 ∗ tail) h13 hq3
      fun rb4 h4 => ?_)
  have h14 := hTrans h13 h4
  refine Reaches.mono_pre
    (P' := cMul ∗ regsOwn rb4 ∗ zetaQuartersSep zb ∗
      CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗
      (ptsTo aCur dA (poly32Bytes (PolyVec128 a)) ∗
       ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
       ptsTo sBase .full (poly32Bytes (PolyVec128 prod)) ∗ Rest))
    (by
      rw [ptsTo_poly32Bytes_quarters aCur, ptsTo_poly32Bytes_quarters bCur,
          ptsTo_poly32Bytes_quarters sBase]
      unfold zetaQuartersSep; dsimp only [tail]; sep_perm)
    (reaches_exit_named_subAtom_zetaQ mulAtom hSubEq hlinkMul (endOff := endOff) hEnd
      (hCont rb4 h14))

/-- Complete 4-iteration memory-accumulated Kyber-1024 dot-product driver (`u` rows). -/
theorem step_dot4_mem_full
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {parentAtom brAtom : CodeAtom} {idx start brOff endOff plen : Nat} {brBs : List (BitVec 8)}
    {scratchOff : BitVec 64}
    {aBase bBase accPtr : BitVec 64} {dA dB : Dfrac}
    {a0Bs a1Bs a2Bs a3Bs b0Bs b1Bs b2Bs b3Bs : List (BitVec 8)}
    {fa fb : Array Poly} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (Post : MachineRegs → BitVec 64 → BitVec 64 → MachineRegs → Prop)
    (Inv : MachineRegs → BitVec 64 → BitVec 64 → Prop)
    (hBrEq : brAtom = Ntt1024Base.subAtom idx brBs)
    (hParLen : parentAtom.bytes.length = plen)
    (hBrBs : brBs = (parentAtom.bytes.drop brOff).take 4)
    (hPostTrans : ∀ {x y z b1 m1 b2 m2}, Post x b1 m1 y → Post y b2 m2 z → Post x b2 m2 z)
    (hInvInit : Inv rb bBase 0#64)
    (hInvAdv : ∀ {rb1 bCur mCur}, Inv rb bBase 0#64 → Post rb bCur mCur rb1 → Inv rb1 bCur mCur)
    (hIter : ∀ {bCur mOff : BitVec 64} {a b acc : Poly16} {sInit : Fin 32 → BitVec 128}
      {rbI : MachineRegs} {R' : SepProp},
      Inv rbI bCur mOff →
      (∀ rb' : MachineRegs,
        Post rbI (bCur + 0x200#64) (mOff + 0x200#64) rb' →
        rb'.pstate = subPState (mOff + 0x200#64) 0x800#64 →
        Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 brOff)
          (CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
           ptsTo (aBase + mOff) dA (poly32Bytes (PolyVec128 a)) ∗
           ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
           ptsTo accPtr .full (poly32Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
           ptsTo (rb'.sp + scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗
           R') post) →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)
        (CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rbI ∗
         ptsTo (aBase + mOff) dA (poly32Bytes (PolyVec128 a)) ∗
         ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
         ptsTo accPtr .full (poly32Bytes (PolyVec128 acc)) ∗
         ptsTo (rbI.sp + scratchOff) .full (poly32Bytes sInit) ∗ R') post)
    (hBrBack : ∀ {plBr : LinkPlacement} {mNext : BitVec 64} {rbI : MachineRegs} {P : SepProp},
      SubLink parentAtom pl brOff plBr →
      rbI.pstate = subPState mNext 0x800#64 →
      (mNext = 0x200#64 ∨ mNext = 0x400#64 ∨ mNext = 0x600#64) →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)
        (CodeAtomLoaded brAtom plBr ∗ regsOwn rbI ∗ P) post →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 brOff)
        (CodeAtomLoaded brAtom plBr ∗ regsOwn rbI ∗ P) post)
    (hBrExit : ∀ {plBr : LinkPlacement} {rbI : MachineRegs} {P : SepProp},
      SubLink parentAtom pl brOff plBr →
      rbI.pstate = subPState 0x800#64 0x800#64 →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 endOff)
        (regsOwn rbI ∗ P) post →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 brOff)
        (CodeAtomLoaded brAtom plBr ∗ regsOwn rbI ∗ P) post)
    (ha0 : a0Bs.length = 512) (ha1 : a1Bs.length = 512)
    (ha2 : a2Bs.length = 512) (ha3 : a3Bs.length = 512)
    (hb0 : b0Bs.length = 512) (hb1 : b1Bs.length = 512)
    (hb2 : b2Bs.length = 512) (hb3 : b3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a0Bs))
    (ha1_b : PolyBounded16 4095 (bytesToPoly16 a1Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a2Bs))
    (ha3_b : PolyBounded16 4095 (bytesToPoly16 a3Bs))
    (hb0_b : PolyBounded16 4095 (bytesToPoly16 b0Bs))
    (hb1_b : PolyBounded16 4095 (bytesToPoly16 b1Bs))
    (hb2_b : PolyBounded16 4095 (bytesToPoly16 b2Bs))
    (hb3_b : PolyBounded16 4095 (bytesToPoly16 b3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a0Bs) (fa.getD 0 zeroPoly))
    (ha1_r : PolyRepresents (bytesToPoly16 a1Bs) (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a2Bs) (fa.getD 2 zeroPoly))
    (ha3_r : PolyRepresents (bytesToPoly16 a3Bs) (fa.getD 3 zeroPoly))
    (hb0_r : PolyRepresents (bytesToPoly16 b0Bs) (fb.getD 0 zeroPoly))
    (hb1_r : PolyRepresents (bytesToPoly16 b1Bs) (fb.getD 1 zeroPoly))
    (hb2_r : PolyRepresents (bytesToPoly16 b2Bs) (fb.getD 2 zeroPoly))
    (hb3_r : PolyRepresents (bytesToPoly16 b3Bs) (fb.getD 3 zeroPoly))
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      Post rb (bBase + 0x800#64) 0x800#64 rb' →
      outBs.length = 512 →
      bytesToPoly16 outBs =
        neonDot4Poly16 (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs)
          (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs)
          (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs)
          (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs) →
      PolyBounded16 8704 (bytesToPoly16 outBs) →
      PolyRepresentsMontInv (bytesToPoly16 outBs) (vecDotNtt 4 fa fb) →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 endOff)
        (CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
         ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
         ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
         ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
          ptsTo accPtr .full outBs ∗ ptsToUninit (rb'.sp + scratchOff) 512 ∗ R) post)
    (hstart4 : brOff % 4 = 0 := by decide +kernel)
    (halign : Nat.max parentAtom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : brOff + 4 ≤ plen := by decide +kernel)
    (hrel : parentAtom.relocs.all (fun r => decide (r.offset < brOff ∨ brOff + 4 ≤ r.offset)) = true :=
      by decide +kernel) :
    Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo accPtr .full (List.replicate 512 0#8) ∗ ptsToUninit (rb.sp + scratchOff) 512 ∗ R)
      post := by
  refine reaches_dupl_br_subAtom brAtom hBrEq (brOff := brOff) hParLen hBrBs
    (fun plBr hlinkBr => ?_) hstart4 halign hbnd hrel
  let cOuter := CodeAtomLoaded brAtom plBr
  let cMain := CodeAtomLoaded parentAtom pl
  let rZeta := RODataAtomLoaded zetaAtom pl
  let pA0 := ptsTo aBase dA a0Bs
  let pA1 := ptsTo (aBase + 0x200#64) dA a1Bs
  let pA2 := ptsTo (aBase + 0x400#64) dA a2Bs
  let pA3 := ptsTo (aBase + 0x600#64) dA a3Bs
  let pB0 := ptsTo bBase dB b0Bs
  let pB1 := ptsTo (bBase + 0x200#64) dB b1Bs
  let pB2 := ptsTo (bBase + 0x400#64) dB b2Bs
  let pB3 := ptsTo (bBase + 0x600#64) dB b3Bs
  refine Reaches.mono_pre
    (P' := ptsToUninit (rb.sp + scratchOff) 512 ∗
      (cOuter ∗ cMain ∗ rZeta ∗ regsOwn rb ∗
       pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗
       ptsTo accPtr .full (List.replicate 512 0#8) ∗ R))
    (by dsimp only [cOuter, cMain, rZeta, pA0, pA1, pA2, pA3, pB0, pB1, pB2, pB3]; sep_perm)
    (reaches_with_scratch512 fun sInit => ?_)
  have ha0_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha0).symm
  have ha1_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha1).symm
  have ha2_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha2).symm
  have ha3_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha3).symm
  have hb0_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb0).symm
  have hb1_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb1).symm
  have hb2_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb2).symm
  have hb3_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb3).symm
  dsimp only [pA0, pA1, pA2, pA3, pB0, pB1, pB2, pB3]
  rw [ha0_eq, ha1_eq, ha2_eq, ha3_eq, hb0_eq, hb1_eq, hb2_eq, hb3_eq,
      replicate512_eq_poly32Bytes_zeroPoly16]
  let a0 := bytesToPoly16 a0Bs; let a1 := bytesToPoly16 a1Bs
  let a2 := bytesToPoly16 a2Bs; let a3 := bytesToPoly16 a3Bs
  let b0 := bytesToPoly16 b0Bs; let b1 := bytesToPoly16 b1Bs
  let b2 := bytesToPoly16 b2Bs; let b3 := bytesToPoly16 b3Bs
  let qA0 := ptsTo (aBase + 0#64) dA (poly32Bytes (PolyVec128 a0))
  let qA1 := ptsTo (aBase + 0x200#64) dA (poly32Bytes (PolyVec128 a1))
  let qA2 := ptsTo (aBase + 0x400#64) dA (poly32Bytes (PolyVec128 a2))
  let qA3 := ptsTo (aBase + 0x600#64) dA (poly32Bytes (PolyVec128 a3))
  let qB0 := ptsTo bBase dB (poly32Bytes (PolyVec128 b0))
  let qB1 := ptsTo (bBase + 0x200#64) dB (poly32Bytes (PolyVec128 b1))
  let qB2 := ptsTo (bBase + 0x400#64) dB (poly32Bytes (PolyVec128 b2))
  let qB3 := ptsTo (bBase + 0x600#64) dB (poly32Bytes (PolyVec128 b3))
  have haBase0 : aBase = aBase + 0#64 := by simp
  let acc0 := zeroPoly16
  let acc1 := polyAdd16 (neonPolyNttMul16 a0 b0) acc0
  let acc2 := polyAdd16 (neonPolyNttMul16 a1 b1) acc1
  let acc3 := polyAdd16 (neonPolyNttMul16 a2 b2) acc2
  let acc4 := polyAdd16 (neonPolyNttMul16 a3 b3) acc3
  refine Reaches.mono_pre
    (P' := cMain ∗ rZeta ∗ regsOwn rb ∗ qA0 ∗ qB0 ∗
      ptsTo accPtr .full (poly32Bytes (PolyVec128 acc0)) ∗
      ptsTo (rb.sp + scratchOff) .full (poly32Bytes sInit) ∗
      (cOuter ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB1 ∗ qB2 ∗ qB3 ∗ R))
    (by dsimp only [qA0, qA1, qA2, qA3, qB0, qB1, qB2, qB3, acc0]; rw [← haBase0]; sep_perm)
    (hIter hInvInit fun rb1 h1 hpst1 => ?_)
  have hm1 : (0#64 : BitVec 64) + 0x200#64 = 0x200#64 := rfl
  rw [hm1] at h1 hpst1
  let s1 := ptsTo (rb1.sp + scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a0 b0)))
  refine Reaches.mono_pre
    (P' := cOuter ∗ regsOwn rb1 ∗
      (cMain ∗ rZeta ∗ qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc1)) ∗ s1 ∗ R))
    (by dsimp only [s1, acc1]; sep_perm)
    (hBrBack hlinkBr hpst1 (Or.inl rfl)
      (Reaches.mono_pre
        (P' := cMain ∗ rZeta ∗ regsOwn rb1 ∗ qA1 ∗ qB1 ∗
          ptsTo accPtr .full (poly32Bytes (PolyVec128 acc1)) ∗ s1 ∗
          (cOuter ∗ qA0 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB2 ∗ qB3 ∗ R))
        (by sep_perm)
        (hIter (hInvAdv hInvInit h1) fun rb2 h2 hpst2 => ?_)))
  have h12 := hPostTrans h1 h2
  have hb2_off : (bBase + 0x200#64) + 0x200#64 = bBase + 0x400#64 := by rw [BitVec.add_assoc]; rfl
  have hm2 : (0x200#64 : BitVec 64) + 0x200#64 = 0x400#64 := rfl
  rw [hb2_off, hm2] at h12; rw [hm2] at hpst2
  let s2 := ptsTo (rb2.sp + scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a1 b1)))
  refine Reaches.mono_pre
    (P' := cOuter ∗ regsOwn rb2 ∗
      (cMain ∗ rZeta ∗ qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc2)) ∗ s2 ∗ R))
    (by dsimp only [s2, acc2]; sep_perm)
    (hBrBack hlinkBr hpst2 (Or.inr (Or.inl rfl))
      (Reaches.mono_pre
        (P' := cMain ∗ rZeta ∗ regsOwn rb2 ∗ qA2 ∗ qB2 ∗
          ptsTo accPtr .full (poly32Bytes (PolyVec128 acc2)) ∗ s2 ∗
          (cOuter ∗ qA0 ∗ qA1 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB3 ∗ R))
        (by sep_perm)
        (hIter (hInvAdv hInvInit h12) fun rb3 h3 hpst3 => ?_)))
  have h13 := hPostTrans h12 h3
  have hb3_off : (bBase + 0x400#64) + 0x200#64 = bBase + 0x600#64 := by rw [BitVec.add_assoc]; rfl
  have hm3 : (0x400#64 : BitVec 64) + 0x200#64 = 0x600#64 := rfl
  rw [hb3_off, hm3] at h13; rw [hm3] at hpst3
  let s3 := ptsTo (rb3.sp + scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a2 b2)))
  refine Reaches.mono_pre
    (P' := cOuter ∗ regsOwn rb3 ∗
      (cMain ∗ rZeta ∗ qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc3)) ∗ s3 ∗ R))
    (by dsimp only [s3, acc3]; sep_perm)
    (hBrBack hlinkBr hpst3 (Or.inr (Or.inr rfl))
      (Reaches.mono_pre
        (P' := cMain ∗ rZeta ∗ regsOwn rb3 ∗ qA3 ∗ qB3 ∗
          ptsTo accPtr .full (poly32Bytes (PolyVec128 acc3)) ∗ s3 ∗
          (cOuter ∗ qA0 ∗ qA1 ∗ qA2 ∗ qB0 ∗ qB1 ∗ qB2 ∗ R))
        (by sep_perm)
        (hIter (hInvAdv hInvInit h13) fun rb4 h4 hpst4 => ?_)))
  have h14 := hPostTrans h13 h4
  have hb4_off : (bBase + 0x600#64) + 0x200#64 = bBase + 0x800#64 := by rw [BitVec.add_assoc]; rfl
  have hm4 : (0x600#64 : BitVec 64) + 0x200#64 = 0x800#64 := rfl
  rw [hb4_off, hm4] at h14; rw [hm4] at hpst4
  let s4 := ptsTo (rb4.sp + scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a3 b3)))
  refine Reaches.mono_pre
    (P' := cOuter ∗ regsOwn rb4 ∗
      (s4 ∗ cMain ∗ rZeta ∗ qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗
       ptsTo accPtr .full (poly32Bytes (PolyVec128 acc4)) ∗ R))
    (by dsimp only [s4, acc4]; sep_perm)
    (hBrExit hlinkBr hpst4
      (Reaches.mono_pre
        (P' := s4 ∗ (cMain ∗ rZeta ∗ regsOwn rb4 ∗
          qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗
          ptsTo accPtr .full (poly32Bytes (PolyVec128 acc4)) ∗ R))
        (by sep_perm)
        (reaches_restore_scratch512 ?_)))
  dsimp only [qA0, qA1, qA2, qA3, qB0, qB1, qB2, qB3, acc4, acc3, acc2, acc1, acc0,
    a0, a1, a2, a3, b0, b1, b2, b3, cMain, rZeta]
  rw [← haBase0, dot4_accum_from_zero, ← ha0_eq, ← ha1_eq, ← ha2_eq, ← ha3_eq,
      ← hb0_eq, ← hb1_eq, ← hb2_eq, ← hb3_eq]
  have hspec := neonVecDotNtt4_spec
    ha0_b ha1_b ha2_b ha3_b hb0_b hb1_b hb2_b hb3_b
    ha0_r ha1_r ha2_r ha3_r hb0_r hb1_r hb2_r hb3_r
  have hout_eq := bytesToPoly16_poly32Bytes_dot4
    (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs) (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs)
    (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs) (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs)
  exact Reaches.mono_pre (by sep_perm)
    (hpost rb4 _ h14 (poly32Bytes_length _) hout_eq (hout_eq.symm ▸ hspec.1) (hout_eq.symm ▸ hspec.2))

/-- Complete 4-iteration hybrid register/spill-accumulated Kyber-1024 dot-product driver (`v`/`s^T u`). -/
theorem step_dot4_hybrid_full
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {parentAtom brAtom : CodeAtom} {idx start brOff endOff plen : Nat} {brBs : List (BitVec 8)}
    {spillOff outOff scratchOff : BitVec 64}
    {aBase bBase : BitVec 64} {dA dB : Dfrac}
    {a0Bs a1Bs a2Bs a3Bs b0Bs b1Bs b2Bs b3Bs : List (BitVec 8)}
    {fa fb : Array Poly} {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (Post : MachineRegs → BitVec 64 → BitVec 64 → BitVec 64 → MachineRegs → Prop)
    (Inv : MachineRegs → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (hBrEq : brAtom = Ntt1024Base.subAtom idx brBs)
    (hParLen : parentAtom.bytes.length = plen)
    (hBrBs : brBs = (parentAtom.bytes.drop brOff).take 4)
    (hPostTrans : ∀ {x y z k1 a1 b1 k2 a2 b2},
      Post x k1 a1 b1 y → Post y k2 a2 b2 z → Post x k2 a2 b2 z)
    (hzRegs : HybridZeroRegs rb)
    (hInvInit : Inv rb 0#64 aBase bBase)
    (hInvAdv : ∀ {rb1 kCur aCur bCur},
      Inv rb 0#64 aBase bBase → Post rb kCur aCur bCur rb1 → Inv rb1 kCur aCur bCur)
    (hIter : ∀ {kCur aCur bCur : BitVec 64} {a b acc : Poly16} {outOld sInit : Fin 32 → BitVec 128}
      {rbI : MachineRegs} {R' : SepProp},
      Inv rbI kCur aCur bCur → HybridAccRegs acc rbI →
      (∀ rb' : MachineRegs,
        Post rbI (kCur + 1#64) (aCur + 0x200#64) (bCur + 0x200#64) rb' →
        HybridAccRegs (polyAdd16 (neonPolyNttMul16 a b) acc) rb' →
        rb'.pstate = subPState (kCur + 1#64) 4#64 →
        Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 brOff)
          (CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
           ptsTo aCur dA (poly32Bytes (PolyVec128 a)) ∗
           ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
           ptsTo (rb'.sp + spillOff) .full
             (spill13Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
           ptsTo (rb'.sp + outOff) .full
             (poly32Bytes (PolyVec128 (polyAdd16 (neonPolyNttMul16 a b) acc))) ∗
           ptsTo (rb'.sp + scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a b))) ∗
           R') post) →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)
        (CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rbI ∗
         ptsTo aCur dA (poly32Bytes (PolyVec128 a)) ∗
         ptsTo bCur dB (poly32Bytes (PolyVec128 b)) ∗
         ptsTo (rbI.sp + spillOff) .full (spill13Bytes (PolyVec128 acc)) ∗
         ptsTo (rbI.sp + outOff) .full (poly32Bytes outOld) ∗
         ptsTo (rbI.sp + scratchOff) .full (poly32Bytes sInit) ∗ R') post)
    (hBrBack : ∀ {plBr : LinkPlacement} {kNext : BitVec 64} {rbI : MachineRegs} {P : SepProp},
      SubLink parentAtom pl brOff plBr →
      rbI.pstate = subPState kNext 4#64 →
      (kNext = 1#64 ∨ kNext = 2#64 ∨ kNext = 3#64) →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)
        (CodeAtomLoaded brAtom plBr ∗ regsOwn rbI ∗ P) post →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 brOff)
        (CodeAtomLoaded brAtom plBr ∗ regsOwn rbI ∗ P) post)
    (hBrExit : ∀ {plBr : LinkPlacement} {rbI : MachineRegs} {P : SepProp},
      SubLink parentAtom pl brOff plBr →
      rbI.pstate = subPState 4#64 4#64 →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 endOff)
        (regsOwn rbI ∗ P) post →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 brOff)
        (CodeAtomLoaded brAtom plBr ∗ regsOwn rbI ∗ P) post)
    (ha0 : a0Bs.length = 512) (ha1 : a1Bs.length = 512)
    (ha2 : a2Bs.length = 512) (ha3 : a3Bs.length = 512)
    (hb0 : b0Bs.length = 512) (hb1 : b1Bs.length = 512)
    (hb2 : b2Bs.length = 512) (hb3 : b3Bs.length = 512)
    (ha0_b : PolyBounded16 4095 (bytesToPoly16 a0Bs))
    (ha1_b : PolyBounded16 4095 (bytesToPoly16 a1Bs))
    (ha2_b : PolyBounded16 4095 (bytesToPoly16 a2Bs))
    (ha3_b : PolyBounded16 4095 (bytesToPoly16 a3Bs))
    (hb0_b : PolyBounded16 4095 (bytesToPoly16 b0Bs))
    (hb1_b : PolyBounded16 4095 (bytesToPoly16 b1Bs))
    (hb2_b : PolyBounded16 4095 (bytesToPoly16 b2Bs))
    (hb3_b : PolyBounded16 4095 (bytesToPoly16 b3Bs))
    (ha0_r : PolyRepresents (bytesToPoly16 a0Bs) (fa.getD 0 zeroPoly))
    (ha1_r : PolyRepresents (bytesToPoly16 a1Bs) (fa.getD 1 zeroPoly))
    (ha2_r : PolyRepresents (bytesToPoly16 a2Bs) (fa.getD 2 zeroPoly))
    (ha3_r : PolyRepresents (bytesToPoly16 a3Bs) (fa.getD 3 zeroPoly))
    (hb0_r : PolyRepresents (bytesToPoly16 b0Bs) (fb.getD 0 zeroPoly))
    (hb1_r : PolyRepresents (bytesToPoly16 b1Bs) (fb.getD 1 zeroPoly))
    (hb2_r : PolyRepresents (bytesToPoly16 b2Bs) (fb.getD 2 zeroPoly))
    (hb3_r : PolyRepresents (bytesToPoly16 b3Bs) (fb.getD 3 zeroPoly))
    (hpost : ∀ (rb' : MachineRegs) (outBs : List (BitVec 8)),
      Post rb 4#64 (aBase + 0x800#64) (bBase + 0x800#64) rb' →
      outBs.length = 512 →
      bytesToPoly16 outBs =
        neonDot4Poly16 (bytesToPoly16 a0Bs) (bytesToPoly16 a1Bs)
          (bytesToPoly16 a2Bs) (bytesToPoly16 a3Bs)
          (bytesToPoly16 b0Bs) (bytesToPoly16 b1Bs)
          (bytesToPoly16 b2Bs) (bytesToPoly16 b3Bs) →
      PolyBounded16 8704 (bytesToPoly16 outBs) →
      PolyRepresentsMontInv (bytesToPoly16 outBs) (vecDotNtt 4 fa fb) →
      Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 endOff)
        (CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb' ∗
         ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
         ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
         ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
         ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
         ptsTo (rb'.sp + outOff) .full outBs ∗
         ptsToUninit (rb'.sp + spillOff) 208 ∗
         ptsToUninit (rb'.sp + scratchOff) 512 ∗ R) post)
    (hstart4 : brOff % 4 = 0 := by decide +kernel)
    (halign : Nat.max parentAtom.align 4 % 4 = 0 := by decide +kernel)
    (hbnd : brOff + 4 ≤ plen := by decide +kernel)
    (hrel : parentAtom.relocs.all (fun r => decide (r.offset < brOff ∨ brOff + 4 ≤ r.offset)) = true :=
      by decide +kernel) :
    Reaches onExit (pl.atomAddr parentAtom.id + BitVec.ofNat 64 start)
      (CodeAtomLoaded parentAtom pl ∗ RODataAtomLoaded zetaAtom pl ∗ regsOwn rb ∗
       ptsTo aBase dA a0Bs ∗ ptsTo (aBase + 0x200#64) dA a1Bs ∗
       ptsTo (aBase + 0x400#64) dA a2Bs ∗ ptsTo (aBase + 0x600#64) dA a3Bs ∗
       ptsTo bBase dB b0Bs ∗ ptsTo (bBase + 0x200#64) dB b1Bs ∗
       ptsTo (bBase + 0x400#64) dB b2Bs ∗ ptsTo (bBase + 0x600#64) dB b3Bs ∗
       ptsTo (rb.sp + spillOff) .full (List.replicate 208 0#8) ∗
       ptsToUninit (rb.sp + outOff) 512 ∗
       ptsToUninit (rb.sp + scratchOff) 512 ∗ R) post := by
  refine reaches_dupl_br_subAtom brAtom hBrEq (brOff := brOff) hParLen hBrBs
    (fun plBr hlinkBr => ?_) hstart4 halign hbnd hrel
  let cOuter := CodeAtomLoaded brAtom plBr
  let cMain := CodeAtomLoaded parentAtom pl
  let rZeta := RODataAtomLoaded zetaAtom pl
  let pA0 := ptsTo aBase dA a0Bs
  let pA1 := ptsTo (aBase + 0x200#64) dA a1Bs
  let pA2 := ptsTo (aBase + 0x400#64) dA a2Bs
  let pA3 := ptsTo (aBase + 0x600#64) dA a3Bs
  let pB0 := ptsTo bBase dB b0Bs
  let pB1 := ptsTo (bBase + 0x200#64) dB b1Bs
  let pB2 := ptsTo (bBase + 0x400#64) dB b2Bs
  let pB3 := ptsTo (bBase + 0x600#64) dB b3Bs
  refine Reaches.mono_pre
    (P' := ptsToUninit (rb.sp + outOff) 512 ∗
      (cOuter ∗ cMain ∗ rZeta ∗ regsOwn rb ∗
       pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗
       ptsTo (rb.sp + spillOff) .full (List.replicate 208 0#8) ∗
       ptsToUninit (rb.sp + scratchOff) 512 ∗ R))
    (by dsimp only [cOuter, cMain, rZeta, pA0, pA1, pA2, pA3, pB0, pB1, pB2, pB3]; sep_perm)
    (reaches_with_scratch512 fun outInit => ?_)
  refine Reaches.mono_pre
    (P' := ptsToUninit (rb.sp + scratchOff) 512 ∗
      (cOuter ∗ cMain ∗ rZeta ∗ regsOwn rb ∗
       pA0 ∗ pA1 ∗ pA2 ∗ pA3 ∗ pB0 ∗ pB1 ∗ pB2 ∗ pB3 ∗
       ptsTo (rb.sp + spillOff) .full (List.replicate 208 0#8) ∗
       ptsTo (rb.sp + outOff) .full (poly32Bytes outInit) ∗ R))
    (by sep_perm)
    (reaches_with_scratch512 fun sInit => ?_)
  have ha0_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha0).symm
  have ha1_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha1).symm
  have ha2_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha2).symm
  have ha3_eq := (poly32Bytes_polyVec128_bytesToPoly16 ha3).symm
  have hb0_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb0).symm
  have hb1_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb1).symm
  have hb2_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb2).symm
  have hb3_eq := (poly32Bytes_polyVec128_bytesToPoly16 hb3).symm
  dsimp only [pA0, pA1, pA2, pA3, pB0, pB1, pB2, pB3]
  rw [ha0_eq, ha1_eq, ha2_eq, ha3_eq, hb0_eq, hb1_eq, hb2_eq, hb3_eq,
      replicate208_eq_spill13Bytes_zeroPoly16]
  let a0 := bytesToPoly16 a0Bs; let a1 := bytesToPoly16 a1Bs
  let a2 := bytesToPoly16 a2Bs; let a3 := bytesToPoly16 a3Bs
  let b0 := bytesToPoly16 b0Bs; let b1 := bytesToPoly16 b1Bs
  let b2 := bytesToPoly16 b2Bs; let b3 := bytesToPoly16 b3Bs
  let qA0 := ptsTo aBase dA (poly32Bytes (PolyVec128 a0))
  let qA1 := ptsTo (aBase + 0x200#64) dA (poly32Bytes (PolyVec128 a1))
  let qA2 := ptsTo (aBase + 0x400#64) dA (poly32Bytes (PolyVec128 a2))
  let qA3 := ptsTo (aBase + 0x600#64) dA (poly32Bytes (PolyVec128 a3))
  let qB0 := ptsTo bBase dB (poly32Bytes (PolyVec128 b0))
  let qB1 := ptsTo (bBase + 0x200#64) dB (poly32Bytes (PolyVec128 b1))
  let qB2 := ptsTo (bBase + 0x400#64) dB (poly32Bytes (PolyVec128 b2))
  let qB3 := ptsTo (bBase + 0x600#64) dB (poly32Bytes (PolyVec128 b3))
  let acc0 := zeroPoly16
  let acc1 := polyAdd16 (neonPolyNttMul16 a0 b0) acc0
  let acc2 := polyAdd16 (neonPolyNttMul16 a1 b1) acc1
  let acc3 := polyAdd16 (neonPolyNttMul16 a2 b2) acc2
  let acc4 := polyAdd16 (neonPolyNttMul16 a3 b3) acc3
  refine Reaches.mono_pre
    (P' := cMain ∗ rZeta ∗ regsOwn rb ∗ qA0 ∗ qB0 ∗
      ptsTo (rb.sp + spillOff) .full (spill13Bytes (PolyVec128 acc0)) ∗
      ptsTo (rb.sp + outOff) .full (poly32Bytes outInit) ∗
      ptsTo (rb.sp + scratchOff) .full (poly32Bytes sInit) ∗
      (cOuter ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB1 ∗ qB2 ∗ qB3 ∗ R))
    (by dsimp only [qA0, qA1, qA2, qA3, qB0, qB1, qB2, qB3, acc0]; sep_perm)
    (hIter hInvInit (hybridAccRegs_of_zero hzRegs) fun rb1 h1 hacc1 hpst1 => ?_)
  have hk1 : (0#64 : BitVec 64) + 1#64 = 1#64 := rfl
  rw [hk1] at h1 hpst1
  let sp1 := ptsTo (rb1.sp + spillOff) .full (spill13Bytes (PolyVec128 acc1))
  let o1 := ptsTo (rb1.sp + outOff) .full (poly32Bytes (PolyVec128 acc1))
  let s1 := ptsTo (rb1.sp + scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a0 b0)))
  refine Reaches.mono_pre
    (P' := cOuter ∗ regsOwn rb1 ∗
      (cMain ∗ rZeta ∗ qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗ sp1 ∗ o1 ∗ s1 ∗ R))
    (by dsimp only [sp1, o1, s1, acc1]; sep_perm)
    (hBrBack hlinkBr hpst1 (Or.inl rfl)
      (Reaches.mono_pre
        (P' := cMain ∗ rZeta ∗ regsOwn rb1 ∗ qA1 ∗ qB1 ∗ sp1 ∗ o1 ∗ s1 ∗
          (cOuter ∗ qA0 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB2 ∗ qB3 ∗ R))
        (by sep_perm)
        (hIter (hInvAdv hInvInit h1) hacc1 fun rb2 h2 hacc2 hpst2 => ?_)))
  have h12 := hPostTrans h1 h2
  have hk2 : (1#64 : BitVec 64) + 1#64 = 2#64 := rfl
  have ha2_off : (aBase + 0x200#64) + 0x200#64 = aBase + 0x400#64 := by rw [BitVec.add_assoc]; rfl
  have hb2_off : (bBase + 0x200#64) + 0x200#64 = bBase + 0x400#64 := by rw [BitVec.add_assoc]; rfl
  rw [hk2, ha2_off, hb2_off] at h12; rw [hk2] at hpst2
  let sp2 := ptsTo (rb2.sp + spillOff) .full (spill13Bytes (PolyVec128 acc2))
  let o2 := ptsTo (rb2.sp + outOff) .full (poly32Bytes (PolyVec128 acc2))
  let s2 := ptsTo (rb2.sp + scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a1 b1)))
  refine Reaches.mono_pre
    (P' := cOuter ∗ regsOwn rb2 ∗
      (cMain ∗ rZeta ∗ qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗ sp2 ∗ o2 ∗ s2 ∗ R))
    (by dsimp only [sp2, o2, s2, acc2]; sep_perm)
    (hBrBack hlinkBr hpst2 (Or.inr (Or.inl rfl))
      (Reaches.mono_pre
        (P' := cMain ∗ rZeta ∗ regsOwn rb2 ∗ qA2 ∗ qB2 ∗ sp2 ∗ o2 ∗ s2 ∗
          (cOuter ∗ qA0 ∗ qA1 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB3 ∗ R))
        (by sep_perm)
        (hIter (hInvAdv hInvInit h12) hacc2 fun rb3 h3 hacc3 hpst3 => ?_)))
  have h13 := hPostTrans h12 h3
  have hk3 : (2#64 : BitVec 64) + 1#64 = 3#64 := rfl
  have ha3_off : (aBase + 0x400#64) + 0x200#64 = aBase + 0x600#64 := by rw [BitVec.add_assoc]; rfl
  have hb3_off : (bBase + 0x400#64) + 0x200#64 = bBase + 0x600#64 := by rw [BitVec.add_assoc]; rfl
  rw [hk3, ha3_off, hb3_off] at h13; rw [hk3] at hpst3
  let sp3 := ptsTo (rb3.sp + spillOff) .full (spill13Bytes (PolyVec128 acc3))
  let o3 := ptsTo (rb3.sp + outOff) .full (poly32Bytes (PolyVec128 acc3))
  let s3 := ptsTo (rb3.sp + scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a2 b2)))
  refine Reaches.mono_pre
    (P' := cOuter ∗ regsOwn rb3 ∗
      (cMain ∗ rZeta ∗ qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗ sp3 ∗ o3 ∗ s3 ∗ R))
    (by dsimp only [sp3, o3, s3, acc3]; sep_perm)
    (hBrBack hlinkBr hpst3 (Or.inr (Or.inr rfl))
      (Reaches.mono_pre
        (P' := cMain ∗ rZeta ∗ regsOwn rb3 ∗ qA3 ∗ qB3 ∗ sp3 ∗ o3 ∗ s3 ∗
          (cOuter ∗ qA0 ∗ qA1 ∗ qA2 ∗ qB0 ∗ qB1 ∗ qB2 ∗ R))
        (by sep_perm)
        (hIter (hInvAdv hInvInit h13) hacc3 fun rb4 h4 _hacc4 hpst4 => ?_)))
  have h14 := hPostTrans h13 h4
  have hk4 : (3#64 : BitVec 64) + 1#64 = 4#64 := rfl
  have ha4_off : (aBase + 0x600#64) + 0x200#64 = aBase + 0x800#64 := by rw [BitVec.add_assoc]; rfl
  have hb4_off : (bBase + 0x600#64) + 0x200#64 = bBase + 0x800#64 := by rw [BitVec.add_assoc]; rfl
  rw [hk4, ha4_off, hb4_off] at h14; rw [hk4] at hpst4
  let sp4 := ptsTo (rb4.sp + spillOff) .full (spill13Bytes (PolyVec128 acc4))
  let o4 := ptsTo (rb4.sp + outOff) .full (poly32Bytes (PolyVec128 acc4))
  let s4 := ptsTo (rb4.sp + scratchOff) .full (poly32Bytes (PolyVec128 (neonPolyNttMul16 a3 b3)))
  refine Reaches.mono_pre
    (P' := cOuter ∗ regsOwn rb4 ∗
      (sp4 ∗ s4 ∗ cMain ∗ rZeta ∗ qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗ o4 ∗ R))
    (by dsimp only [sp4, o4, s4, acc4]; sep_perm)
    (hBrExit hlinkBr hpst4
      (Reaches.mono_pre
        (P' := sp4 ∗ (s4 ∗ cMain ∗ rZeta ∗ regsOwn rb4 ∗
          qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗ o4 ∗ R))
        (by sep_perm)
        (reaches_restore_spill208
          (Reaches.mono_pre
            (P' := s4 ∗ (ptsToUninit (rb4.sp + spillOff) 208 ∗ cMain ∗ rZeta ∗ regsOwn rb4 ∗
              qA0 ∗ qA1 ∗ qA2 ∗ qA3 ∗ qB0 ∗ qB1 ∗ qB2 ∗ qB3 ∗ o4 ∗ R))
            (by sep_perm)
            (reaches_restore_scratch512 ?_)))))
  let dotVal := neonDot4Poly16 a0 a1 a2 a3 b0 b1 b2 b3
  dsimp only [qA0, qA1, qA2, qA3, qB0, qB1, qB2, qB3, o4, acc4, acc3, acc2, acc1, acc0, cMain, rZeta]
  rw [dot4_accum_from_zero, show neonDot4Poly16 a0 a1 a2 a3 b0 b1 b2 b3 = dotVal from rfl]
  dsimp only [a0, a1, a2, a3, b0, b1, b2, b3]
  rw [← ha0_eq, ← ha1_eq, ← ha2_eq, ← ha3_eq, ← hb0_eq, ← hb1_eq, ← hb2_eq, ← hb3_eq]
  have hspec := neonVecDotNtt4_spec
    ha0_b ha1_b ha2_b ha3_b hb0_b hb1_b hb2_b hb3_b
    ha0_r ha1_r ha2_r ha3_r hb0_r hb1_r hb2_r hb3_r
  have hout_eq : bytesToPoly16 (poly32Bytes (PolyVec128 dotVal)) = dotVal :=
    bytesToPoly16_poly32Bytes_dot4 a0 a1 a2 a3 b0 b1 b2 b3
  exact Reaches.mono_pre (by sep_perm)
    (hpost rb4 _ h14 (poly32Bytes_length _) hout_eq (hout_eq.symm ▸ hspec.1) (hout_eq.symm ▸ hspec.2))

end LibsignalBinary.Proofs.Crypto.MlKem.AutoDotEngine
