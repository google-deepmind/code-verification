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
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P4
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop

/-!
# Phase `P5` Assembly: Combined `P0..P5` (`+0x0000 .. +0x0f5c`) (`LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserMul`)

Unrolls `Encaps2P5Loop.step_p5_outer_iter` over `j = 0, 1, 2` on top of `Encaps2P4.step_encaps2_p0_p4`
and folds the 3-way accumulator into `ptsTo (sp + 0xb70#64) .full (poly16ToBytes dot)` via
`Encaps2NttMulPure.dotFold3_eq_polyVec128` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserMul

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep.Pure (leBytes128_length)
open AtomSep (Dfrac SepProp SepPersistent Entails MachineRegs Reaches
  ptsTo ptsTo_append ptsTo_uninit_of_full ptsToUninit ptsToUninit_add
  regsOwn StackBelow sepConj_mono sepConj_mono_left sepConj_mono_right)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.MuslRust (memcpyAtom)
open CryptoGames.MLKEM (Poly16 byteDecodeRaw bytesToPoly16 decodeAndDecompress neonPolyNttMul16)
open LibsignalBinary.Generated.Crypto (
  cst16_off3b70Atom cst16_off3b80Atom lanon_20fd3809e27370e8d94213001821c248_0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (shiftPl)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Defs (
  pairSlots pairSlots_congr pairSlots_eq_ptsTo pairSlots_to_ptsToUninit
  poly16ToBytes poly16ToBytes_length bytesToPoly16_poly16ToBytes
  ptsTo512_eq_pairSlots16
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2Prologue (
  encaps2Atom calleeSaveFrame with_roData_ptsTo with_subAtom
  uninitSlots ptsToUninit_eq_uninitSlots pairSlots32 pairSlots32_eq_pairSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P4 (step_encaps2_p0_p4)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2NttMulPure (dotFold3_eq_polyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2P5Loop (
  segP5 subslice_p5 zetaSlots8 zetas_split_slots polyPairFn
  accRegsInv accSpillFn nextAcc step_p5_outer_iter
)

/-! ## 1. Slot Conversion Helpers & `step_encaps2_p0_p5` (`+0x0000 .. +0x0f5c`) -/

private theorem byteDecode12_poly16_size (bs : List (BitVec 8)) (_hlen : bs.length = 384) :
    ((byteDecodeRaw 12 bs).map (BitVec.ofNat 16 ·)).size = 256 := by
  unfold byteDecodeRaw
  simp [CryptoGames.MLKEM.bytesToBits]

private theorem ptsTo_poly16_eq_pairSlots32 (base : BitVec 64) (p : Poly16)
    (hp : p.size = 256) (hva : base.toNat + 512 ≤ 2 ^ 64) :
    ptsTo base .full (poly16ToBytes p) = pairSlots32 16 base (polyPairFn p) := by
  rw [ptsTo512_eq_pairSlots16 base (poly16ToBytes p) (poly16ToBytes_length p) hva,
      ← pairSlots32_eq_pairSlots]
  simp only [bytesToPoly16_poly16ToBytes hp]
  rfl

private theorem pairSlots_to_uninitSlots32_16 (sp : BitVec 64) (off : Nat)
    (f : Nat → BitVec 128 × BitVec 128)
    (hoff : off + 512 ≤ 2 ^ 64)
    (hva : (sp + BitVec.ofNat 64 off).toNat + 512 ≤ 2 ^ 64) :
    pairSlots 16 (sp + BitVec.ofNat 64 off) f ⊢ AtomSep.bupd (uninitSlots sp off 16 32) := by
  refine Entails.trans (pairSlots_to_ptsToUninit 16 (sp + BitVec.ofNat 64 off) f hva) ?_
  rw [show (32 * 16 : Nat) = 16 * 32 from rfl,
      ptsToUninit_eq_uninitSlots sp off 16 32 (by omega)]
  exact Entails.rfl

attribute [local irreducible]
  CodeAtomLoaded RODataAtomLoaded StackBelow
  calleeSaveFrame pairSlots pairSlots32 uninitSlots zetaSlots8
  neonPolyNttMul16 byteDecodeRaw bytesToPoly16 decodeAndDecompress poly16ToBytes

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p5_j01 {onExit : ProcessOutcome → Prop}
    {pl5 : LinkPlacement} {r0 r1 tHat0 tHat1 : Poly16}
    {rb4 : MachineRegs} {sp zBase : BitVec 64} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp_va : sp.toNat + 6128 ≤ 2 ^ 64) (hsp_al : sp.toNat % 16 = 0)
    (hsp4 : rb4.sp = sp) (hx8_4 : rb4.x8 = 0#64) (hx9_4 : rb4.x9 = zBase + 134#64)
    (hx10_4 : rb4.x10 = sp + 0xd0#64) (hx11_4 : rb4.x11 = 62209#64) (hx12_4 : rb4.x12 = 3329#64)
    (hx20_4 : rb4.x20 = sp + 0xf70#64) (hx21_4 : rb4.x21 = sp + 0x1570#64)
    (hacc0 : accRegsInv rb4 (fun _ => 0#128))
    (hcont : ∀ rb5_1 : MachineRegs,
      let acc1 := nextAcc (neonPolyNttMul16 tHat0 r0) (fun _ => 0#128)
      let acc2 := nextAcc (neonPolyNttMul16 tHat1 r1) acc1
      rb5_1.sp = sp →
      rb5_1.x8 = BitVec.ofNat 64 2 →
      rb5_1.x9 = zBase + 134#64 →
      rb5_1.x10 = sp + 0x4d0#64 →
      rb5_1.x11 = 62209#64 → rb5_1.x12 = 3329#64 →
      rb5_1.x19 = rb4.x19 →
      rb5_1.x20 = sp + 0x1370#64 → rb5_1.x21 = sp + 0x1570#64 →
      rb5_1.x24 = rb4.x24 ∧ rb5_1.x25 = rb4.x25 ∧ rb5_1.x26 = rb4.x26 ∧ rb5_1.x27 = rb4.x27 →
      accRegsInv rb5_1 acc2 →
      Reaches onExit (pl5.atomAddr segP5.id + 0#64)
        (CodeAtomLoaded segP5 pl5 ∗ regsOwn rb5_1 ∗
          zetaSlots8 16 (zBase + 128#64) 0 ∗
          ptsTo sp .full (leBytes128 (acc2 ⟨12, by decide⟩)) ∗
          pairSlots32 6 (sp + 0x10#64) (accSpillFn acc2) ∗
          pairSlots32 16 (sp + 0xd0#64) (polyPairFn r0) ∗
          pairSlots32 16 (sp + 0x2d0#64) (polyPairFn r1) ∗
          uninitSlots sp 0xb70 16 32 ∗
          pairSlots32 16 (sp + 0xf70#64) (polyPairFn tHat0) ∗
          pairSlots32 16 (sp + 0x1170#64) (polyPairFn tHat1) ∗
          uninitSlots sp 0x1570 16 32 ∗ R) post) :
    Reaches onExit (pl5.atomAddr segP5.id + 0#64)
      (CodeAtomLoaded segP5 pl5 ∗ regsOwn rb4 ∗
        zetaSlots8 16 (zBase + 128#64) 0 ∗
        ptsTo sp .full (leBytes128 ((fun _ : Fin 32 => 0#128) ⟨12, by decide⟩)) ∗
        pairSlots32 6 (sp + 0x10#64) (accSpillFn (fun _ => 0#128)) ∗
        pairSlots32 16 (sp + 0xd0#64) (polyPairFn r0) ∗
        pairSlots32 16 (sp + 0x2d0#64) (polyPairFn r1) ∗
        uninitSlots sp 0xb70 16 32 ∗
        pairSlots32 16 (sp + 0xf70#64) (polyPairFn tHat0) ∗
        pairSlots32 16 (sp + 0x1170#64) (polyPairFn tHat1) ∗
        uninitSlots sp 0x1570 16 32 ∗ R) post := by
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_p5_outer_iter (pl := pl5) (rb := rb4) (lhs := tHat0) (rhs := r0) (j := 0) (by decide)
      hsp4 hsp_al hx8_4 hx9_4 hx10_4 hx11_4 hx12_4 hx20_4 hx21_4 hacc0
      fun rb5_0 hsp5_0 hx8_5_0 hx9_5_0 hx10_5_0 hx11_5_0 hx12_5_0 hx19_5_0 hx20_5_0 hx21_5_0 hx24_5_0 hacc1 => ?_)
  simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  let acc1 := nextAcc (neonPolyNttMul16 tHat0 r0) (fun _ => 0#128)
  have hdem0 :
      (pairSlots 16 (sp + 0xb70#64) (fun c => (acc1 ⟨(2 * c) % 32, by omega⟩, acc1 ⟨(2 * c + 1) % 32, by omega⟩)) ∗
       pairSlots 16 (sp + 0x1570#64) (polyPairFn (neonPolyNttMul16 tHat0 r0))) ⊢
      AtomSep.bupd (uninitSlots sp 0xb70 16 32 ∗ uninitSlots sp 0x1570 16 32) :=
    Entails.trans
      (sepConj_mono
        (pairSlots_to_uninitSlots32_16 sp 0xb70 _ (by decide) (by rw [hsp_off 0xb70 (by decide)]; omega))
        (pairSlots_to_uninitSlots32_16 sp 0x1570 _ (by decide) (by rw [hsp_off 0x1570 (by decide)]; omega)))
      (AtomSep.bupd_sepConj _ _)
  sep_rw [hdem0]
  have hx10_j1 : rb5_0.x10 = sp + 0x2d0#64 := by rw [hx10_5_0, BitVec.add_assoc]; rfl
  have hx20_j1 : rb5_0.x20 = sp + 0x1170#64 := by rw [hx20_5_0, BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_p5_outer_iter (pl := pl5) (rb := rb5_0) (lhs := tHat1) (rhs := r1) (j := 1) (by decide)
      hsp5_0 hsp_al hx8_5_0 hx9_5_0 hx10_j1 hx11_5_0 hx12_5_0 hx20_j1 hx21_5_0 hacc1
      fun rb5_1 hsp5_1 hx8_5_1 hx9_5_1 hx10_5_1 hx11_5_1 hx12_5_1 hx19_5_1 hx20_5_1 hx21_5_1 hx24_5_1 hacc2 => ?_)
  simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  let acc2 := nextAcc (neonPolyNttMul16 tHat1 r1) acc1
  have hdem1 :
      (pairSlots 16 (sp + 0xb70#64) (fun c => (acc2 ⟨(2 * c) % 32, by omega⟩, acc2 ⟨(2 * c + 1) % 32, by omega⟩)) ∗
       pairSlots 16 (sp + 0x1570#64) (polyPairFn (neonPolyNttMul16 tHat1 r1))) ⊢
      AtomSep.bupd (uninitSlots sp 0xb70 16 32 ∗ uninitSlots sp 0x1570 16 32) :=
    Entails.trans
      (sepConj_mono
        (pairSlots_to_uninitSlots32_16 sp 0xb70 _ (by decide) (by rw [hsp_off 0xb70 (by decide)]; omega))
        (pairSlots_to_uninitSlots32_16 sp 0x1570 _ (by decide) (by rw [hsp_off 0x1570 (by decide)]; omega)))
      (AtomSep.bupd_sepConj _ _)
  sep_rw [hdem1]
  have hx10_j2 : rb5_1.x10 = sp + 0x4d0#64 := by rw [hx10_5_1, BitVec.add_assoc]; rfl
  have hx20_j2 : rb5_1.x20 = sp + 0x1370#64 := by rw [hx20_5_1, BitVec.add_assoc]; rfl
  refine Reaches.mono_pre (by sep_cancel)
    (hcont rb5_1 hsp5_1 hx8_5_1 hx9_5_1 hx10_j2 hx11_5_1 hx12_5_1
      (hx19_5_1.trans hx19_5_0) hx20_j2 hx21_5_1
      ⟨hx24_5_1.1.trans hx24_5_0.1, hx24_5_1.2.1.trans hx24_5_0.2.1,
       hx24_5_1.2.2.1.trans hx24_5_0.2.2.1, hx24_5_1.2.2.2.trans hx24_5_0.2.2.2⟩ hacc2)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
private theorem step_p5_j2 {onExit : ProcessOutcome → Prop}
    {pl5 : LinkPlacement} {r2 tHat2 : Poly16}
    {acc2 : Fin 32 → BitVec 128}
    {rb5_1 : MachineRegs} {sp zBase : BitVec 64} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hsp_al : sp.toNat % 16 = 0)
    (hsp5_1 : rb5_1.sp = sp) (hx8_5_1 : rb5_1.x8 = BitVec.ofNat 64 2)
    (hx9_5_1 : rb5_1.x9 = zBase + 134#64) (hx10_j2 : rb5_1.x10 = sp + 0x4d0#64)
    (hx11_5_1 : rb5_1.x11 = 62209#64) (hx12_5_1 : rb5_1.x12 = 3329#64)
    (hx20_j2 : rb5_1.x20 = sp + 0x1370#64) (hx21_5_1 : rb5_1.x21 = sp + 0x1570#64)
    (hacc2 : accRegsInv rb5_1 acc2)
    (hcont : ∀ rb5 : MachineRegs,
      let acc3 := nextAcc (neonPolyNttMul16 tHat2 r2) acc2
      rb5.sp = sp →
      rb5.x19 = rb5_1.x19 →
      rb5.x24 = rb5_1.x24 ∧ rb5.x25 = rb5_1.x25 ∧ rb5.x26 = rb5_1.x26 ∧ rb5.x27 = rb5_1.x27 →
      Reaches onExit (pl5.atomAddr segP5.id + 0x0380#64)
        (CodeAtomLoaded segP5 pl5 ∗ regsOwn rb5 ∗
          zetaSlots8 16 (zBase + 128#64) 0 ∗
          ptsTo sp .full (leBytes128 (acc3 ⟨12, by decide⟩)) ∗
          pairSlots32 6 (sp + 0x10#64) (accSpillFn acc3) ∗
          pairSlots32 16 (sp + 0x4d0#64) (polyPairFn r2) ∗
          pairSlots 16 (sp + 0xb70#64)
            (fun c => (acc3 ⟨(2 * c) % 32, by omega⟩, acc3 ⟨(2 * c + 1) % 32, by omega⟩)) ∗
          pairSlots32 16 (sp + 0x1370#64) (polyPairFn tHat2) ∗
          pairSlots 16 (sp + 0x1570#64) (polyPairFn (neonPolyNttMul16 tHat2 r2)) ∗ R) post) :
    Reaches onExit (pl5.atomAddr segP5.id + 0#64)
      (CodeAtomLoaded segP5 pl5 ∗ regsOwn rb5_1 ∗
        zetaSlots8 16 (zBase + 128#64) 0 ∗
        ptsTo sp .full (leBytes128 (acc2 ⟨12, by decide⟩)) ∗
        pairSlots32 6 (sp + 0x10#64) (accSpillFn acc2) ∗
        pairSlots32 16 (sp + 0x4d0#64) (polyPairFn r2) ∗
        uninitSlots sp 0xb70 16 32 ∗
        pairSlots32 16 (sp + 0x1370#64) (polyPairFn tHat2) ∗
        uninitSlots sp 0x1570 16 32 ∗ R) post := by
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_p5_outer_iter (pl := pl5) (rb := rb5_1) (lhs := tHat2) (rhs := r2) (j := 2) (by decide)
      hsp5_1 hsp_al hx8_5_1 hx9_5_1 hx10_j2 hx11_5_1 hx12_5_1 hx20_j2 hx21_5_1 hacc2
      fun rb5 hsp5 _ _ _ _ _ hx19_5 _ _ hx24_5 _ => ?_)
  simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceIte]
  exact Reaches.mono_pre (by sep_cancel) (hcont rb5 hsp5 hx19_5 hx24_5)

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
theorem step_encaps2_p0_p5 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx R : SepProp} [SepPersistent ctx]
    {dqEs dqEk : Dfrac} {es ek : List (BitVec 8)}
    {rb0 : MachineRegs} {cap : Nat} {sretPtr esPtr ekPtr : BitVec 64}
    {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded encaps2Atom pl)
    (hmc_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hro_3b70 : ctx ⊢ RODataAtomLoaded cst16_off3b70Atom pl)
    (hro_3b80 : ctx ⊢ RODataAtomLoaded cst16_off3b80Atom pl)
    (hro_zetas : ctx ⊢ RODataAtomLoaded lanon_20fd3809e27370e8d94213001821c248_0Atom pl)
    (hsym_mc : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hven0 : pl.veneerAt encaps2Atom.id 0x051c = none)
    (hven1 : pl.veneerAt encaps2Atom.id 0x0610 = none)
    (hven2 : pl.veneerAt encaps2Atom.id 0x070c = none)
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
      sp.toNat + 6128 ≤ 2 ^ 64 →
      sp.toNat % 16 = 0 →
      rb.sp = sp →
      rb.x19 = sretPtr →
      rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧ rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 →
      Reaches onExit (pl.atomAddr encaps2Atom.id + 0x0f5c#64)
        (ctx ∗ regsOwn rb ∗ StackBelow sp (cap - 6128) ∗
          calleeSaveFrame spCS rb0 ∗
          ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗
          ptsToUninit sp 0xd0 ∗
          ptsTo (sp + 0xd0#64) .full es ∗
          ptsTo (sp + 0x8f0#64) .full (List.replicate 128 0#8) ∗
          ptsTo (sp + 0x970#64) .full (poly16ToBytes msgPoly) ∗
          ptsTo (sp + 0xb70#64) .full (poly16ToBytes dot) ∗
          ptsToUninit (sp + 0xd70#64) 512 ∗
          ptsToUninit (sp + 0xf70#64) 2048 ∗ R) post) :
    Reaches onExit (pl.atomAddr encaps2Atom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp cap ∗
        ptsTo esPtr dqEs es ∗ ptsTo ekPtr dqEk ek ∗ R) post := by
  refine step_encaps2_p0_p4 hcode hmc_code hro_3b70 hro_3b80 hro_zetas hsym_mc hven0 hven1 hven2
    hsp0_al hcap hesLen hekLen hx8 hx0 hx1
    fun rb4 hsp_va hsp_al hsp4 hx8_4 hx9_4 hx10_4 hx11_4 hx12_4 hx19_4 hx20_4 hx21_4 hx24_4
        hv0_4 hv1_4 hv8_15_4 hv22_31_4 => ?_
  dsimp only at hsp_va hsp_al hsp4 hx10_4 hx20_4 hx21_4 hcont ⊢
  generalize _hspCS_def : rb0.sp - 128#64 = spCS at hsp_va hsp_al hsp4 hx10_4 hx20_4 hx21_4 hcont ⊢
  generalize _hsp_def : (spCS - 4096#64) - 0x770#64 = sp at hsp_va hsp_al hsp4 hx10_4 hx20_4 hx21_4 hcont ⊢
  have hsp_va' : sp.toNat + 6128 ≤ 2 ^ 64 := hsp_va
  have hsp_off (off : Nat) (hoff : off < 6128) : (sp + BitVec.ofNat 64 off).toNat = sp.toNat + off := by
    have ho : (BitVec.ofNat 64 off).toNat = off := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_add_of_lt (by rw [ho]; omega), ho]
  let tHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    (byteDecodeRaw 12 ((ek.drop (384 * i)).take 384)).map fun c => BitVec.ofNat 16 c
  let rHat : Array Poly16 := Array.ofFn (n := 3) fun ⟨i, _⟩ =>
    bytesToPoly16 ((es.drop (512 * i)).take 512)
  let msgPoly : Poly16 := (decodeAndDecompress 1 ((es.drop 2048).take 32)).map (BitVec.ofNat 16 ·)
  let tHat0 : Poly16 := (byteDecodeRaw 12 ((ek.drop 0).take 384)).map (BitVec.ofNat 16 ·)
  let tHat1 : Poly16 := (byteDecodeRaw 12 ((ek.drop 384).take 384)).map (BitVec.ofNat 16 ·)
  let tHat2 : Poly16 := (byteDecodeRaw 12 ((ek.drop 768).take 384)).map (BitVec.ofNat 16 ·)
  let es0 := (es.drop 0).take 512
  let es1 := (es.drop 512).take 512
  let es2 := (es.drop 1024).take 512
  let esTail := es.drop 1536
  have hes0_len : es0.length = 512 := by simp [es0, hesLen]
  have hes1_len : es1.length = 512 := by simp [es1, hesLen]
  have hes2_len : es2.length = 512 := by simp [es2, hesLen]
  have hesT_len : esTail.length = 544 := by simp [esTail, hesLen]
  have hes_split :
      ptsTo (sp + 0xd0#64) .full es =
      (pairSlots32 16 (sp + 0xd0#64) (polyPairFn (bytesToPoly16 es0)) ∗
       pairSlots32 16 (sp + 0x2d0#64) (polyPairFn (bytesToPoly16 es1)) ∗
       pairSlots32 16 (sp + 0x4d0#64) (polyPairFn (bytesToPoly16 es2)) ∗
       ptsTo (sp + 0x6d0#64) .full esTail) := by
    have heq_es : es = es0 ++ (es1 ++ (es2 ++ esTail)) := by
      dsimp only [es0, es1, es2, esTail]
      rw [List.drop_zero,
          show (es.drop 1024).take 512 ++ es.drop 1536 = es.drop 1024 by
            have := List.take_append_drop 512 (es.drop 1024); rw [List.drop_drop] at this; exact this,
          show (es.drop 512).take 512 ++ es.drop 1024 = es.drop 512 by
            have := List.take_append_drop 512 (es.drop 512); rw [List.drop_drop] at this; exact this,
          List.take_append_drop]
    conv_lhs => rw [heq_es]
    rw [ptsTo_append (by rw [hes0_len, List.length_append, hes1_len, List.length_append, hes2_len, hesT_len]; decide),
        hes0_len, show (sp + 0xd0#64) + BitVec.ofNat 64 512 = sp + 0x2d0#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo_append (by rw [hes1_len, List.length_append, hes2_len, hesT_len]; decide),
        hes1_len, show (sp + 0x2d0#64) + BitVec.ofNat 64 512 = sp + 0x4d0#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo_append (by rw [hes2_len, hesT_len]; decide),
        hes2_len, show (sp + 0x4d0#64) + BitVec.ofNat 64 512 = sp + 0x6d0#64 by rw [BitVec.add_assoc]; rfl,
        ptsTo512_eq_pairSlots16 (sp + 0xd0#64) es0 hes0_len (by rw [hsp_off 0xd0 (by decide)]; omega),
        ptsTo512_eq_pairSlots16 (sp + 0x2d0#64) es1 hes1_len (by rw [hsp_off 0x2d0 (by decide)]; omega),
        ptsTo512_eq_pairSlots16 (sp + 0x4d0#64) es2 hes2_len (by rw [hsp_off 0x4d0 (by decide)]; omega),
        ← pairSlots32_eq_pairSlots, ← pairSlots32_eq_pairSlots, ← pairSlots32_eq_pairSlots]
    rfl
  have ht0_slots : ptsTo (sp + 0xf70#64) .full (poly16ToBytes tHat0) =
      pairSlots32 16 (sp + 0xf70#64) (polyPairFn tHat0) :=
    ptsTo_poly16_eq_pairSlots32 (sp + 0xf70#64) tHat0
      (byteDecode12_poly16_size _ (by simp [hekLen])) (by rw [hsp_off 0xf70 (by decide)]; omega)
  have ht1_slots : ptsTo (sp + 0x1170#64) .full (poly16ToBytes tHat1) =
      pairSlots32 16 (sp + 0x1170#64) (polyPairFn tHat1) :=
    ptsTo_poly16_eq_pairSlots32 (sp + 0x1170#64) tHat1
      (byteDecode12_poly16_size _ (by simp [hekLen])) (by rw [hsp_off 0x1170 (by decide)]; omega)
  have ht2_slots : ptsTo (sp + 0x1370#64) .full (poly16ToBytes tHat2) =
      pairSlots32 16 (sp + 0x1370#64) (polyPairFn tHat2) :=
    ptsTo_poly16_eq_pairSlots32 (sp + 0x1370#64) tHat2
      (byteDecode12_poly16_size _ (by simp [hekLen])) (by rw [hsp_off 0x1370 (by decide)]; omega)
  have hbupd_init :
      (ptsTo (sp + 0xb70#64) .full (List.replicate 512 0#8) ∗ ptsToUninit (sp + 0x1570#64) 512) ⊢
      AtomSep.bupd (uninitSlots sp 0xb70 16 32 ∗ uninitSlots sp 0x1570 16 32) := by
    refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full _ _)) ?_
    rw [List.length_replicate, show (512 : Nat) = 16 * 32 from rfl,
        ptsToUninit_eq_uninitSlots sp 0xb70 16 32 (by decide),
        ptsToUninit_eq_uninitSlots sp 0x1570 16 32 (by decide)]
    exact AtomSep.bupd_frame_r _ _
  refine with_roData_ptsTo lanon_20fd3809e27370e8d94213001821c248_0Atom hro_zetas (hlen := rfl)
    (hk := fun _hal_z _hbnd_z => ?_)
  let zBase := pl.atomAddr lanon_20fd3809e27370e8d94213001821c248_0Atom.id
  have hsp0_slot :
      ptsTo sp .full (leBytes128 0#128) =
      ptsTo sp .full (leBytes128 ((fun _ : Fin 32 => 0#128) ⟨12, by decide⟩)) := rfl
  have hspill0_slot :
      pairSlots32 6 (sp + 0x10#64) (fun _ => (0#128, 0#128)) =
      pairSlots32 6 (sp + 0x10#64) (accSpillFn (fun _ => 0#128)) := rfl
  sep_rw [zetas_split_slots zBase, hes_split, ht0_slots, ht1_slots,
          hsp0_slot, hspill0_slot, hbupd_init]
  refine with_subAtom hcode (subslice_p5 pl) (hstep := ?_)
  have hacc0 : accRegsInv rb4 (fun _ => 0#128) := by
    dsimp only [accRegsInv]
    exact ⟨hv0_4, hv22_31_4.1, hv22_31_4.2.1, hv22_31_4.2.2.1, hv22_31_4.2.2.2.1,
      hv22_31_4.2.2.2.2.1, hv22_31_4.2.2.2.2.2.1, hv22_31_4.2.2.2.2.2.2.1,
      hv22_31_4.2.2.2.2.2.2.2.1, hv22_31_4.2.2.2.2.2.2.2.2.1, hv22_31_4.2.2.2.2.2.2.2.2.2,
      hv8_15_4.1, hv8_15_4.2.1, hv8_15_4.2.2.1, hv8_15_4.2.2.2.1,
      hv8_15_4.2.2.2.2.1, hv8_15_4.2.2.2.2.2.1, hv8_15_4.2.2.2.2.2.2.1,
      hv8_15_4.2.2.2.2.2.2.2, hv1_4⟩
  -- Outer iterations j = 0, 1 via `step_p5_j01`
  let pl5 := shiftPl pl (pl.atomAddr encaps2Atom.id + 0x0bdc#64)
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_p5_j01 (pl5 := pl5) (r0 := bytesToPoly16 es0) (r1 := bytesToPoly16 es1)
      (tHat0 := tHat0) (tHat1 := tHat1)
      hsp_va hsp_al hsp4 hx8_4 hx9_4 hx10_4 hx11_4 hx12_4 hx20_4 hx21_4 hacc0
      fun rb5_1 hsp5_1 hx8_5_1 hx9_5_1 hx10_j2 hx11_5_1 hx12_5_1 hx19_5_1 hx20_j2 hx21_5_1 hx24_5_1 hacc2 => ?_)
  let acc1 := nextAcc (neonPolyNttMul16 tHat0 (bytesToPoly16 es0)) (fun _ => 0#128)
  let acc2 := nextAcc (neonPolyNttMul16 tHat1 (bytesToPoly16 es1)) acc1
  -- Outer iteration j = 2 -> exits to `+0x0f5c`!
  -- Rewrite remaining `pairSlots32` for `es0, es1, tHat0, tHat1` back to `ptsTo` BEFORE `step_p5_j2`
  -- so `sep_cancel` only sees two `pairSlots32 16` atoms (`es2` and `tHat2`)!
  sep_rw [← ht0_slots, ← ht1_slots, ht2_slots]
  refine Reaches.mono_pre (by sep_cancel; exact Entails.rfl)
    (step_p5_j2 (pl5 := pl5) (r2 := bytesToPoly16 es2) (tHat2 := tHat2)
      hsp_al hsp5_1 hx8_5_1 hx9_5_1 hx10_j2 hx11_5_1 hx12_5_1 hx20_j2 hx21_5_1 hacc2
      fun rb5 hsp5 hx19_5 hx24_5 => ?_)
  rw [show pl5.atomAddr segP5.id + 0x380#64 =
      pl.atomAddr encaps2Atom.id + 0x0f5c#64 by dsimp [pl5, shiftPl]; rw [BitVec.add_assoc]; rfl]
  let acc3 := nextAcc (neonPolyNttMul16 tHat2 (bytesToPoly16 es2)) acc2
  let dot : Poly16 := (List.range 3).foldl
    (fun acc j =>
      let prod := neonPolyNttMul16 (tHat.getD j #[]) (rHat.getD j #[])
      Array.ofFn (n := 256) fun ⟨i, _⟩ => acc.getD i 0#16 + prod.getD i 0#16)
    (Array.replicate 256 0#16)
  have hacc3_eq_dot (vIdx : Fin 32) : acc3 vIdx = PolyVec128 dot vIdx := by
    have ht0 : tHat.getD 0 #[] = tHat0 := by simp [tHat, tHat0, Array.getD]
    have ht1 : tHat.getD 1 #[] = tHat1 := by simp [tHat, tHat1, Array.getD]
    have ht2 : tHat.getD 2 #[] = tHat2 := by simp [tHat, tHat2, Array.getD]
    have hr0 : rHat.getD 0 #[] = bytesToPoly16 es0 := by simp [rHat, es0, Array.getD]
    have hr1 : rHat.getD 1 #[] = bytesToPoly16 es1 := by simp [rHat, es1, Array.getD]
    have hr2 : rHat.getD 2 #[] = bytesToPoly16 es2 := by simp [rHat, es2, Array.getD]
    have hfold := dotFold3_eq_polyVec128 tHat rHat vIdx
    dsimp only at hfold
    rw [ht0, ht1, ht2, hr0, hr1, hr2] at hfold
    dsimp only [acc3, acc2, acc1, nextAcc]
    exact hfold
  have hdot_ptsTo :
      pairSlots 16 (sp + 0xb70#64) (fun c => (acc3 ⟨(2 * c) % 32, by omega⟩, acc3 ⟨(2 * c + 1) % 32, by omega⟩)) =
      ptsTo (sp + 0xb70#64) .full (poly16ToBytes dot) := by
    rw [pairSlots_congr 16 (sp + 0xb70#64) (g := polyPairFn dot) (fun c _ => by
      dsimp only [polyPairFn]; exact Prod.ext (hacc3_eq_dot _) (hacc3_eq_dot _)),
      pairSlots_eq_ptsTo 16 (sp + 0xb70#64) _ (by rw [hsp_off 0xb70 (by decide)]; omega)]
    unfold poly16ToBytes; rfl
  have hbupd_end :
      (ptsTo sp .full (leBytes128 (acc3 ⟨12, by decide⟩)) ∗
       pairSlots32 6 (sp + 0x10#64) (accSpillFn acc3) ∗
       ptsTo (sp + 0xf70#64) .full (poly16ToBytes tHat0) ∗
       ptsTo (sp + 0x1170#64) .full (poly16ToBytes tHat1) ∗
       pairSlots32 16 (sp + 0x1370#64) (polyPairFn tHat2) ∗
       pairSlots 16 (sp + 0x1570#64) (polyPairFn (neonPolyNttMul16 tHat2 (bytesToPoly16 es2)))) ⊢
      AtomSep.bupd (ptsToUninit sp 0xd0 ∗ ptsToUninit (sp + 0xf70#64) 2048) := by
    rw [pairSlots32_eq_pairSlots, ← ht2_slots]
    have hd0 : (ptsTo sp .full (leBytes128 (acc3 ⟨12, by decide⟩)) ∗
        pairSlots 6 (sp + 0x10#64) (accSpillFn acc3)) ⊢ AtomSep.bupd (ptsToUninit sp 0xd0) := by
      refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
        (pairSlots_to_ptsToUninit 6 (sp + 0x10#64) _ (by rw [hsp_off 0x10 (by decide)]; omega))) ?_
      rw [leBytes128_length, show (0xd0 : Nat) = 16 + 32 * 6 from rfl, ptsToUninit_add (by decide),
          show BitVec.ofNat 64 16 = 0x10#64 from rfl]
      exact AtomSep.bupd_sepConj _ _
    have hf70 : (ptsTo (sp + 0xf70#64) .full (poly16ToBytes tHat0) ∗
        ptsTo (sp + 0x1170#64) .full (poly16ToBytes tHat1) ∗
        ptsTo (sp + 0x1370#64) .full (poly16ToBytes tHat2) ∗
        pairSlots 16 (sp + 0x1570#64) (polyPairFn (neonPolyNttMul16 tHat2 (bytesToPoly16 es2)))) ⊢
        AtomSep.bupd (ptsToUninit (sp + 0xf70#64) 2048) := by
      refine Entails.trans (sepConj_mono (ptsTo_uninit_of_full _ _)
        (sepConj_mono (ptsTo_uninit_of_full _ _)
          (sepConj_mono (ptsTo_uninit_of_full _ _)
            (pairSlots_to_ptsToUninit 16 (sp + 0x1570#64) _ (by rw [hsp_off 0x1570 (by decide)]; omega))))) ?_
      rw [poly16ToBytes_length, poly16ToBytes_length, poly16ToBytes_length,
          show (32 * 16 : Nat) = 512 from rfl,
          show (2048 : Nat) = 512 + (512 + (512 + 512)) from rfl,
          ptsToUninit_add (by decide), ptsToUninit_add (by decide), ptsToUninit_add (by decide),
          show (sp + 0xf70#64) + BitVec.ofNat 64 512 = sp + 0x1170#64 by rw [BitVec.add_assoc]; rfl,
          show (sp + 0x1170#64) + BitVec.ofNat 64 512 = sp + 0x1370#64 by rw [BitVec.add_assoc]; rfl,
          show (sp + 0x1370#64) + BitVec.ofNat 64 512 = sp + 0x1570#64 by rw [BitVec.add_assoc]; rfl]
      exact Entails.trans (sepConj_mono_right _
        (Entails.trans (sepConj_mono_right _ (AtomSep.bupd_sepConj _ _)) (AtomSep.bupd_sepConj _ _)))
        (AtomSep.bupd_sepConj _ _)
    refine Entails.trans ?_ (Entails.trans (sepConj_mono hd0 hf70) (AtomSep.bupd_sepConj _ _))
    sep_cancel
  sep_rw [hdot_ptsTo, hbupd_end, ← hes_split]
  refine Reaches.mono_pre (by sep_cancel)
    (hcont rb5 hsp_va hsp_al
      hsp5
      (hx19_5.trans (hx19_5_1.trans hx19_4))
      ⟨hx24_5.1.trans (hx24_5_1.1.trans hx24_4.1),
       hx24_5.2.1.trans (hx24_5_1.2.1.trans hx24_4.2.1),
       hx24_5.2.2.1.trans (hx24_5_1.2.2.1.trans hx24_4.2.2.1),
       hx24_5.2.2.2.trans (hx24_5_1.2.2.2.trans hx24_4.2.2.2)⟩)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps2DeserMul
