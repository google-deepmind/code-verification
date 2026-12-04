/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedStepTac -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Track D Reusable `serialize_12` Loop Steppers (`FromSeedEncodeSer`)

Proves the 7 unique `16`-iteration NEON `serialize_12` sub-atom loops (`tHat0`, `tHat1`, `tHat2`,
`serA0`, `serA12`, `serB0`, `serB12`, covering all `9` `byteEncode 12` loops across
`+0x6bd8 .. +0x77c0` of `generateKeypairAtom`) via a shared `16`-iteration induction combinator
`step_ser12_16_iters` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer

open Arm64 (leBytes16 leBytes32 leBytes128)
open Arm64.Process (ProcessOutcome)
open Carbon (
  Dfrac SepProp emp MachineRegs Reaches regsOwn ptsTo ptsTo_append ptsToUninit
)
open Carbon.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSubBase (poly32Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedMulBase (
  polyQ0Bytes polyQ1Bytes polyQ2Bytes polyQ3Bytes ptsTo_poly32Bytes_quarters
)
open LibsignalBinary.Proofs.Crypto.MlKem.FromSeedSerBase (
  ser12PairBytes ser12Signed_eq_slice reaches_split_ptsTo24 merge_ptsTo24_ser12
  ser12OutSlicesFrom ser12ZeroSlices_init ser12ZeroSlice_eq ser12OutSlices_merge_byteEncode
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  mlkemQ Poly Poly16 byteEncode
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents
)

/-! ## 1. `16`-Pair Input Slicing & Generic `16`-Iteration `serialize_12` Combinator -/

@[expose] def ser12InSlicesFrom (src : BitVec 64) (dq : Dfrac)
    (g : Fin 32 → BitVec 128) (c : Nat) : Nat → SepProp
  | 0 => emp
  | n + 1 =>
    ptsTo (src + BitVec.ofNat 64 (32 * c)) dq
      (leBytes128 (g ⟨(2 * c) % 32, by omega⟩) ++
       leBytes128 (g ⟨(2 * c + 1) % 32, by omega⟩)) ∗
    ser12InSlicesFrom src dq g (c + 1) n

private theorem split_quarter_pairs (addr : BitVec 64) (dq : Dfrac)
    (p0 p1 p2 p3 : List (BitVec 8))
    (h0 : p0.length = 32) (h1 : p1.length = 32) (h2 : p2.length = 32) (h3 : p3.length = 32) :
    ptsTo addr dq ((p0 ++ p1) ++ (p2 ++ p3)) =
      (ptsTo addr dq p0 ∗ ptsTo (addr + 0x20#64) dq p1 ∗
       ptsTo (addr + 0x40#64) dq p2 ∗ ptsTo (addr + 0x60#64) dq p3) := by
  have h01 : (p0 ++ p1).length = 0x40 := by simp [h0, h1]
  have h23 : (p2 ++ p3).length = 0x40 := by simp [h2, h3]
  rw [ptsTo_append (by rw [h01, h23]; decide), h01,
      ptsTo_append (by rw [h0, h1]; decide), h0,
      ptsTo_append (by rw [h2, h3]; decide), h2]
  have ha : (addr + 0x40#64) + 0x20#64 = addr + 0x60#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha]; sep_perm

theorem ptsTo_poly32Bytes_to_ser12InSlices (src : BitVec 64) (dq : Dfrac)
    (g : Fin 32 → BitVec 128) :
    ptsTo src dq (poly32Bytes g) = ser12InSlicesFrom src dq g 0 16 := by
  rw [ptsTo_poly32Bytes_quarters src dq g]
  dsimp only [polyQ0Bytes, polyQ1Bytes, polyQ2Bytes, polyQ3Bytes]
  rw [split_quarter_pairs src dq _ _ _ _ (by simp) (by simp) (by simp) (by simp),
      split_quarter_pairs (src + 0x80#64) dq _ _ _ _ (by simp) (by simp) (by simp) (by simp),
      split_quarter_pairs (src + 0x100#64) dq _ _ _ _ (by simp) (by simp) (by simp) (by simp),
      split_quarter_pairs (src + 0x180#64) dq _ _ _ _ (by simp) (by simp) (by simp) (by simp)]
  dsimp only [ser12InSlicesFrom]
  simp only [Nat.mul_zero, Nat.zero_add, BitVec.add_zero, BitVec.add_assoc]
  change _ =
    (ptsTo src dq (leBytes128 (g 0) ++ leBytes128 (g 1)) ∗
     ptsTo (src + 32#64) dq (leBytes128 (g 2) ++ leBytes128 (g 3)) ∗
     ptsTo (src + 64#64) dq (leBytes128 (g 4) ++ leBytes128 (g 5)) ∗
     ptsTo (src + 96#64) dq (leBytes128 (g 6) ++ leBytes128 (g 7)) ∗
     ptsTo (src + 128#64) dq (leBytes128 (g 8) ++ leBytes128 (g 9)) ∗
     ptsTo (src + 160#64) dq (leBytes128 (g 10) ++ leBytes128 (g 11)) ∗
     ptsTo (src + 192#64) dq (leBytes128 (g 12) ++ leBytes128 (g 13)) ∗
     ptsTo (src + 224#64) dq (leBytes128 (g 14) ++ leBytes128 (g 15)) ∗
     ptsTo (src + 256#64) dq (leBytes128 (g 16) ++ leBytes128 (g 17)) ∗
     ptsTo (src + 288#64) dq (leBytes128 (g 18) ++ leBytes128 (g 19)) ∗
     ptsTo (src + 320#64) dq (leBytes128 (g 20) ++ leBytes128 (g 21)) ∗
     ptsTo (src + 352#64) dq (leBytes128 (g 22) ++ leBytes128 (g 23)) ∗
     ptsTo (src + 384#64) dq (leBytes128 (g 24) ++ leBytes128 (g 25)) ∗
     ptsTo (src + 416#64) dq (leBytes128 (g 26) ++ leBytes128 (g 27)) ∗
     ptsTo (src + 448#64) dq (leBytes128 (g 28) ++ leBytes128 (g 29)) ∗
     ptsTo (src + 480#64) dq (leBytes128 (g 30) ++ leBytes128 (g 31)) ∗ emp)
  sep_perm

private theorem truncate16_zext128 (x : BitVec 16) :
    (x.zeroExtend 128).truncate 16 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.truncate_eq_setWidth, hk]

private theorem readReg64_gpr8 (r : MachineRegs) : r.readReg64 (.gpr 8#5) = r.x8 := rfl
private theorem readReg64_gpr9 (r : MachineRegs) : r.readReg64 (.gpr 9#5) = r.x9 := rfl

@[expose] def dstUninit24 (dst : BitVec 64) : SepProp :=
  ptsToUninit dst 4 ∗ ptsToUninit (dst + 4#64) 2 ∗
  ptsToUninit (dst + 6#64) 4 ∗ ptsToUninit (dst + 10#64) 2 ∗
  ptsToUninit (dst + 12#64) 4 ∗ ptsToUninit (dst + 16#64) 2 ∗
  ptsToUninit (dst + 18#64) 4 ∗ ptsToUninit (dst + 22#64) 2

private theorem finish_ser12_iter {onExit : ProcessOutcome → Prop}
    {pc srcCur dstCur : BitVec 64} {dq : Dfrac} {sub : CodeAtom} {pl' : LinkPlacement}
    {r : MachineRegs} {w0 w6 w12 w18 : BitVec 32} {h4 h10 h16 h22 : BitVec 16}
    {v0 v1 : BitVec 128} {P R' : SepProp} {post : BitVec 64 → SepProp}
    (hbs : leBytes32 w0 ++ leBytes16 h4 ++ leBytes32 w6 ++ leBytes16 h10 ++
        leBytes32 w12 ++ leBytes16 h16 ++ leBytes32 w18 ++ leBytes16 h22 =
      ser12PairBytes v0 v1)
    (hcont : Reaches onExit pc
      (CodeAtomLoaded sub pl' ∗ regsOwn r ∗
       ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
       ptsTo dstCur .full (ser12PairBytes v0 v1) ∗ R') post)
    (hperm : P ⊢
      (ptsTo dstCur .full (leBytes32 w0) ∗ ptsTo (dstCur + 4#64) .full (leBytes16 h4) ∗
       ptsTo (dstCur + 6#64) .full (leBytes32 w6) ∗ ptsTo (dstCur + 10#64) .full (leBytes16 h10) ∗
       ptsTo (dstCur + 12#64) .full (leBytes32 w12) ∗ ptsTo (dstCur + 16#64) .full (leBytes16 h16) ∗
       ptsTo (dstCur + 18#64) .full (leBytes32 w18) ∗ ptsTo (dstCur + 22#64) .full (leBytes16 h22)) ∗
      (CodeAtomLoaded sub pl' ∗ regsOwn r ∗
       ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗ R') := by
      sep_frame) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  rw [merge_ptsTo24_ser12 dstCur, hbs]
  exact Reaches.mono_pre (by sep_perm) hcont

theorem step_ser12_16_iters {onExit : ProcessOutcome → Prop}
    {sub : CodeAtom} {pl' : LinkPlacement} {stopOff src dst : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int}
    (Inv : Nat → MachineRegs → Prop) (ExitInv : MachineRegs → Prop)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hstep : ∀ (c : Nat) (_hc : c < 16) (srcCur dstCur : BitVec 64)
      (_hsrc : srcCur = src + BitVec.ofNat 64 (32 * c))
      (_hdst : dstCur = dst + BitVec.ofNat 64 (24 * c))
      (v0 v1 : BitVec 128) (rb : MachineRegs) (R' : SepProp),
      Inv c rb →
      ((c < 15 → ∀ rb' : MachineRegs, Inv (c + 1) rb' →
         Reaches onExit (pl'.atomAddr sub.id + 0#64)
           (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗
            ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
            ptsTo dstCur .full (ser12PairBytes v0 v1) ∗ R') post) ∧
       (c = 15 → ∀ rb' : MachineRegs, ExitInv rb' →
         Reaches onExit (pl'.atomAddr sub.id + stopOff)
           (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗
            ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
            ptsTo dstCur .full (ser12PairBytes v0 v1) ∗ R') post)) →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗
         ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
         dstUninit24 dstCur ∗ R') post)
    {rb0 : MachineRegs} (h0 : Inv 0 rb0)
    (hcont : ∀ rb' : MachineRegs, ExitInv rb' →
      Reaches onExit (pl'.atomAddr sub.id + stopOff)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr sub.id + 0#64)
      (CodeAtomLoaded sub pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
       ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  let g := PolyVec128 p16
  rw [ptsTo_poly32Bytes_to_ser12InSlices src dq g, ser12ZeroSlices_init dst]
  have hgen : ∀ (c n : Nat) (hn : 0 < n) (hcn : c + n = 16) (rb : MachineRegs) (Pref : SepProp),
      Inv c rb →
      (∀ rb' : MachineRegs, ExitInv rb' →
        Reaches onExit (pl'.atomAddr sub.id + stopOff)
          (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗
           ser12InSlicesFrom src dq g c n ∗
           ser12OutSlicesFrom dst (byteEncode 12 f) c n ∗ Pref) post) →
      Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗
         ser12InSlicesFrom src dq g c n ∗
         ser12OutSlicesFrom dst (List.replicate 384 0#8) c n ∗ Pref) post := by
    intro c n
    induction n generalizing c with
    | zero => intro hn; omega
    | succ m ih =>
      intro _ hcn rb Pref hinv hdone
      have hc16 : c < 16 := by omega
      let i0 : Fin 32 := ⟨2 * c, by omega⟩; let i1 : Fin 32 := ⟨2 * c + 1, by omega⟩
      let v0 : BitVec 128 := g i0; let v1 : BitVec 128 := g i1
      let srcCur : BitVec 64 := src + BitVec.ofNat 64 (32 * c)
      let dstCur : BitVec 64 := dst + BitVec.ofNat 64 (24 * c)
      have hf0 : (⟨(2 * c) % 32, by omega⟩ : Fin 32) = i0 := Fin.ext (Nat.mod_eq_of_lt (by omega))
      have hf1 : (⟨(2 * c + 1) % 32, by omega⟩ : Fin 32) = i1 := Fin.ext (Nat.mod_eq_of_lt (by omega))
      dsimp only [ser12InSlicesFrom, ser12OutSlicesFrom]
      rw [hf0, hf1, ser12ZeroSlice_eq c hc16]
      change Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (CodeAtomLoaded sub pl' ∗ regsOwn rb ∗
         (ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
          ser12InSlicesFrom src dq g (c + 1) m) ∗
         (ptsTo dstCur .full (List.replicate 24 0#8) ∗
          ser12OutSlicesFrom dst (List.replicate 384 0#8) (c + 1) m) ∗ Pref) post
      refine Reaches.mono_pre (by sep_perm)
        (reaches_split_ptsTo24 (dst := dstCur) (bs := List.replicate 24 0#8) (by decide)
          (P := CodeAtomLoaded sub pl' ∗ regsOwn rb ∗
            ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
            ser12InSlicesFrom src dq g (c + 1) m ∗
            ser12OutSlicesFrom dst (List.replicate 384 0#8) (c + 1) m ∗ Pref) ?_)
      change Reaches onExit (pl'.atomAddr sub.id + 0#64)
        (dstUninit24 dstCur ∗ CodeAtomLoaded sub pl' ∗ regsOwn rb ∗
         ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
         ser12InSlicesFrom src dq g (c + 1) m ∗
         ser12OutSlicesFrom dst (List.replicate 384 0#8) (c + 1) m ∗ Pref) post
      refine Reaches.mono_pre (by sep_perm)
        (hstep c hc16 srcCur dstCur rfl rfl v0 v1 rb
          (ser12InSlicesFrom src dq g (c + 1) m ∗
           ser12OutSlicesFrom dst (List.replicate 384 0#8) (c + 1) m ∗ Pref)
          hinv ⟨fun hlt rb' hinv' => ?_, fun heq rb' hexit => ?_⟩)
      · have hser : ser12PairBytes v0 v1 = Carbon.Pure.readSlice (byteEncode 12 f) (24 * c) 24 :=
          ser12Signed_eq_slice hb hB hr hcanon hc16
        rw [hser]
        refine Reaches.mono_pre (by sep_perm)
          (ih (c + 1) (by omega) (by omega) rb'
            (ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
             ptsTo dstCur .full (Carbon.Pure.readSlice (byteEncode 12 f) (24 * c) 24) ∗ Pref)
            hinv' fun rbF hexF => ?_)
        have hgoal := hdone rbF hexF
        dsimp only [ser12InSlicesFrom, ser12OutSlicesFrom] at hgoal
        rw [hf0, hf1] at hgoal
        change Reaches onExit (pl'.atomAddr sub.id + stopOff)
          (CodeAtomLoaded sub pl' ∗ regsOwn rbF ∗
           (ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗
            ser12InSlicesFrom src dq g (c + 1) m) ∗
           (ptsTo dstCur .full (Carbon.Pure.readSlice (byteEncode 12 f) (24 * c) 24) ∗
            ser12OutSlicesFrom dst (byteEncode 12 f) (c + 1) m) ∗ Pref) post at hgoal
        exact Reaches.mono_pre (by sep_perm) hgoal
      · subst heq; have hm0 : m = 0 := by omega
        subst hm0
        rw [ser12Signed_eq_slice hb hB hr hcanon hc16]
        have hgoal := hdone rb' hexit
        dsimp only [ser12InSlicesFrom, ser12OutSlicesFrom] at hgoal; rw [hf0, hf1] at hgoal
        change Reaches onExit (pl'.atomAddr sub.id + stopOff)
          (CodeAtomLoaded sub pl' ∗ regsOwn rb' ∗
           (ptsTo srcCur dq (leBytes128 v0 ++ leBytes128 v1) ∗ emp) ∗
           (ptsTo dstCur .full (Carbon.Pure.readSlice (byteEncode 12 f) (24 * 15) 24) ∗ emp) ∗
           Pref) post at hgoal
        exact Reaches.mono_pre (by sep_perm) hgoal
  exact hgen 0 16 (by decide) rfl rb0 R h0 fun rb' hexit => by
    rw [← ptsTo_poly32Bytes_to_ser12InSlices src dq g, ser12OutSlices_merge_byteEncode dst f]
    exact hcont rb' hexit

/-! ## 2. Sub-Atom Definitions for All 7 Unique `serialize_12` Loops -/

@[expose] def tHat0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6bd8 0x98
@[expose] def tHat0SubAtom : CodeAtom := subAtom 4400 tHat0Bytes
@[expose] def tHat1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6d20 0x98
@[expose] def tHat1SubAtom : CodeAtom := subAtom 4401 tHat1Bytes
@[expose] def tHat2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x6e44 0x98
@[expose] def tHat2SubAtom : CodeAtom := subAtom 4402 tHat2Bytes
@[expose] def serA0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x7054 0x9c
@[expose] def serA0SubAtom : CodeAtom := subAtom 4403 serA0Bytes
@[expose] def serA12Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x71a8 0x98
@[expose] def serA12SubAtom : CodeAtom := subAtom 4404 serA12Bytes
@[expose] def serB0Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x7490 0x98
@[expose] def serB0SubAtom : CodeAtom := subAtom 4405 serB0Bytes
@[expose] def serB12Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon27generate_keypair_compressedKj3_Kj480_KB1A_Kj960_Kj4a0_KB1A_Kj2_Kj80_KB1L_EB8Atom 0x75dc 0x98
@[expose] def serB12SubAtom : CodeAtom := subAtom 4406 serB12Bytes

/-! ## 3. Arithmetic Offset Helpers for Loop Pointers -/

private theorem bv_mul32_succ (c : Nat) :
    BitVec.ofNat 64 (32 * c) + 0x20#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
  rw [← BitVec.ofNat_add, show 32 * c + 32 = 32 * (c + 1) by omega]

private theorem bv_mul24_succ (c : Nat) :
    BitVec.ofNat 64 (24 * c) + 0x18#64 = BitVec.ofNat 64 (24 * (c + 1)) := by
  rw [← BitVec.ofNat_add, show 24 * c + 24 = 24 * (c + 1) by omega]

private theorem dstCur_0xc_advance (dst dstCur : BitVec 64) (c : Nat)
    (hdst : dstCur = dst + BitVec.ofNat 64 (24 * c)) :
    (dstCur + 0xc#64) + 0x18#64 =
      dst + BitVec.ofNat 64 (24 * (c + 1)) + 0xc#64 := by
  rw [hdst, BitVec.add_assoc (dst + _),
      show (0xc#64 : BitVec 64) + 0x18#64 = 0x18#64 + 0xc#64 from rfl,
      ← BitVec.add_assoc (dst + _), BitVec.add_assoc dst, bv_mul24_succ]

private theorem srcCur_0x10_advance (src srcCur : BitVec 64) (c : Nat)
    (hsrc : srcCur = src + BitVec.ofNat 64 (32 * c)) :
    (srcCur + 0x10#64) + 0x20#64 =
      src + BitVec.ofNat 64 (32 * (c + 1)) + 0x10#64 := by
  rw [hsrc, BitVec.add_assoc (src + _),
      show (0x10#64 : BitVec 64) + 0x20#64 = 0x20#64 + 0x10#64 from rfl,
      ← BitVec.add_assoc (src + _), BitVec.add_assoc src, bv_mul32_succ]

/-! ## 4. Loop 1: `tHat0SubAtom` (`+0x6bd8 .. +0x6c70`) -/

@[expose] def CalleeKeep (sp x19v x20v x21v x22v : BitVec 64) (rb : MachineRegs) : Prop :=
  rb.sp = sp ∧ rb.x29 = sp + 0x7550#64 ∧
  rb.x19 = x19v ∧ rb.x20 = x20v ∧ rb.x21 = x21v ∧ rb.x22 = x22v

theorem step_tHat0_loop {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp src dst x19v x21v x22v : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int} {rb0 : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : CalleeKeep sp x19v src x21v x22v rb0)
    (hx8 : rb0.x8 = 0#64) (hx9 : rb0.x9 = dst + 0xc#64)
    (hv0 : rb0.simd.v0 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v src x21v x22v rb' →
      Reaches onExit (pl'.atomAddr tHat0SubAtom.id + 0x98#64)
        (CodeAtomLoaded tHat0SubAtom pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr tHat0SubAtom.id + 0#64)
      (CodeAtomLoaded tHat0SubAtom pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
       ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  refine step_ser12_16_iters (stopOff := 0x98#64)
    (fun c rb => CalleeKeep sp x19v src x21v x22v rb ∧
      rb.x8 = BitVec.ofNat 64 (32 * c) ∧
      rb.x9 = dst + BitVec.ofNat 64 (24 * c) + 0xc#64 ∧
      rb.simd.v0 = dup8x16 0x0d01#16)
    (CalleeKeep sp x19v src x21v x22v)
    hb hB hr hcanon ?_
    ⟨hkeep, hx8, by simpa using hx9, hv0⟩ hcont
  intro c hc srcCur dstCur hsrc hdst v0 v1 rb R'
    ⟨⟨hsp, hfp, h19, h20, h21, h22⟩, hx8c, hx9c, hv0c⟩ ⟨hnext, hexit⟩
  rw [← hdst] at hx9c
  have hptr_in : Add.add src (BitVec.ofNat 64 (32 * c)) = srcCur := hsrc.symm
  dsimp only [dstUninit24]
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp h19 h20 h21 h22 hx8c hx9c hv0c ⊢
  cases hsp.symm; subst hfp h19 h20 h21 h22 hx8c hx9c hv0c
  ntt768_step
  rw [hptr_in]
  ntt768_chunk_steps (chunk := 12, latch := true) to 0x58
  detach_let_vals
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x94
  detach_let_vals

  by_cases hc15 : c < 15
  · sym_branch hbr
    · refine finish_ser12_iter (sub := tHat0SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hnext hc15 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
          bv_mul32_succ c, dstCur_0xc_advance dst dstCur c hdst, rfl⟩
    · exfalso; simp only [readReg64_gpr8] at hbr; clear *- hc15 hbr
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
            c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hbr (by decide)
  · have hc_eq : c = 15 := by omega
    subst hc_eq
    sym_branch hbr
    · simp only [readReg64_gpr8] at hbr; exact absurd hbr (by decide)
    · refine finish_ser12_iter (sub := tHat0SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hexit rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 5. Loops 2 & 3: `tHat1SubAtom` (`+0x6d20..+0x6db8`) & `tHat2SubAtom` (`+0x6e44..+0x6edc`) -/

theorem step_tHat1_loop {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp src dst x19v x20v x21v x22v : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int} {rb0 : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : CalleeKeep sp x19v x20v x21v x22v rb0)
    (hx10 : rb0.x10 = src - 0x200#64) (hx9 : rb0.x9 = 0x200#64) (hx8 : rb0.x8 = dst + 0xc#64)
    (hv0 : rb0.simd.v0 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v x20v x21v x22v rb' →
      Reaches onExit (pl'.atomAddr tHat1SubAtom.id + 0x98#64)
        (CodeAtomLoaded tHat1SubAtom pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr tHat1SubAtom.id + 0#64)
      (CodeAtomLoaded tHat1SubAtom pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
       ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  refine step_ser12_16_iters (stopOff := 0x98#64)
    (fun c rb => CalleeKeep sp x19v x20v x21v x22v rb ∧
      rb.x10 = src - 0x200#64 ∧
      rb.x9 = 0x200#64 + BitVec.ofNat 64 (32 * c) ∧
      rb.x8 = dst + BitVec.ofNat 64 (24 * c) + 0xc#64 ∧
      rb.simd.v0 = dup8x16 0x0d01#16)
    (CalleeKeep sp x19v x20v x21v x22v)
    hb hB hr hcanon ?_
    ⟨hkeep, hx10, by simpa using hx9, by simpa using hx8, hv0⟩ hcont
  intro c _hc srcCur dstCur hsrc hdst v0 v1 rb R'
    ⟨⟨hsp, hfp, h19, h20, h21, h22⟩, hx10c, hx9c, hx8c, hv0c⟩ ⟨hnext, hexit⟩
  rw [← hdst] at hx8c
  have hptr_in : Add.add (src - 0x200#64) (0x200#64 + BitVec.ofNat 64 (32 * c)) = srcCur := by
    change (src - 0x200#64) + (0x200#64 + BitVec.ofNat 64 (32 * c)) = _
    rw [← BitVec.add_assoc, BitVec.sub_add_cancel, ← hsrc]
  dsimp only [dstUninit24]
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp h19 h20 h21 h22 hx10c hx9c hx8c hv0c ⊢
  cases hsp.symm; subst hfp h19 h20 h21 h22 hx10c hx9c hx8c hv0c
  ntt768_step; ntt768_step
  rw [hptr_in]
  ntt768_chunk_steps (chunk := 12, latch := true) to 0x58
  detach_let_vals
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x94
  detach_let_vals

  by_cases hc15 : c < 15
  · sym_branch hbr
    · have hadv9 : (0x200#64 + BitVec.ofNat 64 (32 * c)) + 0x20#64 =
          0x200#64 + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul32_succ]
      refine finish_ser12_iter (sub := tHat1SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hnext hc15 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
          hadv9, dstCur_0xc_advance dst dstCur c hdst, rfl⟩
    · exfalso; simp only [readReg64_gpr9] at hbr; clear *- hc15 hbr
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
            c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hbr (by decide)
  · have hc_eq : c = 15 := by omega
    subst hc_eq
    sym_branch hbr
    · simp only [readReg64_gpr9] at hbr; exact absurd hbr (by decide)
    · refine finish_ser12_iter (sub := tHat1SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hexit rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_tHat2_loop {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp src dst x19v x20v x21v x22v : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int} {rb0 : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : CalleeKeep sp x19v x20v x21v x22v rb0)
    (hx10 : rb0.x10 = src - 0x400#64) (hx9 : rb0.x9 = 0x400#64) (hx8 : rb0.x8 = dst + 0xc#64)
    (hv0 : rb0.simd.v0 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v x20v x21v x22v rb' →
      Reaches onExit (pl'.atomAddr tHat2SubAtom.id + 0x98#64)
        (CodeAtomLoaded tHat2SubAtom pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr tHat2SubAtom.id + 0#64)
      (CodeAtomLoaded tHat2SubAtom pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
       ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  refine step_ser12_16_iters (stopOff := 0x98#64)
    (fun c rb => CalleeKeep sp x19v x20v x21v x22v rb ∧
      rb.x10 = src - 0x400#64 ∧
      rb.x9 = 0x400#64 + BitVec.ofNat 64 (32 * c) ∧
      rb.x8 = dst + BitVec.ofNat 64 (24 * c) + 0xc#64 ∧
      rb.simd.v0 = dup8x16 0x0d01#16)
    (CalleeKeep sp x19v x20v x21v x22v)
    hb hB hr hcanon ?_
    ⟨hkeep, hx10, by simpa using hx9, by simpa using hx8, hv0⟩ hcont
  intro c _hc srcCur dstCur hsrc hdst v0 v1 rb R'
    ⟨⟨hsp, hfp, h19, h20, h21, h22⟩, hx10c, hx9c, hx8c, hv0c⟩ ⟨hnext, hexit⟩
  rw [← hdst] at hx8c
  have hptr_in : Add.add (src - 0x400#64) (0x400#64 + BitVec.ofNat 64 (32 * c)) = srcCur := by
    change (src - 0x400#64) + (0x400#64 + BitVec.ofNat 64 (32 * c)) = _
    rw [← BitVec.add_assoc, BitVec.sub_add_cancel, ← hsrc]
  dsimp only [dstUninit24]
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp h19 h20 h21 h22 hx10c hx9c hx8c hv0c ⊢
  cases hsp.symm; subst hfp h19 h20 h21 h22 hx10c hx9c hx8c hv0c
  ntt768_step; ntt768_step
  rw [hptr_in]
  ntt768_chunk_steps (chunk := 12, latch := true) to 0x58
  detach_let_vals
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x94
  detach_let_vals

  by_cases hc15 : c < 15
  · sym_branch hbr
    · have hadv9 : (0x400#64 + BitVec.ofNat 64 (32 * c)) + 0x20#64 =
          0x400#64 + BitVec.ofNat 64 (32 * (c + 1)) := by
        rw [BitVec.add_assoc, bv_mul32_succ]
      refine finish_ser12_iter (sub := tHat2SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hnext hc15 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
          hadv9, dstCur_0xc_advance dst dstCur c hdst, rfl⟩
    · exfalso; simp only [readReg64_gpr9] at hbr; clear *- hc15 hbr
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
            c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hbr (by decide)
  · have hc_eq : c = 15 := by omega
    subst hc_eq
    sym_branch hbr
    · simp only [readReg64_gpr9] at hbr; exact absurd hbr (by decide)
    · refine finish_ser12_iter (sub := tHat2SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hexit rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 6. Loop 4: `serA0SubAtom` (`+0x7054 .. +0x70f0`, `0x9c` B) -/

theorem step_serA0_loop {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp src dst x19v x21v x22v : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int} {rb0 : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : CalleeKeep sp x19v dst x21v x22v rb0)
    (hx8 : rb0.x8 = src + 0x10#64) (hx9 : rb0.x9 = 0xfffffffffffffe80#64)
    (hv0 : rb0.simd.v0 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v dst x21v x22v rb' →
      Reaches onExit (pl'.atomAddr serA0SubAtom.id + 0x9c#64)
        (CodeAtomLoaded serA0SubAtom pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr serA0SubAtom.id + 0#64)
      (CodeAtomLoaded serA0SubAtom pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
       ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  refine step_ser12_16_iters (stopOff := 0x9c#64)
    (fun c rb => CalleeKeep sp x19v dst x21v x22v rb ∧
      rb.x8 = src + BitVec.ofNat 64 (32 * c) + 0x10#64 ∧
      rb.x9 = BitVec.ofNat 64 (24 * c) + 0xfffffffffffffe80#64 ∧
      rb.simd.v0 = dup8x16 0x0d01#16)
    (CalleeKeep sp x19v dst x21v x22v)
    hb hB hr hcanon ?_
    ⟨hkeep, by simpa using hx8, by simpa using hx9, hv0⟩ hcont
  intro c _hc srcCur dstCur hsrc hdst v0 v1 rb R'
    ⟨⟨hsp, hfp, h19, h20, h21, h22⟩, hx8c, hx9c, hv0c⟩ ⟨hnext, hexit⟩
  rw [← hsrc] at hx8c
  generalize hoff9 : BitVec.ofNat 64 (24 * c) + 0xfffffffffffffe80#64 = off9 at hx9c
  have hx10_eq : Add.add dst off9 = dstCur + 0xfffffffffffffe80#64 := by
    subst hoff9
    change dst + (BitVec.ofNat 64 (24 * c) + 0xfffffffffffffe80#64) = _
    rw [← BitVec.add_assoc, ← hdst]
  dsimp only [dstUninit24]
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp h19 h20 h21 h22 hx8c hx9c hv0c ⊢
  cases hsp.symm; cases hx9c.symm; subst hfp h19 h20 h21 h22 hx8c hv0c
  ntt768_step; ntt768_step
  rw [hx10_eq]
  ntt768_chunk_steps (chunk := 12, latch := true) to 0x5c
  detach_let_vals
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x98
  detach_let_vals

  by_cases hc15 : c < 15
  · sym_branch hbr
    · have hadv9 : off9 + 0x18#64 =
          BitVec.ofNat 64 (24 * (c + 1)) + 0xfffffffffffffe80#64 := by
        subst hoff9
        rw [BitVec.add_assoc, show (0xfffffffffffffe80#64 : BitVec 64) + 0x18#64 =
          0x18#64 + 0xfffffffffffffe80#64 from rfl, ← BitVec.add_assoc, bv_mul24_succ]
      refine finish_ser12_iter (sub := serA0SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hnext hc15 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
          srcCur_0x10_advance src srcCur c hsrc, hadv9, rfl⟩
    · exfalso; subst hoff9; clear *- hc15 hbr
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
            c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hbr (by decide)
  · have hc_eq : c = 15 := by omega
    subst hc_eq; subst hoff9
    sym_branch hbr
    · refine finish_ser12_iter (sub := serA0SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hexit rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 7. Loops 5–9: `serA12SubAtom`, `serB0SubAtom`, `serB12SubAtom` -/

theorem step_serA12_loop {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp src dst x20v x21v x22v : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int} {rb0 : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : CalleeKeep sp dst x20v x21v x22v rb0)
    (hx9 : rb0.x9 = src + 0x10#64) (hx8 : rb0.x8 = 0#64)
    (hv0 : rb0.simd.v0 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp dst x20v x21v x22v rb' →
      Reaches onExit (pl'.atomAddr serA12SubAtom.id + 0x98#64)
        (CodeAtomLoaded serA12SubAtom pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr serA12SubAtom.id + 0#64)
      (CodeAtomLoaded serA12SubAtom pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
       ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  refine step_ser12_16_iters (stopOff := 0x98#64)
    (fun c rb => CalleeKeep sp dst x20v x21v x22v rb ∧
      rb.x9 = src + BitVec.ofNat 64 (32 * c) + 0x10#64 ∧
      rb.x8 = BitVec.ofNat 64 (24 * c) ∧
      rb.simd.v0 = dup8x16 0x0d01#16)
    (CalleeKeep sp dst x20v x21v x22v)
    hb hB hr hcanon ?_
    ⟨hkeep, by simpa using hx9, hx8, hv0⟩ hcont
  intro c _hc srcCur dstCur hsrc hdst v0 v1 rb R'
    ⟨⟨hsp, hfp, h19, h20, h21, h22⟩, hx9c, hx8c, hv0c⟩ ⟨hnext, hexit⟩
  rw [← hsrc] at hx9c
  have hptr_out : Add.add dst (BitVec.ofNat 64 (24 * c)) = dstCur := hdst.symm
  dsimp only [dstUninit24]
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp h19 h20 h21 h22 hx9c hx8c hv0c ⊢
  cases hsp.symm; subst hfp h19 h20 h21 h22 hx9c hx8c hv0c
  ntt768_step; ntt768_step
  rw [hptr_out]
  ntt768_chunk_steps (chunk := 12, latch := true) to 0x5c
  detach_let_vals
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x94
  detach_let_vals

  by_cases hc15 : c < 15
  · sym_branch hbr
    · refine finish_ser12_iter (sub := serA12SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hnext hc15 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
          srcCur_0x10_advance src srcCur c hsrc, bv_mul24_succ c, rfl⟩
    · exfalso; simp only [readReg64_gpr8] at hbr; clear *- hc15 hbr
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
            c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hbr (by decide)
  · have hc_eq : c = 15 := by omega
    subst hc_eq
    sym_branch hbr
    · simp only [readReg64_gpr8] at hbr; exact absurd hbr (by decide)
    · refine finish_ser12_iter (sub := serA12SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hexit rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_serB0_loop {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp src dst x19v x20v x21v x22v : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int} {rb0 : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : CalleeKeep sp x19v x20v x21v x22v rb0)
    (hx10 : rb0.x10 = dst) (hx9 : rb0.x9 = src + 0x10#64) (hx8 : rb0.x8 = 0#64)
    (hv0 : rb0.simd.v0 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v x20v x21v x22v rb' →
      Reaches onExit (pl'.atomAddr serB0SubAtom.id + 0x98#64)
        (CodeAtomLoaded serB0SubAtom pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr serB0SubAtom.id + 0#64)
      (CodeAtomLoaded serB0SubAtom pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
       ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  refine step_ser12_16_iters (stopOff := 0x98#64)
    (fun c rb => CalleeKeep sp x19v x20v x21v x22v rb ∧
      rb.x10 = dst ∧
      rb.x9 = src + BitVec.ofNat 64 (32 * c) + 0x10#64 ∧
      rb.x8 = BitVec.ofNat 64 (24 * c) ∧
      rb.simd.v0 = dup8x16 0x0d01#16)
    (CalleeKeep sp x19v x20v x21v x22v)
    hb hB hr hcanon ?_
    ⟨hkeep, hx10, by simpa using hx9, hx8, hv0⟩ hcont
  intro c _hc srcCur dstCur hsrc hdst v0 v1 rb R'
    ⟨⟨hsp, hfp, h19, h20, h21, h22⟩, hx10c, hx9c, hx8c, hv0c⟩ ⟨hnext, hexit⟩
  rw [← hsrc] at hx9c
  have hptr_out : Add.add dst (BitVec.ofNat 64 (24 * c)) = dstCur := hdst.symm
  dsimp only [dstUninit24]
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp h19 h20 h21 h22 hx10c hx9c hx8c hv0c ⊢
  cases hsp.symm; subst hfp h19 h20 h21 h22 hx10c hx9c hx8c hv0c
  ntt768_step; ntt768_step
  rw [hptr_out]
  ntt768_chunk_steps (chunk := 12, latch := true) to 0x5c
  detach_let_vals
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x94
  detach_let_vals

  by_cases hc15 : c < 15
  · sym_branch hbr
    · refine finish_ser12_iter (sub := serB0SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hnext hc15 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
          srcCur_0x10_advance src srcCur c hsrc, bv_mul24_succ c, rfl⟩
    · exfalso; simp only [readReg64_gpr8] at hbr; clear *- hc15 hbr
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
            c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hbr (by decide)
  · have hc_eq : c = 15 := by omega
    subst hc_eq
    sym_branch hbr
    · simp only [readReg64_gpr8] at hbr; exact absurd hbr (by decide)
    · refine finish_ser12_iter (sub := serB0SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hexit rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem step_serB12_loop {onExit : ProcessOutcome → Prop}
    {pl' : LinkPlacement} {sp src dst x19v x21v x22v : BitVec 64} {dq : Dfrac}
    {p16 : Poly16} {f : Poly} {B : Int} {rb0 : MachineRegs} {R : SepProp}
    {post : BitVec 64 → SepProp}
    (hb : PolyBounded16 B p16) (hB : B < 3329) (hr : PolyRepresents p16 f)
    (hcanon : ∀ idx < 256, f.getD idx 0 < mlkemQ)
    (hkeep : CalleeKeep sp x19v dst x21v x22v rb0)
    (hx9 : rb0.x9 = src + 0x10#64) (hx8 : rb0.x8 = 0#64)
    (hv0 : rb0.simd.v0 = dup8x16 0x0d01#16)
    (hcont : ∀ rb' : MachineRegs, CalleeKeep sp x19v dst x21v x22v rb' →
      Reaches onExit (pl'.atomAddr serB12SubAtom.id + 0x98#64)
        (CodeAtomLoaded serB12SubAtom pl' ∗ regsOwn rb' ∗
         ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
         ptsTo dst .full (byteEncode 12 f) ∗ R) post) :
    Reaches onExit (pl'.atomAddr serB12SubAtom.id + 0#64)
      (CodeAtomLoaded serB12SubAtom pl' ∗ regsOwn rb0 ∗
       ptsTo src dq (poly32Bytes (PolyVec128 p16)) ∗
       ptsTo dst .full (List.replicate 384 0#8) ∗ R) post := by
  refine step_ser12_16_iters (stopOff := 0x98#64)
    (fun c rb => CalleeKeep sp x19v dst x21v x22v rb ∧
      rb.x9 = src + BitVec.ofNat 64 (32 * c) + 0x10#64 ∧
      rb.x8 = BitVec.ofNat 64 (24 * c) ∧
      rb.simd.v0 = dup8x16 0x0d01#16)
    (CalleeKeep sp x19v dst x21v x22v)
    hb hB hr hcanon ?_
    ⟨hkeep, by simpa using hx9, hx8, hv0⟩ hcont
  intro c _hc srcCur dstCur hsrc hdst v0 v1 rb R'
    ⟨⟨hsp, hfp, h19, h20, h21, h22⟩, hx9c, hx8c, hv0c⟩ ⟨hnext, hexit⟩
  rw [← hsrc] at hx9c
  have hptr_out : Add.add dst (BitVec.ofNat 64 (24 * c)) = dstCur := hdst.symm
  dsimp only [dstUninit24]
  cases rb; rename_i simd; cases simd
  dsimp only at hsp hfp h19 h20 h21 h22 hx9c hx8c hv0c ⊢
  cases hsp.symm; subst hfp h19 h20 h21 h22 hx9c hx8c hv0c
  ntt768_step; ntt768_step
  rw [hptr_out]
  ntt768_chunk_steps (chunk := 12, latch := true) to 0x5c
  detach_let_vals
  ntt768_chunk_steps (chunk := 16, latch := true) to 0x94
  detach_let_vals

  by_cases hc15 : c < 15
  · sym_branch hbr
    · refine finish_ser12_iter (sub := serB12SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hnext hc15 _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
          srcCur_0x10_advance src srcCur c hsrc, bv_mul24_succ c, rfl⟩
    · exfalso; simp only [readReg64_gpr8] at hbr; clear *- hc15 hbr
      rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
            c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact absurd hbr (by decide)
  · have hc_eq : c = 15 := by omega
    subst hc_eq
    sym_branch hbr
    · simp only [readReg64_gpr8] at hbr; exact absurd hbr (by decide)
    · refine finish_ser12_iter (sub := serB12SubAtom) (srcCur := srcCur) (dstCur := dstCur)
        (v0 := v0) (v1 := v1) (R' := R') ?_ ?_
      · subst_detached_lets; simp only [truncate16_zext128]; rfl
      · exact hexit rfl _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end LibsignalBinary.Proofs.Crypto.MlKem.FromSeedEncodeSer
