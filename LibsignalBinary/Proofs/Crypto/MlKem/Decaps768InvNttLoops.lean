/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.MlKem -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step

/-!
# Shared 16-Iteration `InvNTT` Stage-1 (`len = 2`) & Stage-2 (`len = 4`) Sub-Atoms (`Decaps768InvNttLoops`)

Proves ONCE the shared relocation-free 16-iteration NEON loops for Stage 1 (`len = 2`, `28` insns:
`0x1e84 .. 0x1ef4` == `0xc1a8 .. 0xc218`) and Stage 2 (`len = 4`, `22` insns:
`0x1f28 .. 0x1f80` == `0xc240 .. 0xc298`) shared by `InvNTT(w)` and `InvNTT(v')` in
`mlkem768::incremental::decapsulate_compressed_key` (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 500000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops

open Arm64 (leBytes128 word32OfBytesLE word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (Dfrac SepProp Entails MachineRegs Reaches subPState regsOwn ptsTo)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
  libcrux_ml_kem_cst16_off3f0Atom libcrux_ml_kem_cst16_off400Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly16 neonInvNttMontgomery16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 PolyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom shiftPl codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom zetasAtom
  vec32ToBytes vec16PairsFrom ptsTo_vec32ToBytes_eq_pairs32
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (
  hwZetaTblLayer2 hwInvNttLayer2Pair
  hwZetaTblLayer4 hwInvNttLayer4Pair
  hwInvNttTailVecs hwInvNttFull_polyVec128
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttB (
  step_subAtom_lift_regs
)

private theorem parent_len : decapsulateNeonAtom.bytes.length = 56724 :=
  Decaps768Defs.decapsulateNeonAtom_len
private theorem zetas_len : zetasAtom.bytes.length = 256 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private noncomputable def checkSlicesLoops (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesLoops xs' start rest

private def SlicesMatchLoops (orig : List (BitVec 8)) : List (Nat × List (BitVec 8)) → Prop
  | [] => True
  | (start, target) :: rest =>
    target = (orig.drop start).take target.length ∧ SlicesMatchLoops orig rest

private def slicesSortedLoops (pos : Nat) : List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, _) :: rest => decide (pos ≤ start) && slicesSortedLoops start rest

private theorem checkSlicesLoops_sound :
    ∀ (orig : List (BitVec 8)) (pos : Nat) (slices : List (Nat × List (BitVec 8))),
      slicesSortedLoops pos slices = true →
      checkSlicesLoops (orig.drop pos) pos slices = true →
      SlicesMatchLoops orig slices
  | _, _, [], _, _ => trivial
  | orig, pos, (start, target) :: rest, hsort, hchk => by
    simp only [slicesSortedLoops, Bool.and_eq_true, decide_eq_true_eq] at hsort
    simp only [checkSlicesLoops, Bool.and_eq_true] at hchk
    have hdrop : AtomSep.Process.fastDropBytes (start - pos) (orig.drop pos) = orig.drop start := by
      rw [AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop, Nat.add_sub_cancel' hsort.1]
    refine ⟨?_, ?_⟩
    · have h1 := hchk.1
      rw [hdrop] at h1
      cases hm : AtomSep.Process.fastMatchBytes target (orig.drop start) with
      | none => simp [hm] at h1
      | some rem =>
        have hs := AtomSep.Process.fastMatchBytes_sound target hm
        rw [hs, List.take_left]
    · exact checkSlicesLoops_sound orig start rest hsort.2 (hdrop ▸ hchk.2)

private theorem slice_eq_of_len_loops {orig target : List (BitVec 8)} {start len : Nat}
    (hm : target = (orig.drop start).take target.length)
    (hl : AtomSep.Process.fastLenBytes target = len := by rfl) :
    target = (orig.drop start).take len := by
  rw [AtomSep.Process.fastLenBytes_eq_length] at hl; exact hl ▸ hm

/-! ## 1. Pure Stage-1 & Stage-2 32-Vector Progression Maps -/

@[expose] def hwStage1Vecs (v0 : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun idx =>
    let c := idx.val / 2
    let p := hwInvNttLayer2Pair
      (v0 ⟨2 * c, by omega⟩) (v0 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer2 c)
    if idx.val % 2 = 0 then p.1 else p.2

theorem hwStage1Vecs_pair {c : Nat} (hc : c < 16) (v0 : Fin 32 → BitVec 128) :
    (hwStage1Vecs v0 ⟨2 * c, by omega⟩, hwStage1Vecs v0 ⟨2 * c + 1, by omega⟩) =
      hwInvNttLayer2Pair (v0 ⟨2 * c, by omega⟩) (v0 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer2 c) := by
  have hd0 : (2 * c) / 2 = c := by omega
  have hm0 : (2 * c) % 2 = 0 := by omega
  have hd1 : (2 * c + 1) / 2 = c := by omega
  have hm1 : (2 * c + 1) % 2 = 1 := by omega
  dsimp only [hwStage1Vecs]
  simp only [hd0, hm0, hd1, hm1, Nat.one_ne_zero, ↓reduceIte, Prod.mk.eta]

@[expose] def hwStage2Vecs (v1 : Fin 32 → BitVec 128) : Fin 32 → BitVec 128 :=
  fun idx =>
    let c := idx.val / 2
    let p := hwInvNttLayer4Pair
      (v1 ⟨2 * c, by omega⟩) (v1 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer4 c)
    if idx.val % 2 = 0 then p.1 else p.2

theorem hwStage2Vecs_pair {c : Nat} (hc : c < 16) (v1 : Fin 32 → BitVec 128) :
    (hwStage2Vecs v1 ⟨2 * c, by omega⟩, hwStage2Vecs v1 ⟨2 * c + 1, by omega⟩) =
      hwInvNttLayer4Pair (v1 ⟨2 * c, by omega⟩) (v1 ⟨2 * c + 1, by omega⟩) (hwZetaTblLayer4 c) := by
  have hd0 : (2 * c) / 2 = c := by omega
  have hm0 : (2 * c) % 2 = 0 := by omega
  have hd1 : (2 * c + 1) / 2 = c := by omega
  have hm1 : (2 * c + 1) % 2 = 1 := by omega
  dsimp only [hwStage2Vecs]
  simp only [hd0, hm0, hd1, hm1, Nat.one_ne_zero, ↓reduceIte, Prod.mk.eta]

theorem hwInvNttTail_stage12_eq {p0 : Poly16} (hp0 : p0.size = 256) :
    hwInvNttTailVecs (hwStage2Vecs (hwStage1Vecs (PolyVec128 p0))) =
      PolyVec128 (neonInvNttMontgomery16 p0) :=
  hwInvNttFull_polyVec128 hp0 (fun _ hc => hwStage1Vecs_pair hc _) (fun _ hc => hwStage2Vecs_pair hc _)

/-! ## 2. `.rodata` Slice, `ldp q, q` Decoding, & `vec16PairsFrom` Helpers -/

private theorem roData_zetas_slice (pl0 : LinkPlacement) {off len : Nat}
    (hbnd : off + len ≤ 256) :
    RODataAtomLoaded zetasAtom pl0 ⊢
      RODataAtomLoaded zetasAtom pl0 ∗
        ptsTo (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 off) .discarded
          (AtomSep.Pure.readSlice zetasAtom.bytes off len) := by
  conv => lhs; rw [AtomSep.pers_dup (RODataAtomLoaded zetasAtom pl0)]
  have hsize : zetasAtom.size = 256 := rfl
  exact AtomSep.sepConj_mono_right _
    (AtomSep.ObjLink.roDataAtomLoaded_extract_slice (atom := zetasAtom) (pl := pl0)
      (off := off) (len := len) (by omega) rfl rfl)

@[simp] private theorem word128OfBytesLE_pair_0 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 0 = a := by
  have hlen : 0 + 16 ≤ (leBytes128 a ++ leBytes128 b).length := by
    rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128]; omega
  have h := congrArg (fun l => word128OfBytesLE l 0) (AtomSep.Pure.leBytes128_word128OfBytesLE hlen)
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, List.drop_zero,
    List.take_left' (AtomSep.length_leBytes128 a), AtomSep.Pure.word128OfBytesLE_leBytes128] at h
  exact h

@[simp] private theorem word128OfBytesLE_pair_16 (a b : BitVec 128) :
    word128OfBytesLE (leBytes128 a ++ leBytes128 b) 16 = b := by
  have hlen : 16 + 16 ≤ (leBytes128 a ++ leBytes128 b).length := by
    rw [List.length_append, AtomSep.length_leBytes128, AtomSep.length_leBytes128]
  have h := congrArg (fun l => word128OfBytesLE l 0) (AtomSep.Pure.leBytes128_word128OfBytesLE hlen)
  have hdr : ((leBytes128 a ++ leBytes128 b).drop 16).take 16 = leBytes128 b := by
    rw [List.drop_left' (AtomSep.length_leBytes128 a)]
    exact List.take_of_length_le (by rw [AtomSep.length_leBytes128])
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128, hdr, AtomSep.Pure.word128OfBytesLE_leBytes128] at h
  exact h

private theorem bind_regs_after_code {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C R : SepProp} {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (C ∗ regsOwn rb ∗ R) post) :
    Reaches onExit pc (C ∗ regsOwn rb ∗ R) post :=
  h rb rfl

@[simp] private theorem vec16PairsFrom_zero (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (s : Nat) :
    vec16PairsFrom base dq vecs s 0 = AtomSep.emp := rfl

private theorem vec16PairsFrom_succ (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (s n : Nat) :
    vec16PairsFrom base dq vecs s (n + 1) =
      ptsTo (base + BitVec.ofNat 64 (32 * s)) dq
        (leBytes128 (vecs ⟨(2 * s) % 32, Nat.mod_lt _ (by decide)⟩) ++
         leBytes128 (vecs ⟨(2 * s + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
      vec16PairsFrom base dq vecs (s + 1) n := rfl

private theorem vec16PairsFrom_append1 (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (s n : Nat) :
    vec16PairsFrom base dq vecs s n ∗
      ptsTo (base + BitVec.ofNat 64 (32 * (s + n))) dq
        (leBytes128 (vecs ⟨(2 * (s + n)) % 32, Nat.mod_lt _ (by decide)⟩) ++
         leBytes128 (vecs ⟨(2 * (s + n) + 1) % 32, Nat.mod_lt _ (by decide)⟩)) =
    vec16PairsFrom base dq vecs s (n + 1) := by
  induction n generalizing s with
  | zero => simp [vec16PairsFrom_succ]
  | succ m ih =>
    rw [vec16PairsFrom_succ base dq vecs s m, vec16PairsFrom_succ base dq vecs s (m + 1)]
    have hadd : s + (m + 1) = (s + 1) + m := by omega
    rw [AtomSep.sepConj_assoc, hadd, ih (s + 1)]

private theorem bv64_32_mul_succ (c : Nat) :
    BitVec.ofNat 64 (32 * c) + 32#64 = BitVec.ofNat 64 (32 * (c + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]; omega

private theorem bne_0x200_true_of_lt {c : Nat} (hc : c + 1 < 16) :
    ((BitVec.ofNat 64 (32 * c) + 32#64) != 0x200#64) = true := by
  rw [bv64_32_mul_succ, bne_iff_ne]
  intro heq
  have h := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at h
  omega

private theorem bv64_sub8_248 {c : Nat} (hc : c < 16) :
    BitVec.ofNat 64 (248 - 8 * c + 18446744073709551608) =
      BitVec.ofNat 64 (248 - 8 * (c + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

private theorem bv64_sub4_124 {c : Nat} (hc : c < 16) :
    BitVec.ofNat 64 (124 - 4 * c + 18446744073709551612) =
      BitVec.ofNat 64 (124 - 4 * (c + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-! ## 3. Stage-1 (`len = 2`, `28` Instructions) Sub-Atom Loop (`0x1e84..0x1ef4` == `0xc1a8..0xc218`) -/

@[expose] def stage1Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1e84 0x70

@[expose] def stage2Bytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x1f28 0x58

private theorem invntt_loops_all_slices : SlicesMatchLoops decapsulateNeonAtom.bytes
    [(0x1e84, stage1Bytes), (0x1f28, stage2Bytes), (0xc1a8, stage1Bytes), (0xc240, stage2Bytes)] :=
  checkSlicesLoops_sound decapsulateNeonAtom.bytes 0 _ (by decide) rfl

@[expose] def stage1SubAtom : CodeAtom := subAtom 301 stage1Bytes

@[expose] def stage1Mask16 : BitVec 128 :=
  word128OfBytesLE libcrux_ml_kem_cst16_off3f0Atom.bytes 0

@[expose] def stage1Regs (rb0 rbS : MachineRegs) (sp x8Val x9Val : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp
    x8 := x8Val
    x9 := x9Val
    x10 := sp + 0x5160#64
    x11 := 20159#64
    x12 := 62209#64
    x13 := 3329#64
    x14 := rbS.x14
    pstate := rbS.pstate
    fpsr := rbS.fpsr
    simd := { rbS.simd with
      v0 := dup8x16 1024#16
      v1 := dup8x16 0xf2ff#16
      v16 := stage1Mask16 } }

private theorem step_stage1_iter {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} {c : Nat} (v0 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr stage1SubAtom.id + 0x6c#64)
        (CodeAtomLoaded stage1SubAtom plSub ∗
          RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn ({ stage1Regs rb0 rbS' sp
            (BitVec.ofNat 64 (32 * c) + 32#64)
            (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (248 - 8 * (c + 1))) with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 }) ∗
          vec16PairsFrom (sp + 0x5160#64) .full (hwStage1Vecs v0) 0 (c + 1) ∗
          vec16PairsFrom (sp + 0x5160#64) .full v0 (c + 1) (16 - (c + 1)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr stage1SubAtom.id)
      (CodeAtomLoaded stage1SubAtom plSub ∗
        RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS sp
          (BitVec.ofNat 64 (32 * c))
          (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (248 - 8 * c))) ∗
        vec16PairsFrom (sp + 0x5160#64) .full (hwStage1Vecs v0) 0 c ∗
        vec16PairsFrom (sp + 0x5160#64) .full v0 c (16 - c) ∗ R) post := by
  have hrem : 16 - c = (16 - (c + 1)) + 1 := by omega
  rw [hrem, vec16PairsFrom_succ (sp + 0x5160#64) .full v0 c (16 - (c + 1))]
  have hm0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hm1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have hsl : (RODataAtomLoaded zetasAtom pl0) ⊢
      RODataAtomLoaded zetasAtom pl0 ∗
        ptsTo (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (248 - 8 * c)) .discarded
          (AtomSep.Pure.readSlice zetasAtom.bytes (248 - 8 * c) 8) :=
    roData_zetas_slice pl0 (by omega)
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono hsl (Entails.refl _))) ?_
  have hlen8 : (AtomSep.Pure.readSlice zetasAtom.bytes (248 - 8 * c) 8).length = 8 :=
    AtomSep.Pure.readSlice_length (by rw [zetas_len]; omega)
  unfold stage1Regs
  ntt768_chunk_steps (chunk := 32, latch := false) to 0x6c
  apply bind_regs_after_code; intro rbS' hrb
  have hrg : rbS' = { stage1Regs rb0 rbS' sp
      (BitVec.ofNat 64 (32 * c) + 32#64)
      (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (248 - 8 * (c + 1))) with
      pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } := by
    subst hrb
    unfold stage1Regs
    rw [bv64_sub8_248 hc]
    rfl
  have hp := hwStage1Vecs_pair hc v0
  have hp1 : (hwInvNttLayer2Pair
      (v0 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
      (v0 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
      (hwZetaTblLayer2 c)).1 = hwStage1Vecs v0 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ := by
    simp only [hm0, hm1, ← hp]
  have hp2 : (hwInvNttLayer2Pair
      (v0 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
      (v0 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
      (hwZetaTblLayer2 c)).2 = hwStage1Vecs v0 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
    simp only [hm0, hm1, ← hp]
  have hnx := hNext rbS'
  rw [← hrg] at hnx
  refine Reaches.mono_pre ?_ hnx
  rw [← hrb]
  change (CodeAtomLoaded stage1SubAtom plSub ∗
    regsOwn rbS' ∗
    ptsTo ((sp + 0x5160#64) + BitVec.ofNat 64 (32 * c)) .full
      (leBytes128 (hwInvNttLayer2Pair
        (v0 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
        (v0 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩) (hwZetaTblLayer2 c)).1 ++
       leBytes128 (hwInvNttLayer2Pair
        (v0 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
        (v0 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩) (hwZetaTblLayer2 c)).2) ∗ _) ⊢ _
  rw [hp1, hp2, ← vec16PairsFrom_append1 (sp + 0x5160#64) .full (hwStage1Vecs v0) 0 c]
  simp only [Nat.zero_add]
  sep_perm

private theorem step_stage1_from {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} (v0 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (k : Nat) (hk_pos : 0 < k) (hk : k ≤ 16) (rbS : MachineRegs)
    (hDone : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr stage1SubAtom.id + 0x70#64)
        (CodeAtomLoaded stage1SubAtom plSub ∗
          RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn (stage1Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
          vec16PairsFrom (sp + 0x5160#64) .full (hwStage1Vecs v0) 0 16 ∗ R) post) :
    Reaches onExit (plSub.atomAddr stage1SubAtom.id)
      (CodeAtomLoaded stage1SubAtom plSub ∗
        RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS sp
          (BitVec.ofNat 64 (32 * (16 - k)))
          (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (248 - 8 * (16 - k)))) ∗
        vec16PairsFrom (sp + 0x5160#64) .full (hwStage1Vecs v0) 0 (16 - k) ∗
        vec16PairsFrom (sp + 0x5160#64) .full v0 (16 - k) k ∗ R) post := by
  induction k generalizing rbS with
  | zero => omega
  | succ k' ih =>
    by_cases hk0 : k' = 0
    · subst hk0
      have hc15 : 16 - 1 = 15 := rfl
      have hr15 : 1 = 16 - 15 := rfl
      rw [hc15]
      conv => arg 3; rw [hr15]
      refine step_stage1_iter (pl0 := pl0) (sp := sp) rb0 rbS v0 (by decide) fun rbS' => ?_
      unfold stage1Regs
      sym_branch hbr
      have hx8 : BitVec.ofNat 64 (32 * 15) + 32#64 = 0x200#64 := by decide
      have hx9 : 248 - 8 * (15 + 1) = 120 := rfl
      have h16 : 16 - (15 + 1) = 0 := rfl
      rw [h16, vec16PairsFrom_zero]
      refine Reaches.mono_pre ?_
        (hDone { rbS' with pstate := subPState (BitVec.ofNat 64 (32 * 15) + 32#64) 0x200#64 })
      dsimp only [stage1Regs]
      rw [hx8, hx9]
      sep_perm
    · have hc_lt : 16 - (k' + 1) < 16 := by omega
      have hrem_eq : vec16PairsFrom (sp + 0x5160#64) .full v0 (16 - (k' + 1)) (k' + 1) =
          vec16PairsFrom (sp + 0x5160#64) .full v0 (16 - (k' + 1)) (16 - (16 - (k' + 1))) := by
        congr 1; omega
      have hrem_next : 16 - (16 - (k' + 1) + 1) = k' := by omega
      have hstep_c : 16 - (k' + 1) + 1 = 16 - k' := by omega
      rw [hrem_eq]
      refine step_stage1_iter (pl0 := pl0) (sp := sp) rb0 rbS v0 hc_lt fun rbS' => ?_
      unfold stage1Regs
      sym_branch hbr
      · have hpc : plSub.atomAddr stage1SubAtom.id + 0#64 = plSub.atomAddr stage1SubAtom.id :=
          BitVec.add_zero _
        rw [hpc, hrem_next, hstep_c]
        refine Reaches.mono_pre ?_
          (ih (by omega) (by omega)
            { rbS' with pstate := subPState (BitVec.ofNat 64 (32 * (16 - (k' + 1))) + 32#64) 0x200#64 })
        have hx8 : BitVec.ofNat 64 (32 * (16 - (k' + 1))) + 32#64 =
            BitVec.ofNat 64 (32 * (16 - k')) := by
          rw [bv64_32_mul_succ, hstep_c]
        dsimp only [stage1Regs]
        rw [hx8]
        sep_perm
      · rw [bne_0x200_true_of_lt (by omega)] at hbr; cases hbr

private theorem step_stage1_sub {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (v0 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hDone : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr stage1SubAtom.id + 0x70#64)
        (CodeAtomLoaded stage1SubAtom plSub ∗
          (RODataAtomLoaded zetasAtom pl0 ∗
            regsOwn (stage1Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
            ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwStage1Vecs v0))) ∗ R) post) :
    Reaches onExit (plSub.atomAddr stage1SubAtom.id)
      (CodeAtomLoaded stage1SubAtom plSub ∗
        (RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn (stage1Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes v0)) ∗ R) post := by
  rw [ptsTo_vec32ToBytes_eq_pairs32 (sp + 0x5160#64) .full v0]
  have hpre :
      (CodeAtomLoaded stage1SubAtom plSub ∗
        (RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn (stage1Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗
          vec16PairsFrom (sp + 0x5160#64) .full v0 0 16) ∗ R) ⊢
      (CodeAtomLoaded stage1SubAtom plSub ∗
        RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS sp
          (BitVec.ofNat 64 (32 * (16 - 16)))
          (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (248 - 8 * (16 - 16)))) ∗
        vec16PairsFrom (sp + 0x5160#64) .full (hwStage1Vecs v0) 0 (16 - 16) ∗
        vec16PairsFrom (sp + 0x5160#64) .full v0 (16 - 16) 16 ∗ R) := by
    rw [show 16 - 16 = 0 from rfl, vec16PairsFrom_zero]
    sep_perm
  refine Reaches.mono_pre hpre
    (step_stage1_from (pl0 := pl0) (sp := sp) rb0 v0 16 (by decide) (by decide) rbS fun rbS' => ?_)
  rw [← ptsTo_vec32ToBytes_eq_pairs32 (sp + 0x5160#64) .full (hwStage1Vecs v0)]
  exact Reaches.mono_pre (by sep_perm) (hDone rbS')

/-- Stage-1 loop instantiated at `InvNTT(w)` (`+0x1e84` -> `+0x1ef4`). -/
theorem step_stage1_w {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (v0 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1ef4#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn (stage1Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwStage1Vecs v0)) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1e84#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes v0) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_subAtom_lift_regs (R := R)
      (Pre := RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes v0))
      (ExitPre := fun rbS' => RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwStage1Vecs v0)))
      (codeAtomLoaded_subslice_noRelocs (len := 0x70) (slice_eq_of_len_loops invntt_loops_all_slices.1) (by decide) (by decide) (by decide)
        (by rw [parent_len]; omega) (by decide))
      (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => step_stage1_sub (pl0 := pl0) (sp := sp) rb0 rbS v0 hDone)
      fun rbS' => Reaches.mono_pre (by sep_perm) (hNext rbS'))

/-- Stage-1 loop instantiated at `InvNTT(v')` (`+0xc1a8` -> `+0xc218`). -/
theorem step_stage1_v {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (v0 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc218#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn (stage1Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwStage1Vecs v0)) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc1a8#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes v0) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_subAtom_lift_regs (R := R)
      (Pre := RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 248#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes v0))
      (ExitPre := fun rbS' => RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage1Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 120#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwStage1Vecs v0)))
      (codeAtomLoaded_subslice_noRelocs (len := 0x70) (slice_eq_of_len_loops invntt_loops_all_slices.2.2.1) (by decide) (by decide) (by decide)
        (by rw [parent_len]; omega) (by decide))
      (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => step_stage1_sub (pl0 := pl0) (sp := sp) rb0 rbS v0 hDone)
      fun rbS' => Reaches.mono_pre (by sep_perm) (hNext rbS'))

/-! ## 4. Stage-2 (`len = 4`, `22` Instructions) Sub-Atom Loop (`0x1f28..0x1f80` == `0xc240..0xc298`) -/

@[expose] def stage2SubAtom : CodeAtom := subAtom 302 stage2Bytes

@[expose] def stage2Mask7 : BitVec 128 :=
  word128OfBytesLE libcrux_ml_kem_cst16_off400Atom.bytes 0

@[expose] def stage2Regs (rb0 rbS : MachineRegs) (sp x8Val x9Val : BitVec 64) : MachineRegs :=
  { rb0 with
    sp := sp
    x8 := x8Val
    x9 := x9Val
    x10 := sp + 0x5160#64
    x11 := rbS.x11
    pstate := rbS.pstate
    fpsr := rbS.fpsr
    simd := { rbS.simd with
      v0 := dup8x16 62209#16
      v1 := dup8x16 3329#16
      v7 := stage2Mask7 } }

private theorem step_stage2_iter {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} {c : Nat} (v1 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16)
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr stage2SubAtom.id + 0x54#64)
        (CodeAtomLoaded stage2SubAtom plSub ∗
          RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn ({ stage2Regs rb0 rbS' sp
            (BitVec.ofNat 64 (32 * c) + 32#64)
            (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (124 - 4 * (c + 1))) with
            pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 }) ∗
          vec16PairsFrom (sp + 0x5160#64) .full (hwStage2Vecs v1) 0 (c + 1) ∗
          vec16PairsFrom (sp + 0x5160#64) .full v1 (c + 1) (16 - (c + 1)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr stage2SubAtom.id)
      (CodeAtomLoaded stage2SubAtom plSub ∗
        RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage2Regs rb0 rbS sp
          (BitVec.ofNat 64 (32 * c))
          (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (124 - 4 * c))) ∗
        vec16PairsFrom (sp + 0x5160#64) .full (hwStage2Vecs v1) 0 c ∗
        vec16PairsFrom (sp + 0x5160#64) .full v1 c (16 - c) ∗ R) post := by
  have hrem : 16 - c = (16 - (c + 1)) + 1 := by omega
  rw [hrem, vec16PairsFrom_succ (sp + 0x5160#64) .full v1 c (16 - (c + 1))]
  have hm0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hm1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have hsl : (RODataAtomLoaded zetasAtom pl0) ⊢
      RODataAtomLoaded zetasAtom pl0 ∗
        ptsTo (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (124 - 4 * c)) .discarded
          (AtomSep.Pure.readSlice zetasAtom.bytes (124 - 4 * c) 4) :=
    roData_zetas_slice pl0 (by omega)
  refine Reaches.mono_pre
    (AtomSep.sepConj_mono (Entails.refl _) (AtomSep.sepConj_mono hsl (Entails.refl _))) ?_
  have hlen4 : (AtomSep.Pure.readSlice zetasAtom.bytes (124 - 4 * c) 4).length = 4 :=
    AtomSep.Pure.readSlice_length (by rw [zetas_len]; omega)
  unfold stage2Regs
  ntt768_chunk_steps (chunk := 32, latch := false) to 0x54
  apply bind_regs_after_code; intro rbS' hrb
  have hrg : rbS' = { stage2Regs rb0 rbS' sp
      (BitVec.ofNat 64 (32 * c) + 32#64)
      (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (124 - 4 * (c + 1))) with
      pstate := subPState (BitVec.ofNat 64 (32 * c) + 32#64) 0x200#64 } := by
    subst hrb
    unfold stage2Regs
    rw [bv64_sub4_124 hc]
    rfl
  have hp := hwStage2Vecs_pair hc v1
  have hp1 : (hwInvNttLayer4Pair
      (v1 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
      (v1 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
      (hwZetaTblLayer4 c)).1 = hwStage2Vecs v1 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ := by
    simp only [hm0, hm1, ← hp]
  have hp2 : (hwInvNttLayer4Pair
      (v1 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
      (v1 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)
      (hwZetaTblLayer4 c)).2 = hwStage2Vecs v1 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ := by
    simp only [hm0, hm1, ← hp]
  have hnx := hNext rbS'
  rw [← hrg] at hnx
  refine Reaches.mono_pre ?_ hnx
  rw [← hrb]
  change (CodeAtomLoaded stage2SubAtom plSub ∗
    regsOwn rbS' ∗
    ptsTo ((sp + 0x5160#64) + BitVec.ofNat 64 (32 * c)) .full
      (leBytes128 (hwInvNttLayer4Pair
        (v1 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
        (v1 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩) (hwZetaTblLayer4 c)).1 ++
       leBytes128 (hwInvNttLayer4Pair
        (v1 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩)
        (v1 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩) (hwZetaTblLayer4 c)).2) ∗ _) ⊢ _
  rw [hp1, hp2, ← vec16PairsFrom_append1 (sp + 0x5160#64) .full (hwStage2Vecs v1) 0 c]
  simp only [Nat.zero_add]
  sep_perm

private theorem step_stage2_from {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 : MachineRegs) {sp : BitVec 64} (v1 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (k : Nat) (hk_pos : 0 < k) (hk : k ≤ 16) (rbS : MachineRegs)
    (hDone : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr stage2SubAtom.id + 0x58#64)
        (CodeAtomLoaded stage2SubAtom plSub ∗
          RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn (stage2Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 60#64)) ∗
          vec16PairsFrom (sp + 0x5160#64) .full (hwStage2Vecs v1) 0 16 ∗ R) post) :
    Reaches onExit (plSub.atomAddr stage2SubAtom.id)
      (CodeAtomLoaded stage2SubAtom plSub ∗
        RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage2Regs rb0 rbS sp
          (BitVec.ofNat 64 (32 * (16 - k)))
          (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (124 - 4 * (16 - k)))) ∗
        vec16PairsFrom (sp + 0x5160#64) .full (hwStage2Vecs v1) 0 (16 - k) ∗
        vec16PairsFrom (sp + 0x5160#64) .full v1 (16 - k) k ∗ R) post := by
  induction k generalizing rbS with
  | zero => omega
  | succ k' ih =>
    by_cases hk0 : k' = 0
    · subst hk0
      have hc15 : 16 - 1 = 15 := rfl
      have hr15 : 1 = 16 - 15 := rfl
      rw [hc15]
      conv => arg 3; rw [hr15]
      refine step_stage2_iter (pl0 := pl0) (sp := sp) rb0 rbS v1 (by decide) fun rbS' => ?_
      unfold stage2Regs
      sym_branch hbr
      have hx8 : BitVec.ofNat 64 (32 * 15) + 32#64 = 0x200#64 := by decide
      have hx9 : 124 - 4 * (15 + 1) = 60 := rfl
      have h16 : 16 - (15 + 1) = 0 := rfl
      rw [h16, vec16PairsFrom_zero]
      refine Reaches.mono_pre ?_
        (hDone { rbS' with pstate := subPState (BitVec.ofNat 64 (32 * 15) + 32#64) 0x200#64 })
      dsimp only [stage2Regs]
      rw [hx8, hx9]
      sep_perm
    · have hc_lt : 16 - (k' + 1) < 16 := by omega
      have hrem_eq : vec16PairsFrom (sp + 0x5160#64) .full v1 (16 - (k' + 1)) (k' + 1) =
          vec16PairsFrom (sp + 0x5160#64) .full v1 (16 - (k' + 1)) (16 - (16 - (k' + 1))) := by
        congr 1; omega
      have hrem_next : 16 - (16 - (k' + 1) + 1) = k' := by omega
      have hstep_c : 16 - (k' + 1) + 1 = 16 - k' := by omega
      rw [hrem_eq]
      refine step_stage2_iter (pl0 := pl0) (sp := sp) rb0 rbS v1 hc_lt fun rbS' => ?_
      unfold stage2Regs
      sym_branch hbr
      · have hpc : plSub.atomAddr stage2SubAtom.id + 0#64 = plSub.atomAddr stage2SubAtom.id :=
          BitVec.add_zero _
        rw [hpc, hrem_next, hstep_c]
        refine Reaches.mono_pre ?_
          (ih (by omega) (by omega)
            { rbS' with pstate := subPState (BitVec.ofNat 64 (32 * (16 - (k' + 1))) + 32#64) 0x200#64 })
        have hx8 : BitVec.ofNat 64 (32 * (16 - (k' + 1))) + 32#64 =
            BitVec.ofNat 64 (32 * (16 - k')) := by
          rw [bv64_32_mul_succ, hstep_c]
        dsimp only [stage2Regs]
        rw [hx8]
        sep_perm
      · rw [bne_0x200_true_of_lt (by omega)] at hbr; cases hbr

private theorem step_stage2_sub {onExit : ProcessOutcome → Prop} {plSub pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (v1 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hDone : ∀ rbS' : MachineRegs,
      Reaches onExit (plSub.atomAddr stage2SubAtom.id + 0x58#64)
        (CodeAtomLoaded stage2SubAtom plSub ∗
          (RODataAtomLoaded zetasAtom pl0 ∗
            regsOwn (stage2Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 60#64)) ∗
            ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwStage2Vecs v1))) ∗ R) post) :
    Reaches onExit (plSub.atomAddr stage2SubAtom.id)
      (CodeAtomLoaded stage2SubAtom plSub ∗
        (RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn (stage2Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes v1)) ∗ R) post := by
  rw [ptsTo_vec32ToBytes_eq_pairs32 (sp + 0x5160#64) .full v1]
  have hpre :
      (CodeAtomLoaded stage2SubAtom plSub ∗
        (RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn (stage2Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
          vec16PairsFrom (sp + 0x5160#64) .full v1 0 16) ∗ R) ⊢
      (CodeAtomLoaded stage2SubAtom plSub ∗
        RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage2Regs rb0 rbS sp
          (BitVec.ofNat 64 (32 * (16 - 16)))
          (pl0.atomAddr zetasAtom.id + BitVec.ofNat 64 (124 - 4 * (16 - 16)))) ∗
        vec16PairsFrom (sp + 0x5160#64) .full (hwStage2Vecs v1) 0 (16 - 16) ∗
        vec16PairsFrom (sp + 0x5160#64) .full v1 (16 - 16) 16 ∗ R) := by
    rw [show 16 - 16 = 0 from rfl, vec16PairsFrom_zero]
    sep_perm
  refine Reaches.mono_pre hpre
    (step_stage2_from (pl0 := pl0) (sp := sp) rb0 v1 16 (by decide) (by decide) rbS fun rbS' => ?_)
  rw [← ptsTo_vec32ToBytes_eq_pairs32 (sp + 0x5160#64) .full (hwStage2Vecs v1)]
  exact Reaches.mono_pre (by sep_perm) (hDone rbS')

/-- Stage-2 loop instantiated at `InvNTT(w)` (`+0x1f28` -> `+0x1f80`). -/
theorem step_stage2_w {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (v1 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f80#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn (stage2Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 60#64)) ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwStage2Vecs v1)) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0x1f28#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage2Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes v1) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_subAtom_lift_regs (R := R)
      (Pre := RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage2Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes v1))
      (ExitPre := fun rbS' => RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage2Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 60#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwStage2Vecs v1)))
      (codeAtomLoaded_subslice_noRelocs (len := 0x58) (slice_eq_of_len_loops invntt_loops_all_slices.2.1) (by decide) (by decide) (by decide)
        (by rw [parent_len]; omega) (by decide))
      (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => step_stage2_sub (pl0 := pl0) (sp := sp) rb0 rbS v1 hDone)
      fun rbS' => Reaches.mono_pre (by sep_perm) (hNext rbS'))

/-- Stage-2 loop instantiated at `InvNTT(v')` (`+0xc240` -> `+0xc298`). -/
theorem step_stage2_v {onExit : ProcessOutcome → Prop} {pl0 : LinkPlacement}
    (rb0 rbS : MachineRegs) {sp : BitVec 64} (v1 : Fin 32 → BitVec 128)
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hNext : ∀ rbS' : MachineRegs,
      Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc298#64)
        (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
          RODataAtomLoaded zetasAtom pl0 ∗
          regsOwn (stage2Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 60#64)) ∗
          ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwStage2Vecs v1)) ∗ R) post) :
    Reaches onExit (pl0.atomAddr decapsulateNeonAtom.id + 0xc240#64)
      (CodeAtomLoaded decapsulateNeonAtom pl0 ∗
        RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage2Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes v1) ∗ R) post := by
  refine Reaches.mono_pre (by sep_perm)
    (step_subAtom_lift_regs (R := R)
      (Pre := RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage2Regs rb0 rbS sp 0#64 (pl0.atomAddr zetasAtom.id + 124#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes v1))
      (ExitPre := fun rbS' => RODataAtomLoaded zetasAtom pl0 ∗
        regsOwn (stage2Regs rb0 rbS' sp 0x200#64 (pl0.atomAddr zetasAtom.id + 60#64)) ∗
        ptsTo (sp + 0x5160#64) .full (vec32ToBytes (hwStage2Vecs v1)))
      (codeAtomLoaded_subslice_noRelocs (len := 0x58) (slice_eq_of_len_loops invntt_loops_all_slices.2.2.2.1) (by decide) (by decide) (by decide)
        (by rw [parent_len]; omega) (by decide))
      (by rw [BitVec.add_assoc]; rfl)
      (fun R' hDone => step_stage2_sub (pl0 := pl0) (sp := sp) rb0 rbS v1 hDone)
      fun rbS' => Reaches.mono_pre (by sep_perm) (hNext rbS'))

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttLoops
