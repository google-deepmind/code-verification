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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768FastStep
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768CpaDecPure

/-!
# Inner `16`-Iteration `reencVPoly16` & `compress_4 + serialize_4` Loops (`Decaps768ReencVA`)

Proves the `16`-iteration `reencVPoly16` loop (`[0xdb30 .. 0xdbbc]`) and the `16`-iteration
`compress_4 + serialize_4` loop (`[0xdc04 .. 0xdcd4]`) used by `Decaps768ReencV`
(`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 200000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVA

open Arm64 (ConditionHolds leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp Dfrac Entails MachineRegs Reaches
  emp regsOwn ptsTo ptsToUninit subPState
)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (Poly16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16 PolyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeLow (neonSerialize4Bytes)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (
  subAtom dup4x32 codeAtomLoaded_subslice_noRelocs
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len vec16PairsFrom uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVPure (
  reencVPoly16 hwReencVAddVecL_eq hwReencVAddVecR_eq
  hwCompress4Vec serialize4_gpr_pack_eq
)

/-! ## 1. `8`-Byte Output Slot Combinators & Branch Helpers -/

@[expose] def outSlots8 (base : BitVec 64) (f : Nat → List (BitVec 8)) : Nat → Nat → SepProp
  | _, 0 => emp
  | startIdx, n + 1 =>
    ptsTo (base + BitVec.ofNat 64 (8 * startIdx)) .full (f startIdx) ∗
      outSlots8 base f (startIdx + 1) n

theorem list_flatten_length_8 (f : Nat → List (BitVec 8))
    (hf : ∀ c < 16, (f c).length = 8) (s n : Nat) (hn : s + n ≤ 16) :
    (((List.range n).map fun i => f (s + i)).flatten).length = 8 * n := by
  induction n generalizing s with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.length_append,
        hf (s + 0) (by omega)]
    have hmap : ((List.range m).map (· + 1)).map (fun i => f (s + i)) =
        (List.range m).map (fun i => f ((s + 1) + i)) := by
      rw [List.map_map]; apply List.map_congr_left; intro i _; dsimp; congr 1; omega
    rw [hmap, ih (s + 1) (by omega)]
    omega

theorem outSlots8_eq_ptsTo (base : BitVec 64) (f : Nat → List (BitVec 8))
    (hf : ∀ c < 16, (f c).length = 8) (s n : Nat) (hn : s + n ≤ 16) :
    outSlots8 base f s n =
      ptsTo (base + BitVec.ofNat 64 (8 * s)) .full
        (((List.range n).map fun i => f (s + i)).flatten) := by
  induction n generalizing s with
  | zero => simp [outSlots8]
  | succ m ih =>
    dsimp only [outSlots8]
    rw [ih (s + 1) (by omega), List.range_succ_eq_map, List.map_cons, List.flatten_cons]
    have hmap : ((List.range m).map (· + 1)).map (fun i => f (s + i)) =
        (List.range m).map (fun i => f ((s + 1) + i)) := by
      rw [List.map_map]; apply List.map_congr_left; intro i _; dsimp; congr 1; omega
    rw [hmap]
    have hlen0 : (f (s + 0)).length = 8 := hf (s + 0) (by omega)
    have hlenM : (((List.range m).map fun i => f ((s + 1) + i)).flatten).length = 8 * m :=
      list_flatten_length_8 f hf (s + 1) m (by omega)
    have hadd : base + BitVec.ofNat 64 (8 * (s + 1)) =
        (base + BitVec.ofNat 64 (8 * s)) + BitVec.ofNat 64 (f s).length := by
      have hs0 : f (s + 0) = f s := rfl
      rw [← hs0, hlen0, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
    have hs0 : f (s + 0) = f s := rfl
    rw [hs0, AtomSep.ptsTo_append (by rw [← hs0, hlen0, hlenM]; omega), ← hadd]

private theorem bne_countdown_true {c : Nat} (hc : c < 15) :
    ConditionHolds .NE (subPState (BitVec.ofNat 64 (16 - c)) 1#64) = true := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> try omega
  all_goals decide

private theorem bne_0x440_true {c : Nat} (hc : c < 15) :
    ConditionHolds .NE (subPState (BitVec.ofNat 64 (0x3c0 + 8 * (c + 1))) 0x440#64) = true := by
  rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;> try omega
  all_goals decide

private theorem reaches_of_cur_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {Ctx R : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ rb' : MachineRegs, rb' = rb → Reaches onExit pc (Ctx ∗ regsOwn rb' ∗ R) post) :
    Reaches onExit pc (Ctx ∗ regsOwn rb ∗ R) post :=
  h rb rfl

private theorem affine_emp (P : SepProp) : P ⊢ emp := by
  simpa [AtomSep.sepConj_emp] using AtomSep.sepConj_elim_right P emp

private theorem reaches_frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit pc P' post) (hframe : P ⊢ P') :
    Reaches onExit pc P post :=
  Reaches.mono_pre hframe hstep

private theorem vec16PairsFrom_cons (base : BitVec 64) (dq : Dfrac)
    (vecs : Fin 32 → BitVec 128) (c n : Nat) :
    vec16PairsFrom base dq vecs c (n + 1) =
      (ptsTo (base + BitVec.ofNat 64 (32 * c)) dq
        (leBytes128 (vecs ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
         leBytes128 (vecs ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        vec16PairsFrom base dq vecs (c + 1) n) := rfl

private theorem uninitSlots_cons (base : BitVec 64) (off sz n : Nat) :
    uninitSlots base off sz (n + 1) =
      (ptsToUninit (base + BitVec.ofNat 64 off) sz ∗ uninitSlots base (off + sz) sz n) := rfl

private theorem outSlots8_cons (base : BitVec 64) (f : Nat → List (BitVec 8)) (c n : Nat) :
    outSlots8 base f c (n + 1) =
      (ptsTo (base + BitVec.ofNat 64 (8 * c)) .full (f c) ∗ outSlots8 base f (c + 1) n) := rfl

/-! ## 2. `16`-Iteration `reencVPoly16` Loop (`[0xdb30 .. 0xdbbc]`, `subAtom 606`) -/

def addLoopBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xdb30 0x008c

@[expose] def addLoopAtom : CodeAtom := subAtom 606 addLoopBytes

def ser4LoopBytes : List (BitVec 8) :=
  slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xdc04 0x00d0

@[expose] def ser4LoopAtom : CodeAtom := subAtom 608 ser4LoopBytes

private noncomputable def checkSlicesReencVA (xs : List (BitVec 8)) (pos : Nat) :
    List (Nat × List (BitVec 8)) → Bool
  | [] => true
  | (start, target) :: rest =>
    let xs' := AtomSep.Process.fastDropBytes (start - pos) xs
    (AtomSep.Process.fastMatchBytes target xs').isSome && checkSlicesReencVA xs' start rest

private theorem reencVA_both_slices :
    addLoopBytes = (decapsulateNeonAtom.bytes.drop 0xdb30).take addLoopBytes.length ∧
    ser4LoopBytes = (decapsulateNeonAtom.bytes.drop 0xdc04).take ser4LoopBytes.length := by
  have hall : checkSlicesReencVA (decapsulateNeonAtom.bytes.drop 0) 0
      [(0xdb30, addLoopBytes), (0xdc04, ser4LoopBytes)] = true := rfl
  have h1 : addLoopBytes = (decapsulateNeonAtom.bytes.drop 0xdb30).take addLoopBytes.length := by
    simp only [checkSlicesReencVA, Bool.and_eq_true] at hall
    rw [List.drop_zero, AtomSep.Process.fastDropBytes_eq_drop] at hall
    cases hm : AtomSep.Process.fastMatchBytes addLoopBytes (decapsulateNeonAtom.bytes.drop 0xdb30) with
    | none => simp [hm] at hall
    | some rem =>
      have hs := AtomSep.Process.fastMatchBytes_sound addLoopBytes hm
      rw [hs, List.take_left]
  have h2 : ser4LoopBytes = (decapsulateNeonAtom.bytes.drop 0xdc04).take ser4LoopBytes.length := by
    simp only [checkSlicesReencVA, Bool.and_eq_true] at hall
    rw [List.drop_zero, AtomSep.Process.fastDropBytes_eq_drop,
        AtomSep.Process.fastDropBytes_eq_drop, List.drop_drop] at hall
    cases hm : AtomSep.Process.fastMatchBytes ser4LoopBytes (decapsulateNeonAtom.bytes.drop 0xdc04) with
    | none => simp [hm] at hall
    | some rem =>
      have hs := AtomSep.Process.fastMatchBytes_sound ser4LoopBytes hm
      rw [hs, List.take_left]
  exact ⟨h1, h2⟩

private theorem addLoopBytes_len : addLoopBytes.length = 0x008c := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

private theorem ser4LoopBytes_len : ser4LoopBytes.length = 0x00d0 := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; rfl

theorem addLoop_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded addLoopAtom
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xdb30)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x008c)
    (addLoopBytes_len ▸ reencVA_both_slices.1) (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide)

section AddLoopIrred
attribute [local irreducible] PolyVec128 reencVPoly16

private theorem step_add_body {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {dqE2 dqM : Dfrac}
    (inv16 e2 mPoly : Poly16) {c : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hrsp : rb.sp = sp)
    (hx8 : rb.x8 = ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx9 : rb.x9 = ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx10 : rb.x10 = ((sp + 0x6000#64) + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx11 : rb.x11 = BitVec.ofNat 64 (16 - c))
    (hx12 : rb.x12 = 1441#64) (hx13 : rb.x13 = 55457#64)
    (hv16 : rb.simd.v16 = dup8x16 3329#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hv18 : rb.simd.v18 = dup8x16 0x0400#16)
    (hv19 : rb.simd.v19 = dup8x16 0xf2ff#16)
    (hNext : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x8 = ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x9 = ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x10 = ((sp + 0x6000#64) + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x11 = BitVec.ofNat 64 (16 - (c + 1)) →
      rb1.x12 = 1441#64 → rb1.x13 = 55457#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 → rb1.x26 = rb.x26 →
      rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 → rb1.x30 = rb.x30 →
      rb1.pstate = subPState (BitVec.ofNat 64 (16 - c)) 1#64 →
      rb1.simd.v16 = dup8x16 3329#16 →
      rb1.simd.v17 = dup8x16 20159#16 →
      rb1.simd.v18 = dup8x16 0x0400#16 →
      rb1.simd.v19 = dup8x16 0xf2ff#16 →
      Reaches onExit (plSub.atomAddr addLoopAtom.id + 0x0088#64)
        (CodeAtomLoaded addLoopAtom plSub ∗ regsOwn rb1 ∗
          ptsTo ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (PolyVec128 (reencVPoly16 inv16 e2 mPoly) ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
             leBytes128 (PolyVec128 (reencVPoly16 inv16 e2 mPoly) ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
          ptsTo ((sp + 0x6000#64) + BitVec.ofNat 64 (32 * c)) dqE2
            (leBytes128 (PolyVec128 e2 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
             leBytes128 (PolyVec128 e2 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
          ptsTo ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) dqM
            (leBytes128 (PolyVec128 mPoly ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
             leBytes128 (PolyVec128 mPoly ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post) :
    Reaches onExit (plSub.atomAddr addLoopAtom.id + 0#64)
      (CodeAtomLoaded addLoopAtom plSub ∗ regsOwn rb ∗
        ptsTo ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (PolyVec128 inv16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (PolyVec128 inv16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        ptsTo ((sp + 0x6000#64) + BitVec.ofNat 64 (32 * c)) dqE2
          (leBytes128 (PolyVec128 e2 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (PolyVec128 e2 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        ptsTo ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) dqM
          (leBytes128 (PolyVec128 mPoly ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (PolyVec128 mPoly ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗ R) post := by
  have hstepPtr : ∀ off : BitVec 64,
      (((sp + off) + BitVec.ofNat 64 (32 * c)) + 16#64) + 32#64 =
        ((sp + off) + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 := by
    intro off; simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx11_next : BitVec.ofNat 64 (16 - c) - 1#64 = BitVec.ofNat 64 (16 - (c + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hal1 : ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)).toNat % 16 = 0 ∧
      ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)).toNat + 32 ≤ 2 ^ 64 := by
    have h1 : (sp + 0x5e00#64).toNat = sp.toNat + 0x5e00 :=
      BitVec.toNat_add_of_lt (by simp; omega)
    rw [BitVec.toNat_add_of_lt (by rw [h1]; simp [BitVec.toNat_ofNat]; omega), h1]
    simp [BitVec.toNat_ofNat]; omega
  have hal2 : ((sp + 0x6000#64) + BitVec.ofNat 64 (32 * c)).toNat % 16 = 0 ∧
      ((sp + 0x6000#64) + BitVec.ofNat 64 (32 * c)).toNat + 32 ≤ 2 ^ 64 := by
    have h1 : (sp + 0x6000#64).toNat = sp.toNat + 0x6000 :=
      BitVec.toNat_add_of_lt (by simp; omega)
    rw [BitVec.toNat_add_of_lt (by rw [h1]; simp [BitVec.toNat_ofNat]; omega), h1]
    simp [BitVec.toNat_ofNat]; omega
  have hal3 : ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)).toNat % 16 = 0 ∧
      ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)).toNat + 32 ≤ 2 ^ 64 := by
    have h1 : (sp + 0x4b60#64).toNat = sp.toNat + 0x4b60 :=
      BitVec.toNat_add_of_lt (by simp; omega)
    rw [BitVec.toNat_add_of_lt (by rw [h1]; simp [BitVec.toNat_ofNat]; omega), h1]
    simp [BitVec.toNat_ofNat]; omega
  obtain ⟨p1_al, p1_bd⟩ := hal1
  obtain ⟨p2_al, p2_bd⟩ := hal2
  obtain ⟨p3_al, p3_bd⟩ := hal3
  generalize hp1 : (sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c) = pa1 at hx8 p1_al p1_bd ⊢
  generalize hp2 : (sp + 0x6000#64) + BitVec.ofNat 64 (32 * c) = pa2 at hx10 p2_al p2_bd ⊢
  generalize hp3 : (sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c) = pa3 at hx9 p3_al p3_bd ⊢
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, rx8, rx9, rx10, rx11, rx12, rx13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst0, fpsr0,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     rv16, rv17, rv18, rv19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hrsp hx8 hx9 hx10 hx11 hx12 hx13 hv16 hv17 hv18 hv19 hNext
  subst hrsp hx8 hx9 hx10 hx11 hx12 hx13 hv16 hv17 hv18 hv19
  decaps_fast_steps to 0x0088
  subst hp1 hp2 hp3
  have hm0 : (2 * c) % 32 = 2 * c := Nat.mod_eq_of_lt (by omega)
  have hm1 : (2 * c + 1) % 32 = 2 * c + 1 := Nat.mod_eq_of_lt (by omega)
  have hL : PolyVec128 (reencVPoly16 inv16 e2 mPoly) ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ =
      PolyVec128 (reencVPoly16 inv16 e2 mPoly) ⟨2 * c, by omega⟩ := by congr 1; ext; exact hm0
  have hR : PolyVec128 (reencVPoly16 inv16 e2 mPoly) ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ =
      PolyVec128 (reencVPoly16 inv16 e2 mPoly) ⟨2 * c + 1, by omega⟩ := by congr 1; ext; exact hm1
  have heqL := (hwReencVAddVecL_eq inv16 e2 mPoly hc).trans hL.symm
  have heqR := (hwReencVAddVecR_eq inv16 e2 mPoly hc).trans hR.symm
  have hiL : PolyVec128 inv16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ =
      PolyVec128 inv16 ⟨2 * c, by omega⟩ := by congr 1; ext; exact hm0
  have hiR : PolyVec128 inv16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ =
      PolyVec128 inv16 ⟨2 * c + 1, by omega⟩ := by congr 1; ext; exact hm1
  have heL : PolyVec128 e2 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ =
      PolyVec128 e2 ⟨2 * c, by omega⟩ := by congr 1; ext; exact hm0
  have heR : PolyVec128 e2 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ =
      PolyVec128 e2 ⟨2 * c + 1, by omega⟩ := by congr 1; ext; exact hm1
  have hmL : PolyVec128 mPoly ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ =
      PolyVec128 mPoly ⟨2 * c, by omega⟩ := by congr 1; ext; exact hm0
  have hmR : PolyVec128 mPoly ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ =
      PolyVec128 mPoly ⟨2 * c + 1, by omega⟩ := by congr 1; ext; exact hm1
  refine reaches_of_cur_regs ?_; intro rb1 hrb1
  refine Reaches.mono_pre ?_
    (hNext rb1
      (by subst hrb1; rfl)
      (by subst hrb1; exact hstepPtr 0x5e00#64)
      (by subst hrb1; exact hstepPtr 0x4b60#64)
      (by subst hrb1; exact hstepPtr 0x6000#64)
      (by subst hrb1; exact hx11_next)
      (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  rw [hiL, hiR, heL, heR, hmL, hmR]
  unfold Decaps768CpaDecPure.hwBarrettMla8h Decaps768ReencVPure.hwMont1441_8h at heqL heqR
  rw [heqL, heqR, ← heL, ← heR, ← hmL, ← hmR]
  sep_perm

end AddLoopIrred

section AddLoopIndIrred
attribute [local irreducible] leBytes128 CodeAtomLoaded PolyVec128 reencVPoly16

theorem step_add_loop_from {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {dqE2 dqM : Dfrac} (inv16 e2 mPoly : Poly16)
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64) :
    ∀ (rem c : Nat) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      c + rem = 16 → rem > 0 →
      rb.sp = sp →
      rb.x8 = ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)) + 16#64 →
      rb.x9 = ((sp + 0x4b60#64) + BitVec.ofNat 64 (32 * c)) + 16#64 →
      rb.x10 = ((sp + 0x6000#64) + BitVec.ofNat 64 (32 * c)) + 16#64 →
      rb.x11 = BitVec.ofNat 64 (16 - c) →
      rb.x12 = 1441#64 → rb.x13 = 55457#64 →
      rb.simd.v16 = dup8x16 3329#16 →
      rb.simd.v17 = dup8x16 20159#16 →
      rb.simd.v18 = dup8x16 0x0400#16 →
      rb.simd.v19 = dup8x16 0xf2ff#16 →
      (∀ rb1 : MachineRegs,
        rb1.sp = sp →
        rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
        rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 → rb1.x26 = rb.x26 →
        rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 → rb1.x30 = rb.x30 →
        Reaches onExit (plSub.atomAddr addLoopAtom.id + 0x008c#64)
          (CodeAtomLoaded addLoopAtom plSub ∗ regsOwn rb1 ∗
            vec16PairsFrom (sp + 0x5e00#64) .full (PolyVec128 (reencVPoly16 inv16 e2 mPoly)) c rem ∗
            vec16PairsFrom (sp + 0x6000#64) dqE2 (PolyVec128 e2) c rem ∗
            vec16PairsFrom (sp + 0x4b60#64) dqM (PolyVec128 mPoly) c rem ∗ R) post) →
      Reaches onExit (plSub.atomAddr addLoopAtom.id + 0#64)
        (CodeAtomLoaded addLoopAtom plSub ∗ regsOwn rb ∗
          vec16PairsFrom (sp + 0x5e00#64) .full (PolyVec128 inv16) c rem ∗
          vec16PairsFrom (sp + 0x6000#64) dqE2 (PolyVec128 e2) c rem ∗
          vec16PairsFrom (sp + 0x4b60#64) dqM (PolyVec128 mPoly) c rem ∗ R) post := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro c rb R post hsum _ hrsp hx8 hx9 hx10 hx11 hx12 hx13 hv16 hv17 hv18 hv19 hDone
    cases rem with
    | zero =>
      have hc15 : c = 15 := by omega
      subst hc15; dsimp only [vec16PairsFrom]
      refine reaches_frame
        (step_add_body (dqE2 := dqE2) (dqM := dqM) inv16 e2 mPoly (by decide) hsp hsp_hi hrsp hx8 hx9 hx10 hx11 hx12 hx13
          hv16 hv17 hv18 hv19 fun rb1 gsp _ _ _ _ _ _ g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 gpst _ _ _ _ => ?_)
        (by sep_cancel; exact Entails.refl _)
      have hpst_eq : rb1.pstate = subPState 1#64 1#64 := by simpa using gpst
      rcases rb1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
        x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst1, fpsr1, sr1⟩
      dsimp only at hpst_eq; subst hpst_eq
      sym_branch hbr
      refine Reaches.mono_pre ?_ (hDone _ gsp g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30)
      dsimp only [vec16PairsFrom]; sep_cancel
    | succ rem' =>
      have hc : c < 16 := by omega
      have hlt15 : c < 15 := by omega
      rw [vec16PairsFrom_cons (sp + 0x5e00#64) .full (PolyVec128 inv16) c (rem' + 1),
          vec16PairsFrom_cons (sp + 0x6000#64) dqE2 (PolyVec128 e2) c (rem' + 1),
          vec16PairsFrom_cons (sp + 0x4b60#64) dqM (PolyVec128 mPoly) c (rem' + 1)]
      refine reaches_frame
        (step_add_body (dqE2 := dqE2) (dqM := dqM) inv16 e2 mPoly hc hsp hsp_hi hrsp hx8 hx9 hx10 hx11 hx12 hx13
          hv16 hv17 hv18 hv19
          fun rb1 gsp gx8 gx9 gx10 gx11 gx12 gx13 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 gpst gv16 gv17 gv18 gv19 => ?_)
        (by sep_cancel; exact Entails.refl _)
      rcases rb1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
        x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst1, fpsr1, sr1⟩
      dsimp only at gpst; subst gpst
      sym_branch hbr
      · refine reaches_frame
          (ih (c + 1) (by omega) (by omega) gsp gx8 gx9 gx10 gx11 gx12 gx13 gv16 gv17 gv18 gv19
            fun rb2 ksp k19 k20 k21 k22 k23 k24 k25 k26 k27 k28 k29 k30 => ?_)
          (by sep_cancel; exact Entails.refl _)
        have hm1 : vec16PairsFrom (sp + 0x5e00#64) .full (PolyVec128 (reencVPoly16 inv16 e2 mPoly)) c (rem' + 1 + 1) =
            (ptsTo ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)) .full
              (leBytes128 (PolyVec128 (reencVPoly16 inv16 e2 mPoly) ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
               leBytes128 (PolyVec128 (reencVPoly16 inv16 e2 mPoly) ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
             vec16PairsFrom (sp + 0x5e00#64) .full (PolyVec128 (reencVPoly16 inv16 e2 mPoly)) (c + 1) (rem' + 1)) :=
          vec16PairsFrom_cons _ _ _ _ _
        have hm2 := vec16PairsFrom_cons (sp + 0x6000#64) dqE2 (PolyVec128 e2) c (rem' + 1)
        have hm3 := vec16PairsFrom_cons (sp + 0x4b60#64) dqM (PolyVec128 mPoly) c (rem' + 1)
        refine Reaches.mono_pre (by rw [hm1, hm2, hm3]; sep_cancel)
          (hDone rb2 ksp (k19.trans g19) (k20.trans g20) (k21.trans g21) (k22.trans g22)
            (k23.trans g23) (k24.trans g24) (k25.trans g25) (k26.trans g26)
            (k27.trans g27) (k28.trans g28) (k29.trans g29) (k30.trans g30))
      · rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;>
          first | omega | cases hbr

end AddLoopIndIrred

/-! ## 3. `16`-Iteration `compress_4 + serialize_4` Loop (`[0xdc04 .. 0xdcd4]`, `subAtom 608`) -/

theorem ser4Loop_sub {pl : LinkPlacement} :
    CodeAtomLoaded decapsulateNeonAtom pl ⊢
      CodeAtomLoaded ser4LoopAtom
        (Ntt768SimdBase.shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + BitVec.ofNat 64 0xdc04)) :=
  codeAtomLoaded_subslice_noRelocs (len := 0x00d0)
    (ser4LoopBytes_len ▸ reencVA_both_slices.2) (by decide) (by decide) (by decide)
    (by rw [decapsulateNeonAtom_len]; omega) (by decide)

@[expose] def ser4ChunkAt (v16 : Poly16) (c : Nat) : List (BitVec 8) :=
  neonSerialize4Bytes
    (hwCompress4Vec (PolyVec128 v16 ⟨2 * (c % 16), by omega⟩))
    (hwCompress4Vec (PolyVec128 v16 ⟨2 * (c % 16) + 1, by omega⟩))

theorem ser4ChunkAt_length (v16 : Poly16) (c : Nat) :
    (ser4ChunkAt v16 c).length = 8 := by
  unfold ser4ChunkAt
  rw [← serialize4_gpr_pack_eq]
  exact AtomSep.length_leBytes64 _

section Ser4LoopIrred
attribute [local irreducible] PolyVec128

private theorem step_ser4_body {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {rb : MachineRegs} {sp : BitVec 64} {dqV : Dfrac}
    (v16 : Poly16) {c : Nat} {R : SepProp} {post : BitVec 64 → SepProp}
    (hc : c < 16) (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64)
    (hrsp : rb.sp = sp)
    (hx8 : rb.x8 = ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)) + 16#64)
    (hx9 : rb.x9 = BitVec.ofNat 64 (0x3c0 + 8 * c))
    (hx10 : rb.x10 = sp + 0x46f0#64)
    (hv0 : rb.simd.v0 = dup8x16 0x000f#16)
    (hv1 : rb.simd.v1 = dup8x16 3329#16)
    (hv2 : rb.simd.v2 = dup4x32 0x000ffff0#32)
    (hv3 : rb.simd.v3 = dup4x32 1664#32)
    (hv4 : rb.simd.v4 = dup4x32 10321340#32)
    (hv5 : rb.simd.v5 = 0x000c000800040000000c000800040000#128)
    (hNext : ∀ rb1 : MachineRegs,
      rb1.sp = sp →
      rb1.x8 = ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x9 = BitVec.ofNat 64 (0x3c0 + 8 * (c + 1)) →
      rb1.x10 = sp + 0x46f0#64 →
      rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
      rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 → rb1.x26 = rb.x26 →
      rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 → rb1.x30 = rb.x30 →
      rb1.pstate = subPState (BitVec.ofNat 64 (0x3c0 + 8 * (c + 1))) 0x440#64 →
      rb1.simd.v0 = dup8x16 0x000f#16 →
      rb1.simd.v1 = dup8x16 3329#16 →
      rb1.simd.v2 = dup4x32 0x000ffff0#32 →
      rb1.simd.v3 = dup4x32 1664#32 →
      rb1.simd.v4 = dup4x32 10321340#32 →
      rb1.simd.v5 = 0x000c000800040000000c000800040000#128 →
      Reaches onExit (plSub.atomAddr ser4LoopAtom.id + 0x00cc#64)
        (CodeAtomLoaded ser4LoopAtom plSub ∗ regsOwn rb1 ∗
          ptsTo ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)) dqV
            (leBytes128 (PolyVec128 v16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
             leBytes128 (PolyVec128 v16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
          ptsTo ((sp + 0x4ab0#64) + BitVec.ofNat 64 (8 * c)) .full (ser4ChunkAt v16 c) ∗ R) post) :
    Reaches onExit (plSub.atomAddr ser4LoopAtom.id + 0#64)
      (CodeAtomLoaded ser4LoopAtom plSub ∗ regsOwn rb ∗
        ptsTo ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)) dqV
          (leBytes128 (PolyVec128 v16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
           leBytes128 (PolyVec128 v16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)) ∗
        ptsToUninit ((sp + 0x4ab0#64) + BitVec.ofNat 64 (8 * c)) 8 ∗ R) post := by
  have hx8_next : (((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)) + 16#64) + 32#64 =
      ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hx9_next : BitVec.ofNat 64 (0x3c0 + 8 * c) + 8#64 = BitVec.ofNat 64 (0x3c0 + 8 * (c + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have houtAddr : (sp + 0x46f0#64) + BitVec.ofNat 64 (0x3c0 + 8 * c) =
      (sp + 0x4ab0#64) + BitVec.ofNat 64 (8 * c) := by
    simp only [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have halIn : ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)).toNat % 16 = 0 ∧
      ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)).toNat + 32 ≤ 2 ^ 64 := by
    have h1 : (sp + 0x5e00#64).toNat = sp.toNat + 0x5e00 :=
      BitVec.toNat_add_of_lt (by simp; omega)
    rw [BitVec.toNat_add_of_lt (by rw [h1]; simp [BitVec.toNat_ofNat]; omega), h1]
    simp [BitVec.toNat_ofNat]; omega
  have halOut : ((sp + 0x4ab0#64) + BitVec.ofNat 64 (8 * c)).toNat % 8 = 0 ∧
      ((sp + 0x4ab0#64) + BitVec.ofNat 64 (8 * c)).toNat + 8 ≤ 2 ^ 64 := by
    have h1 : (sp + 0x4ab0#64).toNat = sp.toNat + 0x4ab0 :=
      BitVec.toNat_add_of_lt (by simp; omega)
    rw [BitVec.toNat_add_of_lt (by rw [h1]; simp [BitVec.toNat_ofNat]; omega), h1]
    simp [BitVec.toNat_ofNat]; omega
  obtain ⟨in_al, in_bd⟩ := halIn
  obtain ⟨out_al, out_bd⟩ := halOut
  rw [← houtAddr] at out_al out_bd ⊢
  generalize hpaIn : (sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c) = paIn at hx8 in_al in_bd ⊢
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, rx8, rx9, rx10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst0, fpsr0,
    ⟨rv0, rv1, rv2, rv3, rv4, rv5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16r, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hrsp hx8 hx9 hx10 hv0 hv1 hv2 hv3 hv4 hv5 hNext
  subst hrsp hx8 hx10 hv0 hv1 hv2 hv3 hv4 hv5
  rw [← hx9] at out_al out_bd ⊢
  rw [show ((rsp + 0x46f0#64) + rx9) = Add.add (rsp + 0x46f0#64) rx9 from rfl]
  decaps_fast_steps to 0x00cc
  rw [show Add.add (rsp + 0x46f0#64) rx9 = ((rsp + 0x46f0#64) + rx9) from rfl]
  subst hpaIn hx9
  rw [houtAddr]
  have hm0 : (2 * c) % 32 = 2 * (c % 16) := by rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
  have hm1 : (2 * c + 1) % 32 = 2 * (c % 16) + 1 := by rw [Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt (by omega)]
  have hL : PolyVec128 v16 ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ =
      PolyVec128 v16 ⟨2 * (c % 16), by omega⟩ := by congr 1; ext; exact hm0
  have hR : PolyVec128 v16 ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ =
      PolyVec128 v16 ⟨2 * (c % 16) + 1, by omega⟩ := by congr 1; ext; exact hm1
  have hpack := serialize4_gpr_pack_eq
    (hwCompress4Vec (PolyVec128 v16 ⟨2 * (c % 16), by omega⟩))
    (hwCompress4Vec (PolyVec128 v16 ⟨2 * (c % 16) + 1, by omega⟩))
  refine reaches_of_cur_regs ?_; intro rb1 hrb1
  have hpst1 : rb1.pstate = subPState (BitVec.ofNat 64 (0x3c0 + 8 * (c + 1))) 0x440#64 := by
    subst hrb1
    change subPState (BitVec.ofNat 64 (0x3c0 + 8 * c) + 8#64) 0x440#64 = _
    rw [hx9_next]
  refine Reaches.mono_pre ?_
    (hNext rb1
      (by subst hrb1; rfl)
      (by subst hrb1; exact hx8_next)
      (by subst hrb1; exact hx9_next)
      (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      hpst1
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl)
      (by subst hrb1; rfl) (by subst hrb1; rfl) (by subst hrb1; rfl))
  rw [hL, hR]
  have hmask_lo : BitVec.ofNat 64 (Nat.shiftLeft 1 16 - 1) = 0x000000000000ffff#64 := by decide
  have hmask_hi : ~~~(0x000000000000ffff#64 : BitVec 64) = 0xffffffffffff0000#64 := by decide
  have hshl_trunc (y : BitVec 64) : (y <<< 16).truncate 32 = y.truncate 32 <<< 16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate_eq_setWidth, hi]
  dsimp only [hwCompress4Vec] at hpack
  simp only [BitVec.and_assoc, BitVec.and_self] at hpack
  dsimp only [ser4ChunkAt]
  simp +zetaDelta only [hmask_lo, hmask_hi, hshl_trunc, hpack]
  sep_perm

end Ser4LoopIrred

section Ser4LoopIndIrred
attribute [local irreducible] leBytes128 CodeAtomLoaded PolyVec128 ser4ChunkAt

theorem step_ser4_loop_from {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {sp : BitVec 64} {dqV : Dfrac} (v16 : Poly16)
    (hsp : sp.toNat % 16 = 0) (hsp_hi : sp.toNat + 0x6560 ≤ 2 ^ 64) :
    ∀ (rem c : Nat) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
      c + rem = 16 → rem > 0 →
      rb.sp = sp →
      rb.x8 = ((sp + 0x5e00#64) + BitVec.ofNat 64 (32 * c)) + 16#64 →
      rb.x9 = BitVec.ofNat 64 (0x3c0 + 8 * c) →
      rb.x10 = sp + 0x46f0#64 →
      rb.simd.v0 = dup8x16 0x000f#16 →
      rb.simd.v1 = dup8x16 3329#16 →
      rb.simd.v2 = dup4x32 0x000ffff0#32 →
      rb.simd.v3 = dup4x32 1664#32 →
      rb.simd.v4 = dup4x32 10321340#32 →
      rb.simd.v5 = 0x000c000800040000000c000800040000#128 →
      (∀ rb1 : MachineRegs,
        rb1.sp = sp →
        rb1.x19 = rb.x19 → rb1.x20 = rb.x20 → rb1.x21 = rb.x21 → rb1.x22 = rb.x22 →
        rb1.x23 = rb.x23 → rb1.x24 = rb.x24 → rb1.x25 = rb.x25 → rb1.x26 = rb.x26 →
        rb1.x27 = rb.x27 → rb1.x28 = rb.x28 → rb1.x29 = rb.x29 → rb1.x30 = rb.x30 →
        Reaches onExit (plSub.atomAddr ser4LoopAtom.id + 0x00d0#64)
          (CodeAtomLoaded ser4LoopAtom plSub ∗ regsOwn rb1 ∗
            vec16PairsFrom (sp + 0x5e00#64) dqV (PolyVec128 v16) c rem ∗
            outSlots8 (sp + 0x4ab0#64) (ser4ChunkAt v16) c rem ∗ R) post) →
      Reaches onExit (plSub.atomAddr ser4LoopAtom.id + 0#64)
        (CodeAtomLoaded ser4LoopAtom plSub ∗ regsOwn rb ∗
          vec16PairsFrom (sp + 0x5e00#64) dqV (PolyVec128 v16) c rem ∗
          uninitSlots (sp + 0x4ab0#64) (8 * c) 8 rem ∗ R) post := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ hgt; omega
  | succ rem ih =>
    intro c rb R post hsum _ hrsp hx8 hx9 hx10 hv0 hv1 hv2 hv3 hv4 hv5 hDone
    cases rem with
    | zero =>
      have hc15 : c = 15 := by omega
      subst hc15; dsimp only [vec16PairsFrom, uninitSlots, outSlots8]
      refine reaches_frame
        (step_ser4_body (dqV := dqV) v16 (by decide) hsp hsp_hi hrsp hx8 hx9 hx10 hv0 hv1 hv2 hv3 hv4 hv5
          fun rb1 gsp _ _ _ g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 gpst _ _ _ _ _ _ => ?_)
        (by sep_cancel; exact Entails.refl _)
      have hpst_eq : rb1.pstate = subPState 0x440#64 0x440#64 := by simpa using gpst
      rcases rb1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
        x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst1, fpsr1, sr1⟩
      dsimp only at hpst_eq; subst hpst_eq
      sym_branch hbr
      refine Reaches.mono_pre ?_ (hDone _ gsp g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30)
      dsimp only [vec16PairsFrom, outSlots8]; sep_cancel
    | succ rem' =>
      have hc : c < 16 := by omega
      have hlt15 : c < 15 := by omega
      have hmul8 : 8 * c + 8 = 8 * (c + 1) := by omega
      rw [vec16PairsFrom_cons (sp + 0x5e00#64) dqV (PolyVec128 v16) c (rem' + 1),
          uninitSlots_cons (sp + 0x4ab0#64) (8 * c) 8 (rem' + 1), hmul8]
      refine reaches_frame
        (step_ser4_body (dqV := dqV) v16 hc hsp hsp_hi hrsp hx8 hx9 hx10 hv0 hv1 hv2 hv3 hv4 hv5
          fun rb1 gsp gx8 gx9 gx10 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 gpst gv0 gv1 gv2 gv3 gv4 gv5 => ?_)
        (by sep_cancel; exact Entails.refl _)
      rcases rb1 with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
        x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, rsp, pst1, fpsr1, sr1⟩
      dsimp only at gpst; subst gpst
      sym_branch hbr
      · refine reaches_frame
          (ih (c + 1) (by omega) (by omega) gsp gx8 gx9 gx10 gv0 gv1 gv2 gv3 gv4 gv5
            fun rb2 ksp k19 k20 k21 k22 k23 k24 k25 k26 k27 k28 k29 k30 => ?_)
          (by sep_cancel; exact Entails.refl _)
        have hm1 := vec16PairsFrom_cons (sp + 0x5e00#64) dqV (PolyVec128 v16) c (rem' + 1)
        have hm2 := outSlots8_cons (sp + 0x4ab0#64) (ser4ChunkAt v16) c (rem' + 1)
        refine Reaches.mono_pre (by rw [hm1, hm2]; sep_cancel)
          (hDone rb2 ksp (k19.trans g19) (k20.trans g20) (k21.trans g21) (k22.trans g22)
            (k23.trans g23) (k24.trans g24) (k25.trans g25) (k26.trans g26)
            (k27.trans g27) (k28.trans g28) (k29.trans g29) (k30.trans g30))
      · rcases c with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | c <;>
          first | omega | cases hbr

end Ser4LoopIndIrred

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencVA
