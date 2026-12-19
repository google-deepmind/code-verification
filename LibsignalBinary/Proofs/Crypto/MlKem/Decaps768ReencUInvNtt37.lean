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
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper
meta import Lean
meta import ProofLib
meta import GeneratedLean.CryptoAtoms
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleBase
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1SampleMeta
meta import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper

/-!
# Unrolled Stages 3–7 NEON `InvNTT` for `ReencU` (`[0x9f28 .. 0xb4e4]`) (`Decaps768ReencUInvNtt37`)

Steps the `1,391`-instruction straight-line NEON `InvNTT` Stages 3–7 + final Barrett block
`[0x9f28 .. 0xb4e4]` across 8 relocation-free sub-atoms via `AutoFastNttStepper`, and proves the
post-`InvNTT` normalization lemmas (`invNttNormOut16`, `postInvNtt_vec_eq`, `invNttNormOut16_spec`)
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37

open Arm64 (leBytes128)
open Arm64.Process (ProcessOutcome)
open AtomSep (MachineRegs Reaches SepProp emp ptsTo ptsToUninit regsOwn)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec (
  Poly Poly16 polyAdd polyInvNtt vecDotNtt
  neonBarrettReduce16 neonMontgomeryMul16
  neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  dup8x16 ext_lane16 lane16_dup8x16 PolyVec128 lane16_polyVec128)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h lane16_simdAdd8h)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (zetaTableAt)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  simdMontMul8h lane16_simdMontMul8h neonBarrettReducePoly16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv polyAdd16 polyAdd16_spec)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  simdBarrett8h lane16_simdBarrett8h
  vecDotNtt_canonical neonPolyInvNttFromMontInv16 neonPolyInvNttFromMontInv16_spec)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1DotProdBase (getD_ofFn_256)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl codeAtomLoaded_subslice_noRelocs)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768Defs (
  decapsulateNeonAtom decapsulateNeonAtom_len Decaps768LoadedCtx
  poly16ToBytes vec32ToBytes vec32SlotsFrom ptsTo_vec32ToBytes_eq_slots16)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768InvNttPure (neonInvNttStage16_size)
open LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencNoiseBase (ctx_decapsNeon)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps2InvNttPure (
  st0 stOut polyVec128_eq_st0 stOut_eq_inv_polyVec128)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1InvNtt37Step (
  with_sub_front drop_sub_front pull_uninit4 bind_regs2)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoFastNttStepper (
  swap_raw_front sub_pc_adv_gen sub_pc_enter_gen)

/-! ## 1. 8-Slice Unrolled NEON `InvNTT` Stages 3–7 (`+0x9f28 .. +0xb4e4`) -/

private def natVecSlotsFrom (base : BitVec 64) (f : Nat → BitVec 128) : Nat → Nat → SepProp
  | _, 0 => emp
  | k, n + 1 =>
    ptsTo (base + BitVec.ofNat 64 (16 * k)) .full (leBytes128 (f k)) ∗
      natVecSlotsFrom base f (k + 1) n

section Inv37Irred
attribute [local irreducible] PolyVec128 neonInvNttMontgomery16 neonInvNttStage16

set_option maxRecDepth 262144 in
private theorem ptsTo_poly16_eq_st0_slots (base : BitVec 64) (p : Poly16) :
    ptsTo base .full (poly16ToBytes p) = natVecSlotsFrom base (st0 p) 0 32 := by
  change ptsTo base .full (vec32ToBytes (PolyVec128 p)) = _
  rw [ptsTo_vec32ToBytes_eq_slots16]
  have haux : ∀ k n, k + n ≤ 32 →
      vec32SlotsFrom base .full (PolyVec128 p) k n = natVecSlotsFrom base (st0 p) k n := by
    intro k n hkn
    induction n generalizing k with
    | zero => rfl
    | succ m ih =>
      dsimp only [vec32SlotsFrom, natVecSlotsFrom]; rw [ih (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [hfin, polyVec128_eq_st0 p k hk]
  exact haux 0 32 (by decide)

set_option maxRecDepth 262144 in
private theorem stOut_slots_eq_ptsTo_poly16 (base : BitVec 64) {dot p2 : Poly16}
    (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) :
    natVecSlotsFrom base (stOut p2) 0 32 =
      ptsTo base .full (poly16ToBytes (neonInvNttMontgomery16 dot)) := by
  subst hp2
  change _ = ptsTo base .full (vec32ToBytes (PolyVec128 (neonInvNttMontgomery16 dot)))
  rw [ptsTo_vec32ToBytes_eq_slots16]
  have haux : ∀ k n, k + n ≤ 32 →
      natVecSlotsFrom base (stOut (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) k n =
        vec32SlotsFrom base .full (PolyVec128 (neonInvNttMontgomery16 dot)) k n := by
    intro k n hkn
    induction n generalizing k with
    | zero => rfl
    | succ m ih =>
      dsimp only [natVecSlotsFrom, vec32SlotsFrom]; rw [ih (k + 1) (by omega)]
      have hk : k < 32 := by omega
      have hfin : (⟨k % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨k, hk⟩ := by
        ext; exact Nat.mod_eq_of_lt hk
      rw [hfin, stOut_eq_inv_polyVec128 hdot k hk]
  exact haux 0 32 (by decide)

/-- Preserved GPRs across `+0x9f28 .. +0xb4e4` (every GPR except `x0`, `x9`, `x13`). -/
@[expose] def UInv37Preserved (rb rb' : MachineRegs) : Prop :=
  rb'.sp = rb.sp ∧ rb'.x1 = rb.x1 ∧ rb'.x2 = rb.x2 ∧ rb'.x3 = rb.x3 ∧ rb'.x4 = rb.x4 ∧
  rb'.x5 = rb.x5 ∧ rb'.x6 = rb.x6 ∧ rb'.x7 = rb.x7 ∧ rb'.x8 = rb.x8 ∧ rb'.x10 = rb.x10 ∧
  rb'.x11 = rb.x11 ∧ rb'.x12 = rb.x12 ∧ rb'.x14 = rb.x14 ∧ rb'.x15 = rb.x15 ∧
  rb'.x16 = rb.x16 ∧ rb'.x17 = rb.x17 ∧ rb'.x18 = rb.x18 ∧ rb'.x19 = rb.x19 ∧
  rb'.x20 = rb.x20 ∧ rb'.x21 = rb.x21 ∧ rb'.x22 = rb.x22 ∧ rb'.x23 = rb.x23 ∧
  rb'.x24 = rb.x24 ∧ rb'.x25 = rb.x25 ∧ rb'.x26 = rb.x26 ∧ rb'.x27 = rb.x27 ∧
  rb'.x28 = rb.x28 ∧ rb'.x29 = rb.x29 ∧ rb'.x30 = rb.x30 ∧ rb'.simd.v0 = rb.simd.v0

set_option maxRecDepth 8192 in
private def uInv37s0 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0x9f28 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s1 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xa1e0 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s2 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xa498 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s3 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xa750 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s4 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xaa08 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s5 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xacc0 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s6 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xaf78 0x2b8
set_option maxRecDepth 8192 in
private def uInv37s7 : List (BitVec 8) := slice_atom_bytes% rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon26decapsulate_compressed_keyKj3_Kj480_Kj960_KB1z_Kj4a0_Kj440_KB1z_Kj3c0_Kj80_Kja_Kj4_Kj140_Kj2_KB2d_KB2w_KB2d_Kj460_EB8Atom 0xb230 0x2b4

private theorem fast_len_eq_u {xs : List (BitVec 8)} {n : Nat}
    (h : AtomSep.Process.fastLenBytes xs = n) : xs.length = n := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]; exact h

private theorem shift8_or_eq_add_u (a b : Nat) (hb : b < 256) :
    a <<< 8 ||| b = a * 256 + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.testBit_shiftLeft, show a * 256 + b = 2 ^ 8 * a + b by omega,
      Nat.testBit_two_pow_mul_add a (show b < 2 ^ 8 by omega) i]
  by_cases hi : i < 8
  · simp [hi, show ¬(i ≥ 8) by omega]
  · have hb0 : b.testBit i = false := Nat.testBit_lt_two_pow (by
      have hpow : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega); omega)
    simp [hi, show i ≥ 8 by omega, hb0]

private theorem fastWordEq_u (b0 b1 b2 b3 : BitVec 8) (w : BitVec 32) :
    Nat.beq
      (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val))))))
      w.toFin.val = ((b3 ++ b2 ++ b1 ++ b0) == w) := by
  have hval : (b3 ++ b2 ++ b1 ++ b0).toNat =
      b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)) := by
    simp only [BitVec.toNat_append]
    rw [shift8_or_eq_add_u _ _ b2.isLt, shift8_or_eq_add_u _ _ b1.isLt, shift8_or_eq_add_u _ _ b0.isLt]
    change _ = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * b3.toNat)); omega
  change Nat.beq _ w.toNat = ((b3 ++ b2 ++ b1 ++ b0) == w)
  have hbeq : ((b3 ++ b2 ++ b1 ++ b0) == w) = Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat := by
    cases h : ((b3 ++ b2 ++ b1 ++ b0) == w)
    · symm; cases hb : Nat.beq (b3 ++ b2 ++ b1 ++ b0).toNat w.toNat
      · rfl
      · have heq := BitVec.eq_of_toNat_eq (Nat.eq_of_beq_eq_true hb); subst heq; simp at h
    · symm; rw [beq_iff_eq] at h; subst h; exact Nat.beq_refl _
  rw [hbeq, hval]; rfl

private inductive FastBytePhaseU where
  | s0 | s1 (b0 : Nat) | s2 (b0 b1 : Nat) | s3 (b0 b1 b2 : Nat)

private noncomputable def fastNttLookupU : Ntt768SimdMoves.WordTree → Nat → Nat :=
  @Ntt768SimdMoves.WordTree.rec (fun _ => Nat → Nat)
    (fun w _ => w.toFin.val)
    (fun _ _ ihE ihO idx =>
      @Bool.rec (fun _ => Nat) (ihO (Nat.div idx 2)) (ihE (Nat.div idx 2)) (Nat.beq (Nat.mod idx 2) 0))

private theorem fastNttLookupU_eq : ∀ (t : Ntt768SimdMoves.WordTree) (idx : Nat),
    fastNttLookupU t idx = (t.lookup idx).toFin.val
  | .leaf _, _ => rfl
  | .node even odd, idx => by
    change @Bool.rec (fun _ => Nat) (fastNttLookupU odd (Nat.div idx 2)) (fastNttLookupU even (Nat.div idx 2))
      (Nat.beq (Nat.mod idx 2) 0) = _
    dsimp only [Ntt768SimdMoves.WordTree.lookup]
    cases h : Nat.beq (Nat.mod idx 2) 0
    · have h' : (idx % 2 == 0) = false := h; rw [h']; exact fastNttLookupU_eq odd (idx / 2)
    · have h' : (idx % 2 == 0) = true := h; rw [h']; exact fastNttLookupU_eq even (idx / 2)

private noncomputable def fastCheckNttWTreeU (t : Ntt768SimdMoves.WordTree) :
    List (BitVec 8) → FastBytePhaseU → Nat → Bool :=
  @List.rec (BitVec 8) (fun _ => FastBytePhaseU → Nat → Bool)
    (fun _ _ => true)
    (fun b _ ih phase base =>
      @FastBytePhaseU.rec (fun _ => Bool)
        (ih (.s1 b.toFin.val) base)
        (fun b0 => ih (.s2 b0 b.toFin.val) base)
        (fun b0 b1 => ih (.s3 b0 b1 b.toFin.val) base)
        (fun b0 b1 b2 =>
          @Bool.rec (fun _ => Bool) false (ih .s0 (Nat.succ base))
            (Nat.beq (Nat.add b0 (Nat.mul 256 (Nat.add b1 (Nat.mul 256 (Nat.add b2 (Nat.mul 256 b.toFin.val))))))
              (fastNttLookupU t base)))
        phase)

private theorem fastCheckNttWTreeU_eq (t : Ntt768SimdMoves.WordTree) : ∀ (bs : List (BitVec 8)) (base : Nat),
    fastCheckNttWTreeU t bs .s0 base = Ntt768SimdMoves.checkWordTree bs base t
  | b0 :: b1 :: b2 :: b3 :: rest, base => by
    change @Bool.rec (fun _ => Bool) false (fastCheckNttWTreeU t rest .s0 (Nat.succ base))
      (Nat.beq (Nat.add b0.toFin.val (Nat.mul 256 (Nat.add b1.toFin.val
        (Nat.mul 256 (Nat.add b2.toFin.val (Nat.mul 256 b3.toFin.val)))))) (fastNttLookupU t base)) = _
    dsimp only [Ntt768SimdMoves.checkWordTree]
    rw [fastNttLookupU_eq, fastWordEq_u]
    cases ((b3 ++ b2 ++ b1 ++ b0) == t.lookup base)
    · rfl
    · simp only [Bool.true_and]; exact fastCheckNttWTreeU_eq t rest (base + 1)
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => rfl

private theorem fastCheckNttWTreeU_sound {t : Ntt768SimdMoves.WordTree} {bs : List (BitVec 8)}
    (h : fastCheckNttWTreeU t bs .s0 0 = true) :
    Ntt768SimdMoves.checkWordTree bs 0 t = true := by
  rw [← fastCheckNttWTreeU_eq]; exact h

private meta partial def buildNttWTreeExprU (words : Array Lean.Expr) : Lean.Expr :=
  if _ : words.size ≤ 1 then
    let w := if h0 : 0 < words.size then words[0] else
      Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit 0)
    Lean.mkApp (Lean.mkConst ``Ntt768SimdMoves.WordTree.leaf) w
  else Id.run do
    let mut evens : Array Lean.Expr := #[]
    let mut odds : Array Lean.Expr := #[]
    for i in [0 : words.size] do
      if i % 2 == 0 then evens := evens.push words[i]! else odds := odds.push words[i]!
    return Lean.mkApp2 (Lean.mkConst ``Ntt768SimdMoves.WordTree.node)
      (buildNttWTreeExprU evens) (buildNttWTreeExprU odds)

private meta partial def extractWordsFromNttTreeU (t : Lean.Expr) : Array Lean.Expr :=
  let tc := t.cleanupAnnotations
  if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.leaf 1 then #[tc.getArg! 0]
  else if tc.isAppOfArity ``Ntt768SimdMoves.WordTree.node 2 then
    let ev := extractWordsFromNttTreeU (tc.getArg! 0)
    let od := extractWordsFromNttTreeU (tc.getArg! 1)
    Id.run do
      let mut res : Array Lean.Expr := Array.mkEmpty (ev.size + od.size)
      for i in [0 : ev.size] do
        res := res.push ev[i]!
        if i < od.size then res := res.push od[i]!
      return res
  else #[]

local elab "#derive_ntt_cached_u" id:ident : command => do
  let atomDeclName ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo id)
  let atomExpr := Lean.mkConst atomDeclName
  let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
  let (n, treeE) ← Lean.Elab.Command.liftCoreM do
    Lean.withoutExporting do
      Lean.Meta.MetaM.run' do
        let mut cur ← Lean.Meta.whnf bytesExpr
        let mut byteVals : Array Nat := #[]
        while cur.isAppOfArity ``List.cons 3 do
          let some b ← AtomSep.SymExecImpl.evalClosedBitVecNat? 8 (cur.getArg! 1)
            | throwError "derive_ntt_cached_u: non-literal byte"
          byteVals := byteVals.push b.toNat
          cur ← Lean.Meta.whnf (cur.getArg! 2)
        let n := byteVals.size; let nWords := n / 4
        let mut wLits : Array Lean.Expr := Array.mkEmpty nWords
        for k in [0 : nWords] do
          let wNat := byteVals[4 * k]! ||| (byteVals[4 * k + 1]! <<< 8) |||
            (byteVals[4 * k + 2]! <<< 16) ||| (byteVals[4 * k + 3]! <<< 24)
          wLits := wLits.push (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 32) (Lean.mkNatLit wNat))
        return (n, buildNttWTreeExprU wLits)
  let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
  let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
  let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
  let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
  let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
  let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
  let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
  Lean.Elab.Command.liftCoreM do
    Lean.withExporting (isExporting := false) do
      Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx tNm []
        (Lean.mkConst ``Ntt768SimdMoves.WordTree) treeE (.regular 0) .safe [tNm]))
      Lean.enableRealizationsForConst tNm
      let tConst := Lean.mkConst tNm
      let chkTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Bool)
        (Lean.mkApp3 (Lean.mkConst ``Ntt768SimdMoves.checkWordTree) bytesExpr (Lean.mkNatLit 0) tConst)
        (Lean.mkConst ``Bool.true)
      let chkPrf := Lean.mkAppN (Lean.mkConst ``fastCheckNttWTreeU_sound)
        #[tConst, bytesExpr, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true)]
      Lean.addDecl (.thmDecl { name := cNm, levelParams := [], type := chkTy, value := chkPrf })
      Lean.enableRealizationsForConst cNm
      let lenExpr := Lean.mkApp2 (Lean.mkConst ``List.length [Lean.Level.zero])
        (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 8)) bytesExpr
      let lenSymmTy := Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n) lenExpr
      let hLenFwd := Lean.mkAppN (Lean.mkConst ``fast_len_eq_u)
        #[bytesExpr, Lean.mkNatLit n, Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit n)]
      let lenSymmPrf := Lean.mkAppN (Lean.mkConst ``Eq.symm [Lean.Level.one])
        #[Lean.mkConst ``Nat, lenExpr, Lean.mkNatLit n, hLenFwd]
      Lean.addDecl (.thmDecl { name := lNm, levelParams := [], type := lenSymmTy, value := lenSymmPrf })
      Lean.enableRealizationsForConst lNm
      let alignTy ← Lean.Meta.MetaM.run' do
        Lean.Meta.mkEq
          (← Lean.Meta.mkAppM ``HMod.hMod #[
            ← Lean.Meta.mkAppM ``Nat.max #[Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.align) atomExpr, Lean.mkNatLit 4],
            Lean.mkNatLit 4])
          (Lean.mkNatLit 0)
      let alignPrf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Nat) (Lean.mkNatLit 0)
      Lean.addDecl (.thmDecl { name := aNm, levelParams := [], type := alignTy, value := alignPrf })
      Lean.enableRealizationsForConst aNm

private meta def regToExprU : Arm64.Reg → Lean.Expr
  | .gpr r => Lean.mkApp (Lean.mkConst ``Arm64.Reg.gpr) (Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit 5) (Lean.mkNatLit r.toNat))
  | .sp => Lean.mkConst ``Arm64.Reg.sp
  | .xzr => Lean.mkConst ``Arm64.Reg.xzr

private meta def instrToExprU? (inst : Arm64.Instr) : Option Lean.Expr :=
  let bE := fun (b : Bool) => if b then Lean.mkConst ``Bool.true else Lean.mkConst ``Bool.false
  let bv := fun (w n : Nat) => Lean.mkApp2 (Lean.mkConst ``BitVec.ofNat) (Lean.mkNatLit w) (Lean.mkNatLit n)
  let am := fun (base : Arm64.Reg) (imm : BitVec 64) => Lean.mkApp2 (Lean.mkConst ``Arm64.AddrMode.Offset) (regToExprU base) (bv 64 imm.toNat)
  let qSz := Lean.mkConst ``Arm64.SimdMemSize.Q128
  match inst with
  | .simdThreeSame q u sz rm op rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdThreeSame) #[bE q, bE u, bv 2 sz.toNat, bv 5 rm.toNat, bv 5 op.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdImmShift q u immh immb opc rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdImmShift) #[bE q, bE u, bv 4 immh.toNat, bv 3 immb.toNat, bv 5 opc.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .simdInsDup q op imm5 imm4 rn rd =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.simdInsDup) #[bE q, bE op, bv 5 imm5.toNat, bv 4 imm4.toNat, bv 5 rn.toNat, bv 5 rd.toNat])
  | .ldrSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.ldrSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .strSimd .Q128 vt (.Offset base imm) => some (Lean.mkApp3 (Lean.mkConst ``Arm64.Instr.strSimd) qSz (bv 5 vt.toNat) (am base imm))
  | .ldpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.ldpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .stpSimd .Q128 vt1 vt2 (.Offset base imm) => some (Lean.mkApp4 (Lean.mkConst ``Arm64.Instr.stpSimd) qSz (bv 5 vt1.toNat) (bv 5 vt2.toNat) (am base imm))
  | .moveWide .W32 .MOVZ rd imm16 hw =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.moveWide) #[Lean.mkConst ``Arm64.RegWidth.W32, Lean.mkConst ``Arm64.MoveWideOp.MOVZ, regToExprU rd, bv 16 imm16.toNat, Lean.mkNatLit hw])
  | .logicalShift .W64 .ORR rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.logicalShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.LogicalOp.ORR, regToExprU rd, regToExprU rn, regToExprU rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | .addSubImm .W64 .ADD rd rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprU rd, regToExprU rn, bv 12 imm12.toNat, bE sh])
  | .addSubImm .W64 .SUBS .xzr rn imm12 sh =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubImm) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.SUBS, Lean.mkConst ``Arm64.Reg.xzr, regToExprU rn, bv 12 imm12.toNat, bE sh])
  | .addSubShift .W64 .ADD rd rn rm .LSL amt =>
    some (Lean.mkAppN (Lean.mkConst ``Arm64.Instr.addSubShift) #[Lean.mkConst ``Arm64.RegWidth.W64, Lean.mkConst ``Arm64.AddSubOp.ADD, regToExprU rd, regToExprU rn, regToExprU rm, Lean.mkConst ``Arm64.ShiftType.LSL, Lean.mkNatLit amt])
  | _ => none

private meta def buildCachedFastNttU? (mvarId : Lean.MVarId) :
    Lean.MetaM (Option Encaps1InvNtt37Step.FastNttAtomFacts) :=
  mvarId.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let pC := (gTy.getArg! 2).cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do return none
    let ctxC := (pC.getArg! 0).cleanupAnnotations
    unless ctxC.isAppOfArity ``CodeAtomLoaded 2 do return none
    let some atomDeclName := (ctxC.getArg! 0).cleanupAnnotations.constName? | return none
    let env ← Lean.getEnv; let curNs ← Lean.getCurrNamespace
    let userDeclName := (Lean.privateToUserName? atomDeclName).getD atomDeclName
    let baseFull := curNs ++ Lean.Name.mkSimple userDeclName.getString!
    let tNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree")
    let cNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_wtree_ok")
    let lNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_len_symm")
    let aNm := Lean.mkPrivateName env (baseFull.appendAfter "_fast_ntt_align")
    let some (.defnInfo ti) := env.find? tNm | return none
    unless env.contains cNm && env.contains lNm && env.contains aNm do return none
    let atomExpr := Lean.mkConst atomDeclName
    let bytesExpr := Lean.mkApp (Lean.mkConst ``AtomSep.ObjLink.CodeAtom.bytes) atomExpr
    let wordLits := extractWordsFromNttTreeU ti.value
    let cb : Ntt768Step.CachedAtomFacts := {
      atomExpr := atomExpr, bytesExpr := bytesExpr, atomLen := wordLits.size * 4,
      hAtomLenSymm := Lean.mkConst lNm, hAlignAtom := Lean.mkConst aNm,
      wordTree? := some (Lean.mkConst tNm, Lean.mkConst cNm, wordLits)
    }
    let mut decoded : Array (Option (Arm64.Instr × Lean.Expr × Lean.Expr)) := Array.mkEmpty wordLits.size
    for wLit in wordLits do
      let some wBv ← AtomSep.SymExecImpl.evalClosedBitVecNat? 32 wLit | return none
      match Arm64.decode wBv >>= fun i => (instrToExprU? i).map (i, ·) with
      | some (inst, instExpr) =>
        let hDec ← match ← Ntt768Step.mkFastDecodeProof wBv.toNat.toUInt32 wLit instExpr with
          | some h => Pure.pure h
          | none =>
            let optInstr := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr)
            let someInst := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Arm64.Instr) instExpr
            Lean.Meta.mkExpectedTypeHint (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optInstr someInst)
              (← Lean.Meta.mkEq (Lean.mkApp (Lean.mkConst ``Arm64.decode) wLit) someInst)
        decoded := decoded.push (some (inst, instExpr, hDec))
      | none => decoded := decoded.push none
    return some ⟨cb, Lean.mkConst tNm, Lean.mkConst cNm, wordLits, decoded⟩

private meta def rewriteDecodeFastCoreU? (e : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
  let fn := e.getAppFn
  let some nm := fn.constName? | return none
  if nm.toString.startsWith "LibsignalBinary.Proofs.Crypto.MlKem.SimdEval.decode_" && e.getAppNumArgs ≥ 2 then
    let wLit := (e.getArg! 0).cleanupAnnotations
    let instExpr := e.getArg! 1
    if wLit.isAppOfArity ``BitVec.ofNat 2 then
      if let some nVal := (wLit.getArg! 1).cleanupAnnotations.rawNatLit? then
        let nLit := Lean.mkRawNatLit nVal
        let optNat := Lean.mkApp (Lean.mkConst ``Option [Lean.Level.zero]) (Lean.mkConst ``Nat)
        let someN := Lean.mkApp2 (Lean.mkConst ``Option.some [Lean.Level.zero]) (Lean.mkConst ``Nat) nLit
        let encCall := Lean.mkApp (Lean.mkConst ``AtomSep.FastDecode.encodeFastNat) instExpr
        if ← Lean.Meta.isDefEq encCall someN then
          let hEnc ← Lean.Meta.mkExpectedTypeHint
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) optNat someN) (← Lean.Meta.mkEq encCall someN)
          return some (Lean.mkApp3 (Lean.mkConst ``AtomSep.FastDecode.decode_of_encodeFastNat) instExpr nLit hEnc)
  return none

private meta partial def rewriteInvNttProofU (e : Lean.Expr) :
    Lean.MonadCacheT Lean.ExprStructEq Lean.Expr Lean.MetaM Lean.Expr :=
  Lean.checkCache (⟨e⟩ : Lean.ExprStructEq) fun _ => do
    if let some prf ← rewriteDecodeFastCoreU? e then return prf
    if e.isAppOfArity ``of_decide_eq_true 3 then
      let p := (e.getArg! 0).cleanupAnnotations
      if p.isAppOfArity ``LE.le 4 && (p.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
        let a := p.getArg! 2; let b := p.getArg! 3
        if !a.hasLooseBVars && !b.hasLooseBVars then
          return Lean.mkApp3 (Lean.mkConst ``Nat.le_of_ble_eq_true) a b
            (Lean.mkApp2 (Lean.mkConst ``Eq.refl [Lean.Level.one]) (Lean.mkConst ``Bool) (Lean.mkConst ``Bool.true))
    match e with
    | .app f a => return e.updateApp! (← rewriteInvNttProofU f) (← rewriteInvNttProofU a)
    | .lam _ t b _ => return e.updateLambdaE! t (← rewriteInvNttProofU b)
    | .letE _ t v b _ => return e.updateLetE! t (← rewriteInvNttProofU v) (← rewriteInvNttProofU b)
    | .mdata _ b => return e.updateMData! (← rewriteInvNttProofU b)
    | _ => return e

private meta def atStopOffU (goal : Lean.MVarId) (stopOff : Nat) : Lean.MetaM Bool :=
  goal.withContext do
    let gTy := (← Lean.instantiateMVars (← goal.getType)).cleanupAnnotations
    if gTy.isAppOfArity ``AtomSep.Reaches 4 then
      if let some (_, _, curOff, _) ← AtomSep.SymExecImpl.parseAtomPc? (gTy.getArg! 1) then
        return curOff == stopOff
    return false

private meta def latchFpsrU (mvarId0 : Lean.MVarId) : Lean.MetaM Lean.MVarId := do
  let fpsrCand? ← mvarId0.withContext do
    let gTy := (← Lean.instantiateMVars (← mvarId0.getType)).cleanupAnnotations
    unless gTy.isAppOfArity ``AtomSep.Reaches 4 do return none
    let some (_, rbExpr) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? (gTy.getArg! 2) (gTy.getArg! 2) | return none
    let (f34, _) := AtomSep.SymExecImpl.extractMachineRegsFields rbExpr
    let fp := f34[33]!
    if !fp.hasMVar && !fp.cleanupAnnotations.isFVar then return some fp
    return none
  let some fpVal := fpsrCand? | return mvarId0
  let (gIntro, fid) ← mvarId0.withContext do
    let freshNm ← AtomSep.InvFrameImpl.freshUserName `fpsr_c
    let gDef ← mvarId0.define freshNm (Lean.mkApp (Lean.mkConst ``BitVec) (Lean.mkNatLit 32)) fpVal
    let (fid, gIntro) ← gDef.intro1P
    Pure.pure (gIntro, fid)
  gIntro.withContext do
    let gTy := (← Lean.instantiateMVars (← gIntro.getType)).cleanupAnnotations
    let P := gTy.getArg! 2
    let some (_, oldRb) := AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P P | return gIntro
    let (f34Init, sv32Init) := AtomSep.SymExecImpl.extractMachineRegsFields oldRb
    let rbNew := AtomSep.SymExecImpl.mkMachineRegsMk (f34Init.set! 33 (Lean.mkFVar fid))
      (AtomSep.SymExecImpl.mkSimdRegsMk sv32Init)
    let (PNew, _) := (AtomSep.InvFrameImpl.replaceFirstRegsOwnInSep? P rbNew).getD (P, oldRb)
    gIntro.replaceTargetDefEq (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) (gTy.getArg! 0) (gTy.getArg! 1) PNew (gTy.getArg! 3))

local syntax (name := fastInvNttUSyn) "fast_invntt_steps_u" " to " num : tactic

@[local tactic fastInvNttUSyn]
private meta def elabFastInvNttU : Lean.Elab.Tactic.Tactic
  | `(tactic| fast_invntt_steps_u to $offStx:num) => Lean.Elab.Tactic.withMainContext do
    let stopOff := offStx.getNat
    let g0 ← Lean.Elab.Tactic.getMainGoal
    let gOut ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
      let mut curGoal ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
      let dCache ← IO.mkRef ({} : Lean.ExprMap Lean.Expr)
      let some c ← buildCachedFastNttU? curGoal
        | throwError "fast_invntt_steps_u: missing cached FastNttAtomFacts"
      let (packedGoal, _) ← Ntt768Step.packBalGoalRest? curGoal
      curGoal := packedGoal
      let bv64Ty := AtomSep.SymExecImpl.bv64Type
      for _ in [0 : 64] do
        if (← atStopOffU curGoal stopOff) then break
        let (nextGoal, stepsDone, reachedStop) ← curGoal.withContext do
          let goalTy := (← Lean.instantiateMVars (← curGoal.getType)).cleanupAnnotations
          let (onExit, pc0, P0, post) := (goalTy.getArg! 0, goalTy.getArg! 1, goalTy.getArg! 2, goalTy.getArg! 3)
          let (mPcNext, mPNext) := (← Lean.Meta.mkFreshExprMVar bv64Ty, ← Lean.Meta.mkFreshExprMVar (Lean.mkConst ``AtomSep.SepProp))
          let midPost := Lean.Expr.lam `pc' bv64Ty (Lean.mkApp2 (Lean.mkConst ``AtomSep.sepConj)
            (Lean.mkApp (Lean.mkConst ``AtomSep.pure) (Lean.mkApp3 (Lean.mkConst ``Eq [Lean.Level.one]) bv64Ty (.bvar 0) mPcNext)) mPNext) .default
          let rawChunkTy := Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pc0 P0 midPost
          let mChunk ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar rawChunkTy
          let mut subGoal := mChunk.mvarId!; let mut steps := 0; let mut hit := false
          while steps < 48 do
            if (← atStopOffU subGoal stopOff) then hit := true; break
            subGoal ← AutoFastNttStepper.stepDirectFast dCache subGoal c
            steps := steps + 1
            if steps % 8 == 0 then subGoal ← Encaps1InvNtt37Step.foldGoalInvNtt subGoal
          subGoal ← Encaps1InvNtt37Step.foldGoalInvNtt subGoal
          if (← atStopOffU subGoal stopOff) then hit := true
          let (pcEnd, PEnd) ← subGoal.withContext do
            let endTy := (← Lean.instantiateMVars (← subGoal.getType)).cleanupAnnotations
            let (pcE, pE) := (endTy.getArg! 1, endTy.getArg! 2)
            unless (← Lean.Meta.isDefEq mPcNext pcE) && (← Lean.Meta.isDefEq mPNext pE) do
              throwError "fast_invntt_steps_u: chunk unify failed"
            subGoal.assign (Lean.mkApp3 (Lean.mkConst ``AtomSep.Reaches.refl) onExit pcE pE)
            Pure.pure (← Lean.instantiateMVars pcE, ← Lean.instantiateMVars pE)
          let chunkPrfRaw ← Lean.instantiateMVars mChunk
          let chunkPrf ← (rewriteInvNttProofU chunkPrfRaw).run
          let chunkTy ← Lean.instantiateMVars rawChunkTy
          let mNext ← Lean.Meta.mkFreshExprSyntheticOpaqueMVar (Lean.mkApp4 (Lean.mkConst ``AtomSep.Reaches) onExit pcEnd PEnd post)
          let cutBody := Lean.mkAppN (Lean.mkConst ``AtomSep.Reaches.cut_at) #[onExit, pc0, pcEnd, P0, PEnd, post, .bvar 0, mNext]
          curGoal.assign (Lean.mkApp (Lean.Expr.lam `_hChunk chunkTy cutBody .default) chunkPrf)
          Pure.pure (← latchFpsrU mNext.mvarId!, steps, hit)
        curGoal ← Encaps1InvNtt37Step.foldGoalInvNtt nextGoal
        if reachedStop || stepsDone < 48 then break
      curGoal ← Ntt768Step.unpackBalGoalRest? curGoal
      Pure.pure curGoal
    Lean.Elab.Tactic.replaceMainGoal [gOut]
  | _ => Lean.Elab.throwUnsupportedSyntax

private def uInv37s0Atom : CodeAtom := subAtom 620 uInv37s0
private def uInv37s1Atom : CodeAtom := subAtom 621 uInv37s1
private def uInv37s2Atom : CodeAtom := subAtom 622 uInv37s2
private def uInv37s3Atom : CodeAtom := subAtom 623 uInv37s3
private def uInv37s4Atom : CodeAtom := subAtom 624 uInv37s4
private def uInv37s5Atom : CodeAtom := subAtom 625 uInv37s5
private def uInv37s6Atom : CodeAtom := subAtom 626 uInv37s6
private def uInv37s7Atom : CodeAtom := subAtom 627 uInv37s7
set_option maxRecDepth 8192 in #derive_ntt_cached_u uInv37s0Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_u uInv37s1Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_u uInv37s2Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_u uInv37s3Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_u uInv37s4Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_u uInv37s5Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_u uInv37s6Atom
set_option maxRecDepth 8192 in #derive_ntt_cached_u uInv37s7Atom

private noncomputable def fastMatchAll : List (List (BitVec 8)) → List (BitVec 8) → Bool
  | [], _ => true
  | s :: ss, rest =>
    match AtomSep.Process.fastMatchBytes s rest with
    | none => false
    | some rem => fastMatchAll ss rem

private theorem fastMatchAll_sound :
    ∀ (ss : List (List (BitVec 8))) (rest : List (BitVec 8)),
      fastMatchAll ss rest = true → ∃ tail, rest = ss.flatten ++ tail
  | [], rest, _ => ⟨rest, rfl⟩
  | s :: ss, rest, h => by
    unfold fastMatchAll at h
    cases hm : AtomSep.Process.fastMatchBytes s rest with
    | none => rw [hm] at h; cases h
    | some rem =>
      rw [hm] at h
      have hs := AtomSep.Process.fastMatchBytes_sound s hm
      rcases fastMatchAll_sound ss rem h with ⟨tail, ht⟩
      exact ⟨tail, by rw [hs, ht, List.flatten_cons, List.append_assoc]⟩

private theorem uInv37_all_slices :
    uInv37s0 = (decapsulateNeonAtom.bytes.drop 0x9f28).take 0x2b8 ∧
    uInv37s1 = (decapsulateNeonAtom.bytes.drop 0xa1e0).take 0x2b8 ∧
    uInv37s2 = (decapsulateNeonAtom.bytes.drop 0xa498).take 0x2b8 ∧
    uInv37s3 = (decapsulateNeonAtom.bytes.drop 0xa750).take 0x2b8 ∧
    uInv37s4 = (decapsulateNeonAtom.bytes.drop 0xaa08).take 0x2b8 ∧
    uInv37s5 = (decapsulateNeonAtom.bytes.drop 0xacc0).take 0x2b8 ∧
    uInv37s6 = (decapsulateNeonAtom.bytes.drop 0xaf78).take 0x2b8 ∧
    uInv37s7 = (decapsulateNeonAtom.bytes.drop 0xb230).take 0x2b4 := by
  have hm : fastMatchAll [uInv37s0, uInv37s1, uInv37s2, uInv37s3, uInv37s4, uInv37s5, uInv37s6, uInv37s7]
      (AtomSep.Process.fastDropBytes 0x9f28 decapsulateNeonAtom.bytes) = true := rfl
  rcases fastMatchAll_sound _ _ hm with ⟨tail, htail⟩
  rw [AtomSep.Process.fastDropBytes_eq_drop] at htail
  have step : ∀ {s rest : List (BitVec 8)} {off len : Nat},
      decapsulateNeonAtom.bytes.drop off = s ++ rest →
      AtomSep.Process.fastLenBytes s = len →
      s = (decapsulateNeonAtom.bytes.drop off).take len ∧
      decapsulateNeonAtom.bytes.drop (off + len) = rest := by
    intro s rest off len h hlen
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    refine ⟨by rw [h, ← hlen, List.take_left], ?_⟩
    rw [← List.drop_drop, h, ← hlen, List.drop_left]
  simp only [List.flatten_cons, List.flatten_nil, List.nil_append, List.append_assoc] at htail
  obtain ⟨h0, r0⟩ := step htail (len := 0x2b8) rfl
  obtain ⟨h1, r1⟩ := step r0 (len := 0x2b8) rfl
  obtain ⟨h2, r2⟩ := step r1 (len := 0x2b8) rfl
  obtain ⟨h3, r3⟩ := step r2 (len := 0x2b8) rfl
  obtain ⟨h4, r4⟩ := step r3 (len := 0x2b8) rfl
  obtain ⟨h5, r5⟩ := step r4 (len := 0x2b8) rfl
  obtain ⟨h6, r6⟩ := step r5 (len := 0x2b8) rfl
  obtain ⟨h7, _⟩ := step r6 (len := 0x2b4) rfl
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩

private theorem uInv37_norel_win :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < 0x9f28 ∨ 0xb4e4 ≤ r.offset)) = true := by
  decide

private theorem uInv37_norel {start len : Nat}
    (hge : 0x9f28 ≤ start := by decide) (hle : start + len ≤ 0xb4e4 := by decide) :
    decapsulateNeonAtom.relocs.all (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by
  have hwin := List.all_eq_true.mp uInv37_norel_win
  rw [List.all_eq_true]
  intro r hr
  have h := of_decide_eq_true (hwin r hr)
  exact decide_eq_true (by omega)

private theorem sub_pc_adv_named (atom sub : CodeAtom) (pl : LinkPlacement) (s len e : BitVec 64)
    (h : s + len = e) :
    (shiftPl pl (pl.atomAddr atom.id + s)).atomAddr sub.id + len = pl.atomAddr atom.id + e := by
  change (pl.atomAddr atom.id + s) + len = _; rw [BitVec.add_assoc, h]

private theorem cal_uInv37s0 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded uInv37s0Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0x9f28#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 620) (start := 0x9f28) (len := 0x2b8) uInv37_all_slices.1 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) uInv37_norel)
private theorem cal_uInv37s1 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded uInv37s1Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa1e0#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 621) (start := 0xa1e0) (len := 0x2b8) uInv37_all_slices.2.1 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) uInv37_norel)
private theorem cal_uInv37s2 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded uInv37s2Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa498#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 622) (start := 0xa498) (len := 0x2b8) uInv37_all_slices.2.2.1 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) uInv37_norel)
private theorem cal_uInv37s3 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded uInv37s3Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xa750#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 623) (start := 0xa750) (len := 0x2b8) uInv37_all_slices.2.2.2.1 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) uInv37_norel)
private theorem cal_uInv37s4 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded uInv37s4Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xaa08#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 624) (start := 0xaa08) (len := 0x2b8) uInv37_all_slices.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) uInv37_norel)
private theorem cal_uInv37s5 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded uInv37s5Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xacc0#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 625) (start := 0xacc0) (len := 0x2b8) uInv37_all_slices.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) uInv37_norel)
private theorem cal_uInv37s6 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded uInv37s6Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xaf78#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 626) (start := 0xaf78) (len := 0x2b8) uInv37_all_slices.2.2.2.2.2.2.1 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) uInv37_norel)
private theorem cal_uInv37s7 (pl : LinkPlacement) : Decaps768LoadedCtx pl ⊢ CodeAtomLoaded uInv37s7Atom (shiftPl pl (pl.atomAddr decapsulateNeonAtom.id + 0xb230#64)) :=
  (ctx_decapsNeon pl).trans (codeAtomLoaded_subslice_noRelocs (idx := 627) (start := 0xb230) (len := 0x2b4) uInv37_all_slices.2.2.2.2.2.2.2 (by decide) (by decide) (by decide) (by rw [decapsulateNeonAtom_len]; omega) uInv37_norel)

attribute [local irreducible] Decaps768LoadedCtx zetaTableAt

set_option maxHeartbeats 400000 in
set_option maxRecDepth 262144 in
/-- Steps the `1,391`-instruction NEON `InvNTT` Stages 3–7 + final Barrett block (`+0x9f28 -> +0xb4e4`). -/
theorem step_reencU_invntt_37 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {sp uAddr : BitVec 64} {rb : MachineRegs} {dot p2 : Poly16}
    {R : SepProp} {post : BitVec 64 → SepProp}
    (hsp : rb.sp = sp) (hsp_al : sp.toNat % 16 = 0) (hx21 : rb.x21 = 31498#64) (hx26 : rb.x26 = uAddr)
    (hv11 : rb.simd.v11 = dup8x16 1024#16)
    (hv16 : rb.simd.v16 = dup8x16 0xd01#16)
    (hv17 : rb.simd.v17 = dup8x16 20159#16)
    (hdot : dot.size = 256)
    (hp2 : p2 = (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1)
    (hcont : ∀ rb' : MachineRegs, UInv37Preserved rb rb' →
      rb'.x0 = 16#64 → rb'.x9 = rb.x10 → rb'.x13 = rb.x12 →
      rb'.simd.v11 = dup8x16 1024#16 → rb'.simd.v16 = dup8x16 0xd01#16 →
      rb'.simd.v17 = dup8x16 20159#16 → rb'.simd.v23 = dup8x16 0xf2ff#16 →
      Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0xb4e4#64)
        (Decaps768LoadedCtx pl ∗ regsOwn rb' ∗
          ptsTo uAddr .full (poly16ToBytes (neonInvNttMontgomery16 dot)) ∗
          ptsToUninit (sp + 0x7c0#64) 0x190 ∗ R) post) :
    Reaches onExit (pl.atomAddr decapsulateNeonAtom.id + 0x9f28#64)
      (Decaps768LoadedCtx pl ∗ regsOwn rb ∗
        ptsTo uAddr .full (poly16ToBytes p2) ∗
        ptsToUninit (sp + 0x7c0#64) 0x190 ∗ R) post := by
  rw [pull_uninit4,
      show sp + 0x7c0#64 = sp + BitVec.ofNat 64 (16 * 124) from rfl,
      show (0x190 : Nat) = 16 * 25 from rfl]
  refine Encaps1SampleBase.materialize_rawSlots16 sp 124 25 (by decide) fun fScratch => ?_
  rw [swap_raw_front, ptsTo_poly16_eq_st0_slots uAddr p2]
  dsimp only [Encaps1SampleBase.rawSlots16, natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero]
  rcases rb with ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15,
    x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, spR, pst, fpsr,
    ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15,
     v16, v17, v18, v19, v20, v21, v22, v23, v24, v25, v26, v27, v28, v29, v30, v31⟩⟩
  dsimp only at hsp hx21 hx26 hv11 hv16 hv17
  subst spR x21 x26 hv11 hv16 hv17
  apply with_sub_front (cal_uInv37s0 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 620 uInv37s0 0x9f28#64]
  fast_invntt_steps_u to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom uInv37s0Atom pl 0x9f28#64 0x2b8#64 0xa1e0#64 rfl]
  apply with_sub_front (cal_uInv37s1 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 621 uInv37s1 0xa1e0#64]
  fast_invntt_steps_u to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom uInv37s1Atom pl 0xa1e0#64 0x2b8#64 0xa498#64 rfl]
  apply with_sub_front (cal_uInv37s2 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 622 uInv37s2 0xa498#64]
  fast_invntt_steps_u to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom uInv37s2Atom pl 0xa498#64 0x2b8#64 0xa750#64 rfl]
  apply with_sub_front (cal_uInv37s3 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 623 uInv37s3 0xa750#64]
  fast_invntt_steps_u to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom uInv37s3Atom pl 0xa750#64 0x2b8#64 0xaa08#64 rfl]
  apply with_sub_front (cal_uInv37s4 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 624 uInv37s4 0xaa08#64]
  fast_invntt_steps_u to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom uInv37s4Atom pl 0xaa08#64 0x2b8#64 0xacc0#64 rfl]
  apply with_sub_front (cal_uInv37s5 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 625 uInv37s5 0xacc0#64]
  fast_invntt_steps_u to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom uInv37s5Atom pl 0xacc0#64 0x2b8#64 0xaf78#64 rfl]
  apply with_sub_front (cal_uInv37s6 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 626 uInv37s6 0xaf78#64]
  fast_invntt_steps_u to 0x2b8
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom uInv37s6Atom pl 0xaf78#64 0x2b8#64 0xb230#64 rfl]
  apply with_sub_front (cal_uInv37s7 pl); conv => arg 2; rw [sub_pc_enter_gen decapsulateNeonAtom pl 627 uInv37s7 0xb230#64]
  fast_invntt_steps_u to 0x2b4
  apply drop_sub_front; conv => arg 2; rw [sub_pc_adv_named decapsulateNeonAtom uInv37s7Atom pl 0xb230#64 0x2b4#64 0xb4e4#64 rfl]
  sponge_free_range sp 0x7c0 0x950
  have hfold_u : natVecSlotsFrom uAddr (stOut p2) 0 32 =
      ptsTo uAddr .full (poly16ToBytes (neonInvNttMontgomery16 dot)) :=
    stOut_slots_eq_ptsTo_poly16 uAddr hdot hp2
  dsimp only [natVecSlotsFrom, Nat.reduceMul, Nat.reduceAdd, Nat.add_zero] at hfold_u
  simp only [AtomSep.sepConj_emp] at hfold_u
  have hswap_free : ∀ {f c r rest : SepProp}, (f ∗ c ∗ r ∗ rest) = (c ∗ r ∗ f ∗ rest) := fun {_ _ _ _} => swap_raw_front
  rw [hswap_free]
  apply bind_regs2; intro rb' hrb'
  refine Reaches.mono_pre ?_
    (hcont rb'
      (by subst hrb'; dsimp only [UInv37Preserved]; ((repeat refine ⟨rfl, ?_⟩); rfl))
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl)
      (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl) (by subst hrb'; rfl))
  simp only [AtomSep.emp_sepConj]
  rw [← hfold_u]
  invntt_frame

end Inv37Irred

/-! ## 2. Post-`InvNTT` + `e1[i]` Pure Normalization Lemmas -/

@[expose] def invNttNormOut16 (dot e : Poly16) : Poly16 :=
  (polyAdd16 (neonPolyInvNttFromMontInv16 dot) e).map neonBarrettReduce16

theorem postInvNtt_vec_eq {dot e : Poly16} (hdot : dot.size = 256) (k : Fin 32) :
    simdBarrett8h (simdAdd8h (PolyVec128 e k)
      (simdMontMul8h (PolyVec128 (neonInvNttMontgomery16 dot) k) (dup8x16 1441#16))) =
    PolyVec128 (invNttNormOut16 dot e) k := by
  have hinv_sz : (neonInvNttMontgomery16 dot).size = 256 := by
    unfold neonInvNttMontgomery16
    have s1 := neonInvNttStage16_size (len := 2) (kInit := 127) (barrettFirst := true) hdot (by decide) ⟨64, rfl⟩
    rcases e1 : neonInvNttStage16 2 127 true dot with ⟨p1, k1⟩; rw [e1] at s1; dsimp only at s1 ⊢
    have s2 := neonInvNttStage16_size (len := 4) (kInit := k1) (barrettFirst := false) s1 (by decide) ⟨32, rfl⟩
    rcases e2 : neonInvNttStage16 4 k1 false p1 with ⟨p2, k2⟩; rw [e2] at s2; dsimp only at s2 ⊢
    have s3 := neonInvNttStage16_size (len := 8) (kInit := k2) (barrettFirst := false) s2 (by decide) ⟨16, rfl⟩
    rcases e3 : neonInvNttStage16 8 k2 false p2 with ⟨p3, k3⟩; rw [e3] at s3; dsimp only at s3 ⊢
    have s4 := neonInvNttStage16_size (len := 16) (kInit := k3) (barrettFirst := true) s3 (by decide) ⟨8, rfl⟩
    rcases e4 : neonInvNttStage16 16 k3 true p3 with ⟨p4, k4⟩; rw [e4] at s4; dsimp only at s4 ⊢
    have s5 := neonInvNttStage16_size (len := 32) (kInit := k4) (barrettFirst := true) s4 (by decide) ⟨4, rfl⟩
    rcases e5 : neonInvNttStage16 32 k4 true p4 with ⟨p5, k5⟩; rw [e5] at s5; dsimp only at s5 ⊢
    have s6 := neonInvNttStage16_size (len := 64) (kInit := k5) (barrettFirst := true) s5 (by decide) ⟨2, rfl⟩
    rcases e6 : neonInvNttStage16 64 k5 true p5 with ⟨p6, k6⟩; rw [e6] at s6; dsimp only at s6 ⊢
    have s7 := neonInvNttStage16_size (len := 128) (kInit := k6) (barrettFirst := true) s6 (by decide) ⟨1, rfl⟩
    rcases e7 : neonInvNttStage16 128 k6 true p6 with ⟨p7, k7⟩; rw [e7] at s7; dsimp only at s7 ⊢
    rw [Array.size_map]; exact s7
  apply ext_lane16; intro i
  have hlt : 8 * k.val + i.val < 256 := by have := k.isLt; have := i.isLt; omega
  rw [lane16_simdBarrett8h, lane16_simdAdd8h, lane16_simdMontMul8h, lane16_dup8x16,
      lane16_polyVec128, lane16_polyVec128, lane16_polyVec128]
  unfold invNttNormOut16 neonPolyInvNttFromMontInv16
  have hadd_sz : (polyAdd16 ((neonInvNttMontgomery16 dot).map
      (fun c => neonMontgomeryMul16 c 1441#16)) e).size = 256 := by simp [polyAdd16]
  have hmap1 : (((polyAdd16 ((neonInvNttMontgomery16 dot).map
      (fun c => neonMontgomeryMul16 c 1441#16)) e).map neonBarrettReduce16).getD (8 * k.val + i.val) 0#16) =
      neonBarrettReduce16 ((polyAdd16 ((neonInvNttMontgomery16 dot).map
        (fun c => neonMontgomeryMul16 c 1441#16)) e).getD (8 * k.val + i.val) 0#16) := by
    simp [Array.getD, hadd_sz, hlt]
  rw [hmap1, polyAdd16, getD_ofFn_256 _ _ _ hlt]; dsimp only
  have hmap2 : ((neonInvNttMontgomery16 dot).map
      (fun c => neonMontgomeryMul16 c 1441#16)).getD (8 * k.val + i.val) 0#16 =
      neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD (8 * k.val + i.val) 0#16) 1441#16 := by
    simp [Array.getD, hinv_sz, hlt]
  rw [hmap2, BitVec.add_comm]

theorem invNttNormOut16_spec {dot e : Poly16} {aRow rHat : Array Poly} {fe : Poly}
    (hdot_b : PolyBounded16 6528 dot)
    (hdot_r : PolyRepresentsMontInv dot (vecDotNtt 3 aRow rHat))
    (he_b : PolyBounded16 2 e) (he_r : PolyRepresents e fe) :
    PolyBounded16 1664 (invNttNormOut16 dot e) ∧
    PolyRepresents (invNttNormOut16 dot e) (polyAdd (polyInvNtt (vecDotNtt 3 aRow rHat)) fe) := by
  have hmono : PolyBounded16 8704 dot :=
    ⟨hdot_b.1, fun i hi => ⟨by have := (hdot_b.2 i hi).1; omega, by have := (hdot_b.2 i hi).2; omega⟩⟩
  obtain ⟨_, hinv_b, hinv_r⟩ := neonPolyInvNttFromMontInv16_spec hmono hdot_r (vecDotNtt_canonical 3 aRow rHat)
  obtain ⟨_, hadd_r⟩ := polyAdd16_spec hinv_b he_b (by decide) hinv_r he_r
  exact neonBarrettReducePoly16_spec hadd_r

end LibsignalBinary.Proofs.Crypto.MlKem.Decaps768ReencUInvNtt37
