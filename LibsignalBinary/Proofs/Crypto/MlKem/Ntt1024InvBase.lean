/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata -- proof-setup: allow-public-import

/-!
# Shared Memory Layouts & Pure Vector/Polynomial Bridges for Kyber-1024 `InvNTT` (`Ntt1024InvBase`)

Provides:
1. Paired 128-bit `ptsToU128` polynomial slot layout (`polyPairRange`, `polyVecSlots`,
   `loopPairInv`) and exact 512-byte `ptsTo` / `bytesToPoly16` round-trip bridges (`poly16Bytes`);
2. AdvSIMD `simdMontMul8h` precomputed-constant (`c * 62209#16`) and `1441#16` / negated-`1441#16`
   identities, plus `.rodata` `tbl` evaluations for `invert_ntt_montgomery` layers `len = 2` and
   `len = 4`;
3. Pairwise `PolyVec128` characterizations of `neonInvNttStage16 2 127 true` and
   `neonInvNttStage16 4 63 false`;
4. Pure polynomial post-loop bridges (`uPostPoly16`, `vEncPostPoly16`, `wDecPostPoly16`) for
   Round-3 Kyber-1024 (`LibsignalBinary`).
-/

set_option autoImplicit false
set_option maxRecDepth 20000

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase

open Arm64 (leBytes64 leBytes128 word32OfBytesLE word64OfBytesLE)
open AtomSep (SepProp Dfrac ptsTo ptsToU128 emp sepConj sepConj_assoc sepConj_comm)
open CryptoGames.MLKEM (
  mlkemQ Poly Poly16 polyAdd polySub polyInvNtt vecDotNtt zetasTimesMontgomeryR
  neonBarrettReduce16 neonMontgomeryReduce16 neonMontgomeryMul16
  neonInvNttStage16 neonInvNttMontgomery16 bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (
  lane8 lane16 lane64 pack8x16 pack2x64 dup8x16 PolyVec128 readLE
  ext_lane16 lane16_pack8x16 lane16_dup8x16 lane16_polyVec128
  polyVec128_bytesToPoly16
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (
  simdAdd8h simdSub8h simdMul8h simdMla8h simdSqdmulh8h simdSshr8h simdTbl16b
  simdTrn1_4s simdTrn2_4s
  lane16_simdAdd8h lane16_simdSub8h lane16_simdMul8h lane16_simdSqdmulh8h lane16_simdSshr8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Arith (
  montZetaAt zetasTimesMontgomeryR_getD
  zetaTableAt zetaTableAt_eq_zetasTimesMontgomeryR montgomery_precomp_mul
  toInt_add_of_bounds toInt_sub_of_bounds neonBarrettReduce16_spec
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Ntt (
  butterflyStage butterflyStage_size butterflyStage_getD foldl_range_stepK
  simdMontMul8h lane16_simdMontMul8h
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt (
  PolyCanonical vecDotNtt_canonical simdBarrett8h lane16_simdBarrett8h simdBarrett8h_eq_mla
  invNttLayer2VecPair lane16_invNttLayer2VecPair
  invNttLayer4VecPair lane16_invNttLayer4VecPair
  neonPolyInvNttFromMontInv16 neonPolyInvNttFromMontInv16_spec polyInvNtt_canonical
)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (
  PolyBounded16 PolyRepresents PolyRepresentsMontInv
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  simdZip1_2d simdZip2_2d
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Rodata (zetaAtom)

/-! ## 1. Paired 128-Bit `ptsToU128` Slot Layout & 512-Byte `poly16Bytes` Bridges -/

/-- Little-endian byte serialization of `cnt` 32-byte vector pairs starting at pair `start`. -/
@[expose] def polyPairBytes (p : Poly16) : Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | i, n + 1 =>
    leBytes128 (PolyVec128 p ⟨(2 * i) % 32, Nat.mod_lt _ (by decide)⟩) ++
    leBytes128 (PolyVec128 p ⟨(2 * i + 1) % 32, Nat.mod_lt _ (by decide)⟩) ++
    polyPairBytes p (i + 1) n

/-- Canonical 512-byte little-endian `i16` serialization of `p : Poly16`. -/
@[expose] def poly16Bytes (p : Poly16) : List (BitVec 8) :=
  polyPairBytes p 0 16

/-- Separation-logic ownership of `cnt` 32-byte vector pairs (`2 * cnt` `ptsToU128` cells)
    at `[base + 32 * start, base + 32 * (start + cnt))`. -/
@[expose] def polyPairRange (base : BitVec 64) (dq : Dfrac) (p : Poly16) :
    Nat → Nat → SepProp
  | _, 0 => emp
  | i, n + 1 =>
    ptsToU128 (base + BitVec.ofNat 64 (32 * i)) dq
      (PolyVec128 p ⟨(2 * i) % 32, Nat.mod_lt _ (by decide)⟩) ∗
    ptsToU128 (base + BitVec.ofNat 64 (32 * i + 16)) dq
      (PolyVec128 p ⟨(2 * i + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
    polyPairRange base dq p (i + 1) n

/-- Full 32-vector (`512`-byte) `ptsToU128` ownership of `p : Poly16` at `base`. -/
@[expose] def polyVecSlots (base : BitVec 64) (dq : Dfrac) (p : Poly16) : SepProp :=
  polyPairRange base dq p 0 16

/-- Standard 16-iteration in-place loop memory invariant: pairs `[0, iter)` hold `pNew` and
    pairs `[iter, 16)` hold `pOld`. -/
@[expose] def loopPairInv (base : BitVec 64) (dq : Dfrac) (pOld pNew : Poly16)
    (iter : Nat) : SepProp :=
  polyPairRange base dq pNew 0 iter ∗ polyPairRange base dq pOld iter (16 - iter)

theorem polyPairBytes_length (p : Poly16) (i n : Nat) :
    (polyPairBytes p i n).length = 32 * n := by
  induction n generalizing i with
  | zero => simp [polyPairBytes]
  | succ k ih =>
    have h16 : ∀ v : BitVec 128, (leBytes128 v).length = 16 := fun _ => by simp [leBytes128]
    simp only [polyPairBytes, List.length_append, h16, ih (i + 1)]
    omega

@[simp] theorem poly16Bytes_length (p : Poly16) : (poly16Bytes p).length = 512 :=
  polyPairBytes_length p 0 16

theorem polyPairRange_split (base : BitVec 64) (dq : Dfrac) (p : Poly16)
    (i a b : Nat) :
    polyPairRange base dq p i (a + b) =
      (polyPairRange base dq p i a ∗ polyPairRange base dq p (i + a) b) := by
  induction a generalizing i with
  | zero =>
    simp [polyPairRange]
  | succ k ih =>
    have hadd : k + 1 + b = (k + b) + 1 := by omega
    have hi : i + (k + 1) = (i + 1) + k := by omega
    rw [hadd]
    dsimp only [polyPairRange]
    rw [ih (i + 1), hi, sepConj_assoc, sepConj_assoc]

theorem polyPairRange_snoc (base : BitVec 64) (dq : Dfrac) (p : Poly16) (iter : Nat) :
    (polyPairRange base dq p 0 iter ∗
      ptsToU128 (base + BitVec.ofNat 64 (32 * iter)) dq
        (PolyVec128 p ⟨(2 * iter) % 32, Nat.mod_lt _ (by decide)⟩) ∗
      ptsToU128 (base + BitVec.ofNat 64 (32 * iter + 16)) dq
        (PolyVec128 p ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩)) =
    polyPairRange base dq p 0 (iter + 1) := by
  rw [polyPairRange_split base dq p 0 iter 1]
  simp [polyPairRange]

theorem polyPairRange_uncons {base : BitVec 64} {dq : Dfrac} {p : Poly16}
    {iter : Nat} (h : iter < 16) :
    polyPairRange base dq p iter (16 - iter) =
      (ptsToU128 (base + BitVec.ofNat 64 (32 * iter)) dq
        (PolyVec128 p ⟨(2 * iter) % 32, Nat.mod_lt _ (by decide)⟩) ∗
      ptsToU128 (base + BitVec.ofNat 64 (32 * iter + 16)) dq
        (PolyVec128 p ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩) ∗
      polyPairRange base dq p (iter + 1) (15 - iter)) := by
  have h16 : 16 - iter = (15 - iter) + 1 := by omega
  rw [h16]
  rfl

@[simp] theorem loopPairInv_zero (base : BitVec 64) (dq : Dfrac) (pOld pNew : Poly16) :
    loopPairInv base dq pOld pNew 0 = polyVecSlots base dq pOld := by
  simp [loopPairInv, polyVecSlots, polyPairRange]

@[simp] theorem loopPairInv_sixteen (base : BitVec 64) (dq : Dfrac) (pOld pNew : Poly16) :
    loopPairInv base dq pOld pNew 16 = polyVecSlots base dq pNew := by
  simp [loopPairInv, polyVecSlots, polyPairRange]

theorem ptsTo_polyPairBytes_eq (base : BitVec 64) (dq : Dfrac) (p : Poly16)
    (i n : Nat) (hbnd : 32 * n ≤ 2 ^ 64) :
    ptsTo (base + BitVec.ofNat 64 (32 * i)) dq (polyPairBytes p i n) =
      polyPairRange base dq p i n := by
  induction n generalizing i with
  | zero => simp [polyPairBytes, polyPairRange]
  | succ k ih =>
    have h16 : ∀ v : BitVec 128, (leBytes128 v).length = 16 := fun _ => by simp [leBytes128]
    have hrest : (polyPairBytes p (i + 1) k).length = 32 * k := polyPairBytes_length p (i + 1) k
    dsimp only [polyPairBytes, polyPairRange, ptsToU128]
    rw [List.append_assoc,
        AtomSep.ptsTo_append (by rw [h16, List.length_append, h16, hrest]; omega), h16]
    have ha1 : (base + BitVec.ofNat 64 (32 * i)) + BitVec.ofNat 64 16 =
        base + BitVec.ofNat 64 (32 * i + 16) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [ha1, AtomSep.ptsTo_append (by rw [h16, hrest]; omega), h16]
    have ha2 : (base + BitVec.ofNat 64 (32 * i + 16)) + BitVec.ofNat 64 16 =
        base + BitVec.ofNat 64 (32 * (i + 1)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * i + 16 + 16 = 32 * (i + 1) by omega]
    rw [ha2, ih (i + 1) (by omega)]

theorem ptsTo_poly16Bytes_eq_polyVecSlots (base : BitVec 64) (dq : Dfrac) (p : Poly16) :
    ptsTo base dq (poly16Bytes p) = polyVecSlots base dq p := by
  have h := ptsTo_polyPairBytes_eq base dq p 0 16 (by decide)
  simpa [poly16Bytes, polyVecSlots] using h

private theorem list_getD_append_left {α : Type} (xs ys : List α) (k : Nat) (d : α)
    (hk : k < xs.length) : (xs ++ ys).getD k d = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

private theorem list_getD_append_right {α : Type} (xs ys : List α) (k : Nat) (d : α)
    (hk : xs.length ≤ k) : (xs ++ ys).getD k d = ys.getD (k - xs.length) d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_right hk]

private theorem getD_leBytes64 (w : BitVec 64) (b : Nat) (hb : b < 8) :
    (leBytes64 w).getD b 0#8 = w.extractLsb' (8 * b) 8 := by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | b <;> try omega
  all_goals simp [leBytes64]

private theorem getD_leBytes128 (v : BitVec 128) (b : Nat) (hb : b < 16) :
    (leBytes128 v).getD b 0#8 = v.extractLsb' (8 * b) 8 := by
  dsimp only [leBytes128]
  have hlen8 : (leBytes64 (v.extractLsb' 0 64)).length = 8 := by simp [leBytes64]
  by_cases h8 : b < 8
  · rw [list_getD_append_left _ _ _ _ (by omega), getD_leBytes64 _ b h8]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp [hk, show 8 * b + k < 64 by omega]
  · rw [list_getD_append_right _ _ _ _ (by omega), hlen8, getD_leBytes64 _ (b - 8) (by omega)]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    have hlt : 8 * (b - 8) + k < 64 := by omega
    have heq : 64 + (8 * (b - 8) + k) = 8 * b + k := by omega
    simp [hk, hlt, heq]

private theorem getD_polyPairBytes (p : Poly16) (i n k : Nat) (hk : k < 32 * n) :
    (polyPairBytes p i n).getD k 0#8 =
      let vIdx := (2 * i + k / 16) % 32
      let bIdx := k % 16
      (PolyVec128 p ⟨vIdx, Nat.mod_lt _ (by decide)⟩).extractLsb' (8 * bIdx) 8 := by
  induction n generalizing i k with
  | zero => omega
  | succ m ih =>
    have h16 : ∀ v : BitVec 128, (leBytes128 v).length = 16 := fun _ => by simp [leBytes128]
    dsimp only [polyPairBytes]
    rw [List.append_assoc]
    by_cases hk16 : k < 16
    · rw [list_getD_append_left _ _ _ _ (by rw [h16]; exact hk16), getD_leBytes128 _ k hk16]
      have hd : k / 16 = 0 := by omega
      have hm : k % 16 = k := by omega
      simp [hd, hm]
    · rw [list_getD_append_right _ _ _ _ (by rw [h16]; omega), h16]
      by_cases hk32 : k < 32
      · rw [list_getD_append_left _ _ _ _ (by rw [h16]; omega), getD_leBytes128 _ (k - 16) (by omega)]
        have hd : k / 16 = 1 := by omega
        have hm : k % 16 = k - 16 := by omega
        simp [hd, hm]
      · rw [list_getD_append_right _ _ _ _ (by rw [h16]; omega), h16,
            show k - 16 - 16 = k - 32 by omega, ih (i + 1) (k - 32) (by omega)]
        have hd : 2 * (i + 1) + (k - 32) / 16 = 2 * i + k / 16 := by omega
        have hm : (k - 32) % 16 = k % 16 := by omega
        simp [hd, hm]

private theorem halfword_reconstruct_polyVec128 (v : BitVec 128) (lane : Fin 8) :
    (v.extractLsb' (8 * (2 * lane.val)) 8).zeroExtend 16 |||
      ((v.extractLsb' (8 * (2 * lane.val + 1)) 8).zeroExtend 16 <<< 8) =
    lane16 v lane := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  by_cases hb8 : b < 8
  · have hmul : 8 * (2 * lane.val) + b = 16 * lane.val + b := by omega
    simp [lane16, hb, hb8, hmul]
  · have hge : ¬ (b < 8) := hb8
    have hlt8 : b - 8 < 8 := by omega
    have hmul : 8 * (2 * lane.val + 1) + (b - 8) = 16 * lane.val + b := by omega
    have hlo : (v.extractLsb' (8 * (2 * lane.val)) 8).getLsbD b = false :=
      BitVec.getLsbD_of_ge _ b (by omega)
    simp [lane16, hb, hge, hlt8, hmul, hlo]

theorem bytesToPoly16_poly16Bytes {p : Poly16} (hp : p.size = 256) :
    bytesToPoly16 (poly16Bytes p) = p := by
  have harr : ∀ (bs : List (BitVec 8)) (k : Nat), bs.toArray.getD k 0#8 = bs.getD k 0#8 := by
    intro bs k; by_cases h : k < bs.length <;> simp [Array.getD, List.getD_eq_getElem?_getD, h]
  apply Array.ext
  · simp [bytesToPoly16, hp]
  · intro idx h1 h2
    have hidx : idx < 256 := by omega
    simp only [bytesToPoly16, Array.getElem_ofFn, harr, poly16Bytes]
    rw [getD_polyPairBytes p 0 16 (2 * idx) (by omega),
        getD_polyPairBytes p 0 16 (2 * idx + 1) (by omega)]
    have hv0 : (2 * 0 + (2 * idx) / 16) % 32 = idx / 8 := by omega
    have hv1 : (2 * 0 + (2 * idx + 1) / 16) % 32 = idx / 8 := by omega
    have hb0 : (2 * idx) % 16 = 2 * (idx % 8) := by omega
    have hb1 : (2 * idx + 1) % 16 = 2 * (idx % 8) + 1 := by omega
    dsimp only
    simp only [hv0, hv1, hb0, hb1]
    have hrec := halfword_reconstruct_polyVec128
      (PolyVec128 p ⟨idx / 8, by omega⟩) ⟨idx % 8, by omega⟩
    dsimp only at hrec
    rw [hrec, lane16_polyVec128]
    have hsplit : 8 * (idx / 8) + idx % 8 = idx := by omega
    simp [hsplit, Array.getD, h2]

private theorem list_getElem_eq_getD8 {xs : List (BitVec 8)} {k : Nat} (hk : k < xs.length) :
    xs[k] = xs.getD k 0#8 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

theorem poly16Bytes_bytesToPoly16 {bs : List (BitVec 8)} (hbs : bs.length = 512) :
    poly16Bytes (bytesToPoly16 bs) = bs := by
  apply List.ext_getElem
  · rw [poly16Bytes_length, hbs]
  · intro k hk1 hk2
    have hk : k < 512 := by omega
    rw [list_getElem_eq_getD8 hk1, list_getElem_eq_getD8 hk2,
        poly16Bytes, getD_polyPairBytes _ 0 16 k (by omega)]
    dsimp only
    have hv : (2 * 0 + k / 16) % 32 = k / 16 := by omega
    simp only [hv]
    rw [polyVec128_bytesToPoly16 bs ⟨k / 16, by omega⟩]
    dsimp only
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    by_cases hm8 : k % 16 < 8
    · have hlt64 : 8 * (k % 16) + b < 64 := by omega
      simp only [hb, decide_true, Bool.true_and, hlt64, ↓reduceIte]
      rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.getLsbD_readLE _ _ 8 _ hlt64]
      have hdiv : 16 * (k / 16) + (8 * (k % 16) + b) / 8 = k := by omega
      have hmod : (8 * (k % 16) + b) % 8 = b := by omega
      simp [hlt64, hdiv, hmod]
    · have hge64 : ¬ (8 * (k % 16) + b < 64) := by omega
      have hsub : 8 * (k % 16) + b - 64 < 64 := by omega
      simp only [hb, decide_true, Bool.true_and, hge64, ↓reduceIte]
      rw [LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.getLsbD_readLE _ _ 8 _ hsub]
      have hdiv : 16 * (k / 16) + 8 + (8 * (k % 16) + b - 64) / 8 = k := by omega
      have hmod : (8 * (k % 16) + b - 64) % 8 = b := by omega
      simp [hsub, hdiv, hmod]

/-! ## 2. AdvSIMD `simdAdd8h` / `simdMontMul8h` / `tbl` Instruction Bridges -/

theorem simdAdd8h_comm (a b : BitVec 128) : simdAdd8h a b = simdAdd8h b a := by
  apply ext_lane16; intro i
  simp [BitVec.add_comm]

theorem simdMontMul8h_eq_vec_precomp (diff zVec : BitVec 128) :
    simdSub8h
      (simdSshr8h (simdSqdmulh8h diff zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h diff (simdMul8h zVec (dup8x16 62209#16))) (dup8x16 3329#16)) 1) =
    simdMontMul8h diff zVec := by
  apply ext_lane16; intro i
  simp [simdMontMul8h, neonMontgomeryMul16, neonMontgomeryReduce16, montgomery_precomp_mul]

theorem simdMontMul8h_precomp_zeta {k : Nat} {z zPre : BitVec 16} (v : BitVec 128)
    (hz : zetaTableAt k = z) (hp : z * 62209#16 = zPre) :
    simdSub8h
      (simdSshr8h (simdSqdmulh8h v (dup8x16 z)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 zPre)) (dup8x16 3329#16)) 1) =
    simdMontMul8h v (dup8x16 (zetaTableAt k)) := by
  subst hz; subst hp
  apply ext_lane16; intro i
  simp [simdMontMul8h, neonMontgomeryMul16, neonMontgomeryReduce16, montgomery_precomp_mul]

theorem simdMontMul8h_1441_precomp (v : BitVec 128) :
    simdSub8h
      (simdSshr8h (simdSqdmulh8h v (dup8x16 1441#16)) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h v (dup8x16 55457#16)) (dup8x16 3329#16)) 1) =
    simdMontMul8h v (dup8x16 1441#16) := by
  have hp : (1441#16 : BitVec 16) * 62209#16 = 55457#16 := by decide +kernel
  apply ext_lane16; intro i
  simp [simdMontMul8h, neonMontgomeryMul16, neonMontgomeryReduce16, montgomery_precomp_mul, hp]

private theorem bv16_add_sub_swap (v hi c : BitVec 16) : v + (c - hi) = v - (hi - c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub]
  omega

theorem simdNegMontMul8h_1441_add_right (vVec x : BitVec 128) :
    simdAdd8h vVec
      (simdSub8h
        (simdSshr8h (simdSqdmulh8h (simdMul8h x (dup8x16 55457#16)) (dup8x16 3329#16)) 1)
        (simdSshr8h (simdSqdmulh8h x (dup8x16 1441#16)) 1)) =
    simdSub8h vVec (simdMontMul8h x (dup8x16 1441#16)) := by
  have hp : (1441#16 : BitVec 16) * 62209#16 = 55457#16 := by decide +kernel
  apply ext_lane16; intro i
  simp only [lane16_simdAdd8h, lane16_simdSub8h, lane16_simdSshr8h, lane16_simdSqdmulh8h,
    lane16_simdMul8h, lane16_dup8x16, lane16_simdMontMul8h,
    neonMontgomeryMul16, neonMontgomeryReduce16, ← hp, ← montgomery_precomp_mul]
  exact bv16_add_sub_swap _ _ _

theorem simdNegMontMul8h_1441_add_left (vVec x : BitVec 128) :
    simdAdd8h
      (simdSub8h
        (simdSshr8h (simdSqdmulh8h (simdMul8h x (dup8x16 55457#16)) (dup8x16 3329#16)) 1)
        (simdSshr8h (simdSqdmulh8h x (dup8x16 1441#16)) 1))
      vVec =
    simdSub8h vVec (simdMontMul8h x (dup8x16 1441#16)) := by
  rw [simdAdd8h_comm]
  exact simdNegMontMul8h_1441_add_right vVec x

/-- Layer-1 (`len = 2`) 8-lane zeta vector constructed by `tbl` in `invert_ntt_montgomery`. -/
@[expose] def invLayer2ZVec (k : Nat) : BitVec 128 :=
  pack8x16 fun i =>
    if i.val / 2 = 0 then zetaTableAt k
    else if i.val / 2 = 1 then zetaTableAt (k - 2)
    else if i.val / 2 = 2 then zetaTableAt (k - 1)
    else zetaTableAt (k - 3)

/-- Layer-2 (`len = 4`) 8-lane zeta vector constructed by `tbl` in `invert_ntt_montgomery`. -/
@[expose] def invLayer4ZVec (k : Nat) : BitVec 128 :=
  pack8x16 fun i => if i.val < 4 then zetaTableAt k else zetaTableAt (k - 1)

private def invLayer2MontVec (k : Nat) : BitVec 128 :=
  pack8x16 fun i =>
    if i.val / 2 = 0 then montZetaAt k
    else if i.val / 2 = 1 then montZetaAt (k - 2)
    else if i.val / 2 = 2 then montZetaAt (k - 1)
    else montZetaAt (k - 3)

private def invLayer4MontVec (k : Nat) : BitVec 128 :=
  pack8x16 fun i => if i.val < 4 then montZetaAt k else montZetaAt (k - 1)

private theorem zetaTableAt_eq_montZetaAt {k : Nat} (hk : k < 128) :
    zetaTableAt k = montZetaAt k := by
  rw [zetaTableAt_eq_zetasTimesMontgomeryR hk, zetasTimesMontgomeryR_getD hk]

private def checkTblLayer2All : Bool :=
  (List.range 16).all fun iter =>
    decide (simdTbl16b ((word64OfBytesLE zetaAtom.bytes (248 - 8 * iter)).zeroExtend 128)
      0x01000100050405040302030207060706#128 = invLayer2MontVec (127 - 4 * iter))

private theorem checkTblLayer2All_true : checkTblLayer2All = true := by decide +kernel

theorem tbl_zetaAtom_layer2 {iter : Nat} (hiter : iter < 16) :
    simdTbl16b ((word64OfBytesLE zetaAtom.bytes (248 - 8 * iter)).zeroExtend 128)
      0x01000100050405040302030207060706#128 = invLayer2ZVec (127 - 4 * iter) := by
  rw [of_decide_eq_true ((List.all_eq_true.mp checkTblLayer2All_true) iter (List.mem_range.mpr hiter))]
  apply ext_lane16; intro i
  simp [invLayer2MontVec, invLayer2ZVec, zetaTableAt_eq_montZetaAt (show 127 - 4 * iter < 128 by omega),
    zetaTableAt_eq_montZetaAt (show 127 - 4 * iter - 1 < 128 by omega),
    zetaTableAt_eq_montZetaAt (show 127 - 4 * iter - 2 < 128 by omega),
    zetaTableAt_eq_montZetaAt (show 127 - 4 * iter - 3 < 128 by omega)]

private def checkTblLayer4All : Bool :=
  (List.range 16).all fun iter =>
    decide (simdTbl16b ((word32OfBytesLE zetaAtom.bytes (124 - 4 * iter)).zeroExtend 128)
      0x01000100010001000302030203020302#128 = invLayer4MontVec (63 - 2 * iter))

private theorem checkTblLayer4All_true : checkTblLayer4All = true := by decide +kernel

theorem tbl_zetaAtom_layer4 {iter : Nat} (hiter : iter < 16) :
    simdTbl16b ((word32OfBytesLE zetaAtom.bytes (124 - 4 * iter)).zeroExtend 128)
      0x01000100010001000302030203020302#128 = invLayer4ZVec (63 - 2 * iter) := by
  rw [of_decide_eq_true ((List.all_eq_true.mp checkTblLayer4All_true) iter (List.mem_range.mpr hiter))]
  apply ext_lane16; intro i
  simp [invLayer4MontVec, invLayer4ZVec, zetaTableAt_eq_montZetaAt (show 63 - 2 * iter < 128 by omega),
    zetaTableAt_eq_montZetaAt (show 63 - 2 * iter - 1 < 128 by omega)]

theorem invNttLayer2VecPair_eq_asm (vLo vHi : BitVec 128) (k : Nat) :
    let a := simdTrn1_4s vLo vHi
    let b := simdTrn2_4s vLo vHi
    let zVec := invLayer2ZVec k
    let a' := simdMla8h (simdAdd8h b a)
      (simdSshr8h (simdAdd8h (simdSqdmulh8h (simdAdd8h b a) (dup8x16 20159#16)) (dup8x16 1024#16)) 11)
      (dup8x16 0xf2ff#16)
    let b' := simdSub8h
      (simdSshr8h (simdSqdmulh8h (simdSub8h b a) zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h b a) (simdMul8h zVec (dup8x16 62209#16))) (dup8x16 3329#16)) 1)
    (simdTrn1_4s a' b', simdTrn2_4s a' b') = invNttLayer2VecPair vLo vHi k := by
  dsimp only [invNttLayer2VecPair, invLayer2ZVec]
  rw [simdBarrett8h_eq_mla, simdAdd8h_comm (simdTrn2_4s vLo vHi) (simdTrn1_4s vLo vHi),
      simdMontMul8h_eq_vec_precomp]

theorem invNttLayer4VecPair_eq_asm (vLo vHi : BitVec 128) (k : Nat) :
    let a := simdZip1_2d vLo vHi
    let b := simdZip2_2d vLo vHi
    let zVec := invLayer4ZVec k
    let a' := simdAdd8h b a
    let b' := simdSub8h
      (simdSshr8h (simdSqdmulh8h (simdSub8h b a) zVec) 1)
      (simdSshr8h (simdSqdmulh8h (simdMul8h (simdSub8h b a) (simdMul8h zVec (dup8x16 62209#16))) (dup8x16 3329#16)) 1)
    (simdZip1_2d a' b', simdZip2_2d a' b') = invNttLayer4VecPair vLo vHi k := by
  dsimp only [invNttLayer4VecPair, invLayer4ZVec, simdZip1_2d, simdZip2_2d]
  rw [simdAdd8h_comm, simdMontMul8h_eq_vec_precomp]

/-! ## 3. Pairwise `PolyVec128` Characterizations of `neonInvNttStage16` (`len = 2`, `len = 4`) -/

theorem neonInvNttStage16_eq_butterfly_pub (len kInit : Nat) (barrettFirst : Bool) (p : Poly16) :
    neonInvNttStage16 len kInit barrettFirst p =
      (butterflyStage len
        (fun blk a b =>
          let sum := a + b
          let a' := if barrettFirst then neonBarrettReduce16 sum else sum
          let b' := neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD (kInit - blk) 0#16)
          (a', b'))
        0#16 p,
       kInit - 256 / (2 * len)) := by
  unfold neonInvNttStage16 butterflyStage
  exact foldl_range_stepK (256 / (2 * len))
    (fun cur k blk =>
      let start := blk * 2 * len
      (List.range len).foldl
        (fun arr off =>
          let j := start + off
          let a := arr.getD j 0#16
          let b := arr.getD (j + len) 0#16
          let sum := a + b
          let a' := if barrettFirst then neonBarrettReduce16 sum else sum
          let b' := neonMontgomeryMul16 (b - a) (zetasTimesMontgomeryR.getD k 0#16)
          (arr.set! j a').set! (j + len) b')
        cur)
    (· - 1) (kInit - ·) kInit (Nat.sub_zero kInit) (fun b => Nat.sub_sub kInit b 1) p

theorem neonInvNttStage16_size {len kInit : Nat} {barrettFirst : Bool} {p : Poly16}
    (hp : p.size = 256) (hlen : 0 < len) (hdiv : 2 * len ∣ 256) :
    (neonInvNttStage16 len kInit barrettFirst p).1.size = 256 := by
  rw [neonInvNttStage16_eq_butterfly_pub]
  dsimp only
  exact butterflyStage_size _ 0#16 hp hlen hdiv

theorem polyVec128_neonInvNttStage16_len2 {p : Poly16} (hp : p.size = 256)
    {iter : Nat} (hiter : iter < 16) :
    let p1 := (neonInvNttStage16 2 127 true p).1
    let vLo := PolyVec128 p ⟨(2 * iter) % 32, Nat.mod_lt _ (by decide)⟩
    let vHi := PolyVec128 p ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩
    let out := invNttLayer2VecPair vLo vHi (127 - 4 * iter)
    PolyVec128 p1 ⟨(2 * iter) % 32, Nat.mod_lt _ (by decide)⟩ = out.1 ∧
    PolyVec128 p1 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩ = out.2 := by
  dsimp only
  have hf0 : (⟨(2 * iter) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * iter, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hf1 : (⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * iter + 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hf0, hf1]
  constructor <;> (apply ext_lane16; intro i)
  · rw [lane16_polyVec128, (lane16_invNttLayer2VecPair (by omega : 3 ≤ 127 - 4 * iter)
      (by omega : 127 - 4 * iter < 128) _ _ i).1, neonInvNttStage16_eq_butterfly_pub]
    dsimp only; rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hblk : (8 * (2 * iter) + i.val) / (2 * 2) = 4 * iter + i.val / 4 := by omega
    have hsub : 127 - (4 * iter + i.val / 4) = 127 - 4 * iter - i.val / 4 := by omega
    have hmod : (8 * (2 * iter) + i.val) % (2 * 2) = i.val % 4 := by omega
    simp only [hblk, hsub, hmod, lane16_polyVec128, ↓reduceIte]
    by_cases hc : i.val % 4 < 2
    · simp [hc, show 8 * (2 * iter) + i.val + 2 = 8 * (2 * iter) + (i.val + 2) by omega]
    · simp [hc, show 8 * (2 * iter) + i.val - 2 = 8 * (2 * iter) + (i.val - 2) by omega]
  · rw [lane16_polyVec128, (lane16_invNttLayer2VecPair (by omega : 3 ≤ 127 - 4 * iter)
      (by omega : 127 - 4 * iter < 128) _ _ i).2, neonInvNttStage16_eq_butterfly_pub]
    dsimp only; rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hblk : (8 * (2 * iter + 1) + i.val) / (2 * 2) = 4 * iter + 2 + i.val / 4 := by omega
    have hsub : 127 - (4 * iter + 2 + i.val / 4) = 127 - 4 * iter - (2 + i.val / 4) := by omega
    have hmod : (8 * (2 * iter + 1) + i.val) % (2 * 2) = i.val % 4 := by omega
    simp only [hblk, hsub, hmod, lane16_polyVec128, ↓reduceIte]
    by_cases hc : i.val % 4 < 2
    · simp [hc, show 8 * (2 * iter + 1) + i.val + 2 = 8 * (2 * iter + 1) + (i.val + 2) by omega]
    · simp [hc, show 8 * (2 * iter + 1) + i.val - 2 = 8 * (2 * iter + 1) + (i.val - 2) by omega]

theorem polyVec128_neonInvNttStage16_len4 {p : Poly16} (hp : p.size = 256)
    {iter : Nat} (hiter : iter < 16) :
    let p2 := (neonInvNttStage16 4 63 false p).1
    let vLo := PolyVec128 p ⟨(2 * iter) % 32, Nat.mod_lt _ (by decide)⟩
    let vHi := PolyVec128 p ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩
    let out := invNttLayer4VecPair vLo vHi (63 - 2 * iter)
    PolyVec128 p2 ⟨(2 * iter) % 32, Nat.mod_lt _ (by decide)⟩ = out.1 ∧
    PolyVec128 p2 ⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩ = out.2 := by
  dsimp only
  have hf0 : (⟨(2 * iter) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * iter, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  have hf1 : (⟨(2 * iter + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * iter + 1, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hf0, hf1]
  constructor <;> (apply ext_lane16; intro i)
  · rw [lane16_polyVec128, (lane16_invNttLayer4VecPair (by omega : 1 ≤ 63 - 2 * iter)
      (by omega : 63 - 2 * iter < 128) _ _ i).1, neonInvNttStage16_eq_butterfly_pub]
    dsimp only; rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hblk : (8 * (2 * iter) + i.val) / (2 * 4) = 2 * iter := by omega
    have hmod : (8 * (2 * iter) + i.val) % (2 * 4) = i.val := by omega
    simp only [hblk, hmod, lane16_polyVec128]
    by_cases hc : i.val < 4
    · simp [hc, show 8 * (2 * iter) + i.val + 4 = 8 * (2 * iter) + (i.val + 4) by omega]
    · simp [hc, show 8 * (2 * iter) + i.val - 4 = 8 * (2 * iter) + (i.val - 4) by omega]
  · rw [lane16_polyVec128, (lane16_invNttLayer4VecPair (by omega : 1 ≤ 63 - 2 * iter)
      (by omega : 63 - 2 * iter < 128) _ _ i).2, neonInvNttStage16_eq_butterfly_pub]
    dsimp only; rw [butterflyStage_getD _ 0#16 hp (by decide) (by decide) (by omega)]
    have hblk : (8 * (2 * iter + 1) + i.val) / (2 * 4) = 2 * iter + 1 := by omega
    have hsub : 63 - (2 * iter + 1) = 63 - 2 * iter - 1 := by omega
    have hmod : (8 * (2 * iter + 1) + i.val) % (2 * 4) = i.val := by omega
    simp only [hblk, hsub, hmod, lane16_polyVec128]
    by_cases hc : i.val < 4
    · simp [hc, show 8 * (2 * iter + 1) + i.val + 4 = 8 * (2 * iter + 1) + (i.val + 4) by omega]
    · simp [hc, show 8 * (2 * iter + 1) + i.val - 4 = 8 * (2 * iter + 1) + (i.val - 4) by omega]

/-! ## 4. Pure Post-Loop Polynomial Soundness (`uPostPoly16`, `vEncPostPoly16`, `wDecPostPoly16`) -/

/-- NEON `Mont1441 + e1 + Barrett` post-loop output polynomial (`u` in `enc` and `u'` in `dec`). -/
@[expose] def uPostPoly16 (inv e1 : Poly16) : Poly16 :=
  Array.ofFn (n := 256) fun ⟨i, _⟩ =>
    neonBarrettReduce16 (e1.getD i 0#16 + neonMontgomeryMul16 (inv.getD i 0#16) 1441#16)

/-- NEON `Mont1441 + e2 + mPoly + Barrett` post-loop output polynomial (`v` in `enc` and `v'` in `dec`). -/
@[expose] def vEncPostPoly16 (inv e2 mPoly : Poly16) : Poly16 :=
  Array.ofFn (n := 256) fun ⟨i, _⟩ =>
    neonBarrettReduce16
      ((mPoly.getD i 0#16 + e2.getD i 0#16) + neonMontgomeryMul16 (inv.getD i 0#16) 1441#16)

/-- NEON `v - Mont1441(s^T u) + Barrett` post-loop output polynomial (`w` in `dec`). -/
@[expose] def wDecPostPoly16 (vPoly inv : Poly16) : Poly16 :=
  Array.ofFn (n := 256) fun ⟨i, _⟩ =>
    neonBarrettReduce16 (vPoly.getD i 0#16 - neonMontgomeryMul16 (inv.getD i 0#16) 1441#16)

@[simp] theorem uPostPoly16_size (inv e1 : Poly16) : (uPostPoly16 inv e1).size = 256 := by
  simp [uPostPoly16]

@[simp] theorem vEncPostPoly16_size (inv e2 mPoly : Poly16) :
    (vEncPostPoly16 inv e2 mPoly).size = 256 := by
  simp [vEncPostPoly16]

@[simp] theorem wDecPostPoly16_size (vPoly inv : Poly16) :
    (wDecPostPoly16 vPoly inv).size = 256 := by
  simp [wDecPostPoly16]

theorem polyVec128_uPostPoly16 (inv e1 : Poly16) (vIdx : Fin 32) :
    PolyVec128 (uPostPoly16 inv e1) vIdx =
      simdBarrett8h
        (simdAdd8h (PolyVec128 e1 vIdx)
          (simdMontMul8h (PolyVec128 inv vIdx) (dup8x16 1441#16))) := by
  apply ext_lane16; intro lane
  have hlt : 8 * vIdx.val + lane.val < 256 := by omega
  simp [uPostPoly16, Array.getD, hlt]

theorem polyVec128_vEncPostPoly16 (inv e2 mPoly : Poly16) (vIdx : Fin 32) :
    PolyVec128 (vEncPostPoly16 inv e2 mPoly) vIdx =
      simdBarrett8h
        (simdAdd8h (simdAdd8h (PolyVec128 mPoly vIdx) (PolyVec128 e2 vIdx))
          (simdMontMul8h (PolyVec128 inv vIdx) (dup8x16 1441#16))) := by
  apply ext_lane16; intro lane
  have hlt : 8 * vIdx.val + lane.val < 256 := by omega
  simp [vEncPostPoly16, Array.getD, hlt]

theorem polyVec128_wDecPostPoly16 (vPoly inv : Poly16) (vIdx : Fin 32) :
    PolyVec128 (wDecPostPoly16 vPoly inv) vIdx =
      simdBarrett8h
        (simdSub8h (PolyVec128 vPoly vIdx)
          (simdMontMul8h (PolyVec128 inv vIdx) (dup8x16 1441#16))) := by
  apply ext_lane16; intro lane
  have hlt : 8 * vIdx.val + lane.val < 256 := by omega
  simp [wDecPostPoly16, Array.getD, hlt]

theorem uPostPoly16_spec {dot e1 : Poly16} {f e1Spec : Poly}
    (hbnd : PolyBounded16 8704 dot) (hrep : PolyRepresentsMontInv dot f) (hf : PolyCanonical f)
    (he1_b : PolyBounded16 2 e1) (he1_r : PolyRepresents e1 e1Spec) :
    let uOut := uPostPoly16 (neonInvNttMontgomery16 dot) e1
    PolyBounded16 1664 uOut ∧ PolyRepresents uOut (polyAdd (polyInvNtt f) e1Spec) := by
  obtain ⟨_, hm_b, hm_r⟩ := neonPolyInvNttFromMontInv16_spec hbnd hrep hf
  have hinv_sz : (neonInvNttMontgomery16 dot).size = 256 := by
    have h := hm_b.1; unfold neonPolyInvNttFromMontInv16 at h; simpa using h
  refine ⟨⟨by simp, fun i hi => ?_⟩, ⟨by simp, fun i hi => ?_⟩⟩
  · have hgd : (uPostPoly16 (neonInvNttMontgomery16 dot) e1).getD i 0#16 =
        neonBarrettReduce16 (e1.getD i 0#16 +
          neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16) := by
      simp [uPostPoly16, Array.getD, hi]
    rw [hgd]
    have hb := neonBarrettReduce16_spec (e1.getD i 0#16 +
      neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16)
    exact ⟨hb.1, hb.2.1⟩
  · have hgd : (uPostPoly16 (neonInvNttMontgomery16 dot) e1).getD i 0#16 =
        neonBarrettReduce16 (e1.getD i 0#16 +
          neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16) := by
      simp [uPostPoly16, Array.getD, hi]
    have hm_gd : (neonPolyInvNttFromMontInv16 dot).getD i 0#16 =
        neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16 := by
      simp [neonPolyInvNttFromMontInv16, Array.getD, hinv_sz, hi]
    have hb1 := he1_b.2 i hi
    have hbm := hm_b.2 i hi
    rw [hm_gd] at hbm
    have hsum_int : (e1.getD i 0#16 +
          neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16).toInt =
        (e1.getD i 0#16).toInt +
          (neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16).toInt :=
      toInt_add_of_bounds (by omega) (by omega)
    have hr1 := he1_r.2 i hi
    have hrm := hm_r.2 i hi
    rw [hm_gd] at hrm
    have hpadd : (polyAdd (polyInvNtt f) e1Spec).getD i 0 =
        ((polyInvNtt f).getD i 0 + e1Spec.getD i 0) % mlkemQ := by
      simp [polyAdd, Array.getD, hi]
    rw [hgd, (neonBarrettReduce16_spec _).2.2, hsum_int, hpadd]
    dsimp only [mlkemQ]
    rw [Int.add_emod, hr1, hrm, ← Int.add_emod]
    omega

theorem vEncPostPoly16_spec {dot e2 mPoly : Poly16} {f e2Spec mSpec : Poly}
    (hbnd : PolyBounded16 8704 dot) (hrep : PolyRepresentsMontInv dot f) (hf : PolyCanonical f)
    (he2_b : PolyBounded16 2 e2) (he2_r : PolyRepresents e2 e2Spec)
    (hm_b : PolyBounded16 1665 mPoly) (hm_r : PolyRepresents mPoly mSpec) :
    let vOut := vEncPostPoly16 (neonInvNttMontgomery16 dot) e2 mPoly
    PolyBounded16 1664 vOut ∧
    PolyRepresents vOut (polyAdd (polyAdd (polyInvNtt f) e2Spec) mSpec) := by
  obtain ⟨_, hinv_b, hinv_r⟩ := neonPolyInvNttFromMontInv16_spec hbnd hrep hf
  have hinv_sz : (neonInvNttMontgomery16 dot).size = 256 := by
    have h := hinv_b.1; unfold neonPolyInvNttFromMontInv16 at h; simpa using h
  refine ⟨⟨by simp, fun i hi => ?_⟩, ⟨by simp, fun i hi => ?_⟩⟩
  · have hgd : (vEncPostPoly16 (neonInvNttMontgomery16 dot) e2 mPoly).getD i 0#16 =
        neonBarrettReduce16 ((mPoly.getD i 0#16 + e2.getD i 0#16) +
          neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16) := by
      simp [vEncPostPoly16, Array.getD, hi]
    rw [hgd]
    have hb := neonBarrettReduce16_spec ((mPoly.getD i 0#16 + e2.getD i 0#16) +
      neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16)
    exact ⟨hb.1, hb.2.1⟩
  · have hgd : (vEncPostPoly16 (neonInvNttMontgomery16 dot) e2 mPoly).getD i 0#16 =
        neonBarrettReduce16 ((mPoly.getD i 0#16 + e2.getD i 0#16) +
          neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16) := by
      simp [vEncPostPoly16, Array.getD, hi]
    have hmgd : (neonPolyInvNttFromMontInv16 dot).getD i 0#16 =
        neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16 := by
      simp [neonPolyInvNttFromMontInv16, Array.getD, hinv_sz, hi]
    have hbe := he2_b.2 i hi
    have hbm := hm_b.2 i hi
    have hbi := hinv_b.2 i hi; rw [hmgd] at hbi
    have hs1 : (mPoly.getD i 0#16 + e2.getD i 0#16).toInt =
        (mPoly.getD i 0#16).toInt + (e2.getD i 0#16).toInt :=
      toInt_add_of_bounds (by omega) (by omega)
    have hs2 : ((mPoly.getD i 0#16 + e2.getD i 0#16) +
          neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16).toInt =
        (mPoly.getD i 0#16).toInt + (e2.getD i 0#16).toInt +
          (neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16).toInt := by
      rw [toInt_add_of_bounds (by rw [hs1]; omega) (by rw [hs1]; omega), hs1]
    have hre := he2_r.2 i hi
    have hrm := hm_r.2 i hi
    have hri := hinv_r.2 i hi; rw [hmgd] at hri
    have hp2 : (polyAdd (polyAdd (polyInvNtt f) e2Spec) mSpec).getD i 0 =
        (((polyInvNtt f).getD i 0 + e2Spec.getD i 0) % mlkemQ + mSpec.getD i 0) % mlkemQ := by
      simp [polyAdd, Array.getD, hi]
    rw [hgd, (neonBarrettReduce16_spec _).2.2, hs2, hp2]
    dsimp only [mlkemQ]
    have heq_mod :
        ((mPoly.getD i 0#16).toInt + (e2.getD i 0#16).toInt +
          (neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16).toInt) % 3329 =
        (((mSpec.getD i 0 : Int) % 3329 + (e2Spec.getD i 0 : Int) % 3329) % 3329 +
          ((polyInvNtt f).getD i 0 : Int) % 3329) % 3329 := by
      rw [Int.add_emod, Int.add_emod (mPoly.getD i 0#16).toInt, hrm, hre, hri]
    rw [heq_mod]
    omega

theorem wDecPostPoly16_spec {vPoly dot : Poly16} {vSpec f : Poly}
    (hbnd : PolyBounded16 8704 dot) (hrep : PolyRepresentsMontInv dot f) (hf : PolyCanonical f)
    (hv_b : PolyBounded16 3328 vPoly) (hv_r : PolyRepresents vPoly vSpec) :
    let wOut := wDecPostPoly16 vPoly (neonInvNttMontgomery16 dot)
    PolyBounded16 1664 wOut ∧
    PolyRepresents wOut (polySub vSpec (polyInvNtt f)) := by
  obtain ⟨_, hinv_b, hinv_r⟩ := neonPolyInvNttFromMontInv16_spec hbnd hrep hf
  have hinv_sz : (neonInvNttMontgomery16 dot).size = 256 := by
    have h := hinv_b.1; unfold neonPolyInvNttFromMontInv16 at h; simpa using h
  refine ⟨⟨by simp, fun i hi => ?_⟩, ⟨by simp, fun i hi => ?_⟩⟩
  · have hgd : (wDecPostPoly16 vPoly (neonInvNttMontgomery16 dot)).getD i 0#16 =
        neonBarrettReduce16 (vPoly.getD i 0#16 -
          neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16) := by
      simp [wDecPostPoly16, Array.getD, hi]
    rw [hgd]
    have hb := neonBarrettReduce16_spec (vPoly.getD i 0#16 -
      neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16)
    exact ⟨hb.1, hb.2.1⟩
  · have hgd : (wDecPostPoly16 vPoly (neonInvNttMontgomery16 dot)).getD i 0#16 =
        neonBarrettReduce16 (vPoly.getD i 0#16 -
          neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16) := by
      simp [wDecPostPoly16, Array.getD, hi]
    have hmgd : (neonPolyInvNttFromMontInv16 dot).getD i 0#16 =
        neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16 := by
      simp [neonPolyInvNttFromMontInv16, Array.getD, hinv_sz, hi]
    have hbv := hv_b.2 i hi
    have hbi := hinv_b.2 i hi; rw [hmgd] at hbi
    have hsub_int : (vPoly.getD i 0#16 -
          neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16).toInt =
        (vPoly.getD i 0#16).toInt -
          (neonMontgomeryMul16 ((neonInvNttMontgomery16 dot).getD i 0#16) 1441#16).toInt :=
      toInt_sub_of_bounds (by omega) (by omega)
    have hrv := hv_r.2 i hi
    have hri := hinv_r.2 i hi; rw [hmgd] at hri
    have hpsub : (polySub vSpec (polyInvNtt f)).getD i 0 =
        (vSpec.getD i 0 + mlkemQ - ((polyInvNtt f).getD i 0 % mlkemQ)) % mlkemQ := by
      simp [polySub, Array.getD, hi]
    rw [hgd, (neonBarrettReduce16_spec _).2.2, hsub_int, hpsub]
    dsimp only [mlkemQ]
    rw [Int.sub_emod, hrv, hri]
    omega

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase
