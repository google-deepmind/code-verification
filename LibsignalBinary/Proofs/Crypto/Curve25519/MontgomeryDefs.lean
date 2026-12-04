/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base
public import LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs

/-!
# Montgomery Kummer-Line & `x25519-dalek` Layouts, Placement, & `AbiSpec`s (`MontgomeryDefs`)

Defines the 80-byte radix-51 projective Kummer-line point layout (`MontProj51`), `.rodata` constant
extraction helpers, static placement invariants (`MontgomeryPlacement`), persistent loaded context
(`MontgomeryLoadedCtx`), and `AbiSpec` contracts for all 10 `curve25519-dalek::montgomery` and
`x25519-dalek` `CodeAtom`s in `LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs

open Carbon (
  SepProp SepPersistent Dfrac AbiSpec Entails
  ptsTo ptsToUninit ptsToU64 emp sepConj sepExists
  sepConj_mono sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
  pers_dup
)
open Carbon.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_noRelocs dataAtomRealizesSlice dataAtomRealizesSlice_bounds
)
open VerifiedLibraries.Common (
  p25519 modPowLoop modPow fpAdd fpSub fpNeg fpMul fpSq fpPow fpInv
  EdPoint edBasepoint edSmul recoverXEven
  clampScalarBytes clampScalar leBytesToNat natToLeBytes
)
open LibsignalBinary.Proofs.Crypto.Curve25519.Field51Base (
  Fe51 mask51 fe51Bytes length_fe51Bytes fe51PtsTo ptsTo_fe51Bytes_eq
  fe51ToFp Fe51Tight Fe51Wide
  fe51One fe51One_tight fe51ToFp_one
)
open LibsignalBinary.Proofs.Crypto.Curve25519.EdwardsDefs (edToMontU optEd51PtsTo)
open LibsignalBinary.Generated.Crypto (
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom
  rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom
  rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom
  rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom
  rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
  rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom
  rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom
  rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom
  rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom
  rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom
  rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom
  rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom
  rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom
  lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom
  lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom
  cst16_off880Atom
)

/-! ## 1. Upstream `Field51` Exponent Helpers & `AbiSpec` Contracts (`rfl`-Compatible) -/

/-- Iterate `fpSq` `k` times (`x^(2^k) mod p25519`), matching `Field51MulPow.iterFpSq`. -/
@[expose] def iterFpSq : Nat → Nat → Nat
  | 0, x => x % p25519
  | k + 1, x => iterFpSq k (fpSq x)

private theorem modPowLoop_eq (fuel : Nat) :
    ∀ (base exp m acc : Nat), exp < 2 ^ fuel →
      modPowLoop fuel base exp m acc = (acc * base ^ exp) % m := by
  induction fuel with
  | zero =>
    intro base exp m acc hexp
    have h0 : exp = 0 := by omega
    subst h0; simp [modPowLoop]
  | succ fuel ih =>
    intro base exp m acc hexp
    unfold modPowLoop
    by_cases h0 : exp = 0
    · subst h0; simp
    · have hne : (exp == 0) = false := Bool.eq_false_iff.mpr (fun heq => h0 (beq_iff_eq.mp heq))
      have hdiv : exp / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hexp; omega
      rw [hne]; simp only [Bool.false_eq_true, ↓reduceIte]
      have hsq : ((base * base) % m) ^ (exp / 2) % m = base ^ (2 * (exp / 2)) % m := by
        rw [← Nat.pow_mod, ← Nat.pow_two, ← Nat.pow_mul]
      rcases Nat.mod_two_eq_zero_or_one exp with heven | hodd
      · have hmod : (exp % 2 == 1) = false := by rw [heven]; rfl
        rw [hmod]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [ih _ _ _ _ hdiv, Nat.mul_mod, hsq, show 2 * (exp / 2) = exp by omega, ← Nat.mul_mod]
      · have hmod : (exp % 2 == 1) = true := by rw [hodd]; rfl
        rw [hmod]; simp only [↓reduceIte]
        rw [ih _ _ _ _ hdiv, Nat.mul_mod ((acc * base) % m), Nat.mod_mod, hsq, ← Nat.mul_mod,
            Nat.mul_assoc acc, ← Nat.pow_succ', show (2 * (exp / 2)).succ = exp by omega]

theorem fpPow_eq_pow_mod (a e : Nat) (he : e < 2 ^ 256) :
    fpPow a e = a ^ e % p25519 := by
  unfold fpPow modPow
  rw [modPowLoop_eq 256 (a % p25519) e p25519 1 he, Nat.one_mul, ← Nat.pow_mod a e p25519]

theorem iterFpSq_eq_pow_mod (k : Nat) :
    ∀ x : Nat, iterFpSq k x = x ^ (2 ^ k) % p25519 := by
  induction k with
  | zero => intro x; simp [iterFpSq]
  | succ k ih =>
    intro x
    unfold iterFpSq fpSq fpMul
    rw [ih, ← Nat.pow_mod (x % p25519 * (x % p25519)), ← Nat.pow_two, ← Nat.pow_mul,
        ← Nat.pow_mod, show 2 * 2 ^ k = 2 ^ (k + 1) by rw [Nat.pow_succ, Nat.mul_comm]]

theorem fpMul_fpPow_add {x a b : Nat} (hab : a + b < 2 ^ 256) :
    fpMul (fpPow x a) (fpPow x b) = fpPow x (a + b) := by
  have ha : a < 2 ^ 256 := by omega
  have hb : b < 2 ^ 256 := by omega
  rw [fpPow_eq_pow_mod x a ha, fpPow_eq_pow_mod x b hb, fpPow_eq_pow_mod x (a + b) hab]
  unfold fpMul
  rw [Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_add]

theorem iterFpSq_fpPow {x e k : Nat} (hk : e * 2 ^ k < 2 ^ 256) :
    iterFpSq k (fpPow x e) = fpPow x (e * 2 ^ k) := by
  have he : e < 2 ^ 256 := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    exact Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right e hpos) hk
  rw [iterFpSq_eq_pow_mod, fpPow_eq_pow_mod x e he, fpPow_eq_pow_mod x (e * 2 ^ k) hk,
      ← Nat.pow_mod, ← Nat.pow_mul]

/-- Fermat inversion identity $(x^{2^{250} - 1})^{2^5} \cdot x^{11} \equiv x^{p - 2} \pmod p$. -/
theorem fpInv_of_pow22501 (x : Nat) :
    fpMul (iterFpSq 5 (fpPow x (2 ^ 250 - 1))) (fpPow x 11) = fpInv x := by
  rw [iterFpSq_fpPow (by decide), fpMul_fpPow_add (by decide)]
  unfold fpInv p25519
  rfl

/-- AAPCS64 `x8`-sret contract for `<&FieldElement51 as Mul>::mul(out_x8, a_x0, b_x1)`
    (definitionally equal to `Field51MulPow.fe51MulSpec`). -/
@[expose] def fe51MulSpec (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = ptrA ∧
      rb.x1 = ptrB ∧
      Fe51Wide a ∧
      Fe51Wide b ∧
      outPtr.toNat + 40 ≤ 2 ^ 64 ∧
      ptrA.toNat + 40 ≤ 2 ^ 64 ∧
      ptrB.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 40 ∗
    ptsTo ptrA dqA (fe51Bytes a) ∗
    ptsTo ptrB dqB (fe51Bytes b)
  post := fun _ _ =>
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = fpMul (fe51ToFp a) (fe51ToFp b)⌝ ∗
      ptsTo outPtr .full (fe51Bytes out)) ∗
    ptsTo ptrA dqA (fe51Bytes a) ∗
    ptsTo ptrB dqB (fe51Bytes b)

theorem fe51MulSpec_frameX16 (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) :
    (fe51MulSpec outPtr ptrA ptrB dqA dqB a b).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem fe51MulSpec_frameX30 (outPtr ptrA ptrB : BitVec 64) (dqA dqB : Dfrac) (a b : Fe51) :
    (fe51MulSpec outPtr ptrA ptrB dqA dqB a b).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `FieldElement51::pow2k(out_x8, in_x0, k_w1)`
    (definitionally equal to `Field51Pow.fe51Pow2kSpec`). -/
@[expose] def fe51Pow2kSpec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = inPtr ∧
      rb.x1.truncate 32 = BitVec.ofNat 32 k ∧
      0 < k ∧
      k < 2 ^ 32 ∧
      Fe51Wide fe ∧
      outPtr.toNat + 40 ≤ 2 ^ 64 ∧
      inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 40 ∗
    ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    (sepExists fun out : Fe51 =>
      ⌜Fe51Tight out ∧ fe51ToFp out = iterFpSq k (fe51ToFp fe)⌝ ∗
      ptsTo outPtr .full (fe51Bytes out)) ∗
    ptsTo inPtr dqIn (fe51Bytes fe)

theorem fe51Pow2kSpec_frameX16 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    (fe51Pow2kSpec outPtr inPtr dqIn fe k).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem fe51Pow2kSpec_frameX30 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) (k : Nat) :
    (fe51Pow2kSpec outPtr inPtr dqIn fe k).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `FieldElement51::pow22501(out_x0, in_x1)`
    (definitionally equal to `Field51Pow.fe51Pow22501Spec`). -/
@[expose] def fe51Pow22501Spec (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) : AbiSpec where
  stackNeed := 1040
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧
      rb.x1 = inPtr ∧
      Fe51Wide fe ∧
      outPtr.toNat + 80 ≤ 2 ^ 64 ∧
      inPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 80 ∗
    ptsTo inPtr dqIn (fe51Bytes fe)
  post := fun _ _ =>
    (sepExists fun t19 : Fe51 => sepExists fun t3 : Fe51 =>
      ⌜Fe51Tight t19 ∧
        Fe51Tight t3 ∧
        fe51ToFp t19 = fpPow (fe51ToFp fe) (2 ^ 250 - 1) ∧
        fe51ToFp t3 = fpPow (fe51ToFp fe) 11⌝ ∗
      ptsTo outPtr .full (fe51Bytes t19) ∗
      ptsTo (outPtr + 40#64) .full (fe51Bytes t3)) ∗
    ptsTo inPtr dqIn (fe51Bytes fe)

theorem fe51Pow22501Spec_frameX16 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
    (fe51Pow22501Spec outPtr inPtr dqIn fe).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem fe51Pow22501Spec_frameX30 (outPtr inPtr : BitVec 64) (dqIn : Dfrac) (fe : Fe51) :
    (fe51Pow22501Spec outPtr inPtr dqIn fe).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ## 2. Pure RFC 7748 Kummer-Line Operations & `MontProj51` Layout (`80`B `(U, W)`) -/

/-- Montgomery curve constant $a_{24} = (486662 - 2) / 4 = 121665$ (`CryptoGames.RFC7748.a24`). -/
abbrev a24 : Nat := 121665

/-- Decode a 32-byte little-endian Montgomery $u$-coordinate (`CryptoGames.RFC7748.decodeU255`). -/
@[expose] def decodeU255 (bs : List (BitVec 8)) : Nat :=
  leBytesToNat (bs.take 32) % (2 ^ 255)

/-- Combined differential-addition and point-doubling step on `(U, W)` pairs, structurally
    isomorphic to `CryptoGames.RFC7748.montDiffAddAndDouble`. -/
@[expose] def montDiffAddAndDoublePure (u1 : Nat) (P Q : Nat × Nat) :
    (Nat × Nat) × (Nat × Nat) :=
  let A := fpAdd P.1 P.2
  let AA := fpSq A
  let B := fpSub P.1 P.2
  let BB := fpSq B
  let E := fpSub AA BB
  let C := fpAdd Q.1 Q.2
  let D := fpSub Q.1 Q.2
  let DA := fpMul D A
  let CB := fpMul C B
  let U2 := fpMul AA BB
  let W2 := fpMul E (fpAdd AA (fpMul a24 E))
  let U3 := fpSq (fpAdd DA CB)
  let W3 := fpMul u1 (fpSq (fpSub DA CB))
  ((U2, W2), (U3, W3))

/-- 255-bit big-endian Montgomery ladder loop (`CryptoGames.RFC7748.montLadderLoop`). -/
@[expose] def montLadderLoopPure : Nat → Nat → Nat → (Nat × Nat) → (Nat × Nat) → (Nat × Nat)
  | 0, _, _, x0, _ => x0
  | fuel + 1, k, u1, x0, x1 =>
    let bit := (k / (2 ^ fuel)) % 2
    let (p0, p1) := if bit == 1 then (x1, x0) else (x0, x1)
    let (q0, q1) := montDiffAddAndDoublePure u1 p0 p1
    let (x0', x1') := if bit == 1 then (q1, q0) else (q0, q1)
    montLadderLoopPure fuel k u1 x0' x1'

/-- Pure integer-to-field RFC 7748 Montgomery ladder (`CryptoGames.RFC7748.x25519Ladder`). -/
@[expose] def x25519LadderPure (k u : Nat) : Nat :=
  let u1 := u % p25519
  let res := montLadderLoopPure 255 k u1 (1, 0) (u1, 1)
  fpMul res.1 (fpInv res.2)

/-- RFC 7748 §5 `X25519(k, u)` (`CryptoGames.RFC7748.x25519`). -/
@[expose] def x25519Pure (scalar uBytes : List (BitVec 8)) : List (BitVec 8) :=
  natToLeBytes 32 (x25519LadderPure (clampScalar scalar) (decodeU255 uBytes))

/-- Birational lift from Montgomery $u$-bytes + sign bit to `Option EdPoint`
    (definitionally equal to `X25519Ref.montToEdwards`). -/
@[expose] def montToEdwardsPure (bs : List (BitVec 8)) (sign : Nat) : Option EdPoint :=
  let u := decodeU255 bs % p25519
  if u == p25519 - 1 then none
  else
    let y := fpMul (fpSub u 1) (fpInv (fpAdd u 1))
    match recoverXEven y with
    | none => none
    | some xEven =>
      let x := if sign % 2 == 1 then fpNeg xEven else xEven
      some ⟨x, y⟩

/-- Concrete 80-byte `montgomery::ProjectivePoint` layout: `(U : Fe51, W : Fe51)`. -/
structure MontProj51 where
  u : Fe51
  w : Fe51
  deriving DecidableEq, Repr

@[expose] def montProj51Bytes (pt : MontProj51) : List (BitVec 8) :=
  fe51Bytes pt.u ++ fe51Bytes pt.w

@[simp] theorem length_montProj51Bytes (pt : MontProj51) : (montProj51Bytes pt).length = 80 := by
  simp [montProj51Bytes, length_fe51Bytes]

@[expose] def MontProj51Tight (pt : MontProj51) : Prop :=
  Fe51Tight pt.u ∧ Fe51Tight pt.w

@[expose] def MontProj51Wide (pt : MontProj51) : Prop :=
  Fe51Wide pt.u ∧ Fe51Wide pt.w

theorem MontProj51Tight.toWide {pt : MontProj51} (h : MontProj51Tight pt) : MontProj51Wide pt :=
  ⟨h.1.toWide, h.2.toWide⟩

@[expose] def montProj51ToPure (pt : MontProj51) : Nat × Nat :=
  (fe51ToFp pt.u, fe51ToFp pt.w)

@[expose] def MontProj51Valid (pt : MontProj51) (P : Nat × Nat) : Prop :=
  MontProj51Tight pt ∧ montProj51ToPure pt = P

theorem ptsTo_montProj51Bytes_split (p : BitVec 64) (dq : Dfrac) (pt : MontProj51) :
    ptsTo p dq (montProj51Bytes pt) =
      (ptsTo p dq (fe51Bytes pt.u) ∗ ptsTo (p + 40#64) dq (fe51Bytes pt.w)) := by
  dsimp only [montProj51Bytes]
  rw [Carbon.ptsTo_append (by simp)]
  simp only [length_fe51Bytes]

/-- Constant `-1 mod p25519` stored in `lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom`. -/
@[expose] def fe51MinusOne : Fe51 :=
  ⟨0x0007_ffff_ffff_ffec#64, mask51, mask51, mask51, mask51⟩

theorem fe51MinusOne_tight : Fe51Tight fe51MinusOne := by
  unfold Fe51Tight fe51MinusOne mask51; decide

theorem fe51ToFp_minusOne : fe51ToFp fe51MinusOne = p25519 - 1 := by
  unfold fe51ToFp fe51MinusOne Field51Base.fe51Val mask51 p25519; decide +kernel

/-- Constant `(A + 2) / 4 = 121666 = a24 + 1` stored in `lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom`. -/
@[expose] def fe51A24Plus1 : Fe51 :=
  ⟨0x1db42#64, 0#64, 0#64, 0#64, 0#64⟩

theorem fe51A24Plus1_tight : Fe51Tight fe51A24Plus1 := by
  unfold Fe51Tight fe51A24Plus1; decide

theorem fe51ToFp_a24Plus1 : fe51ToFp fe51A24Plus1 = 121666 := by
  unfold fe51ToFp fe51A24Plus1 Field51Base.fe51Val p25519; decide +kernel

/-- Extract persistent `ptsTo`, alignment, and 48-bit address bounds from a relocation-free
`RODataAtomLoaded`. -/
theorem roDataAtomLoaded_ptsTo_bounds {atom : ObjDataAtom} {pl : LinkPlacement}
    (hnorel : atom.relocs = [] := by rfl)
    (hlen : atom.bytes.length = atom.size := by decide) :
    RODataAtomLoaded atom pl ⊢
      ⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  refine Entails.trans (Entails.of_eq (pers_dup (RODataAtomLoaded atom pl))) ?_
  refine sepConj_mono ?_ (roDataAtomLoaded_noRelocs (hnorel := hnorel) (hlen := hlen))
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hreal
  have hb := dataAtomRealizesSlice_bounds hreal
  exact Entails.trans (by sep_cancel : ptsTo (pl.atomAddr atom.id) .discarded slice ⊢ emp)
    (by simpa using pure_sepConj_intro_left hb.2 (Entails.rfl (P := emp)))

theorem roData_fe51One (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id).toNat % 8 = 0 ∧
        (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.id) .discarded
        (fe51Bytes fe51One) := by
  have hb : lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.bytes = fe51Bytes fe51One := by decide
  have hal : Nat.max lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.align 1 = 8 := rfl
  have hsz : lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom.size = 40 := rfl
  rw [← hb, ← hal, ← hsz]
  exact roDataAtomLoaded_ptsTo_bounds

theorem roData_fe51MinusOne (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id).toNat % 8 = 0 ∧
        (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.id) .discarded
        (fe51Bytes fe51MinusOne) := by
  have hb : lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.bytes = fe51Bytes fe51MinusOne := by decide
  have hal : Nat.max lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.align 1 = 8 := rfl
  have hsz : lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom.size = 40 := rfl
  rw [← hb, ← hal, ← hsz]
  exact roDataAtomLoaded_ptsTo_bounds

theorem roData_fe51A24Plus1 (pl : LinkPlacement) :
    RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl ⊢
      ⌜(pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id).toNat % 8 = 0 ∧
        (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id).toNat + 40 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.id) .discarded
        (fe51Bytes fe51A24Plus1) := by
  have hb : lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.bytes = fe51Bytes fe51A24Plus1 := by decide
  have hal : Nat.max lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.align 1 = 8 := rfl
  have hsz : lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom.size = 40 := rfl
  rw [← hb, ← hal, ← hsz]
  exact roDataAtomLoaded_ptsTo_bounds

theorem roData_cst16_off880 (pl : LinkPlacement) :
    RODataAtomLoaded cst16_off880Atom pl ⊢
      ⌜(pl.atomAddr cst16_off880Atom.id).toNat % 16 = 0 ∧
        (pl.atomAddr cst16_off880Atom.id).toNat + 16 ≤ 2 ^ 48⌝ ∗
      ptsTo (pl.atomAddr cst16_off880Atom.id) .discarded
        (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 256#64) := by
  have hb : cst16_off880Atom.bytes = Arm64.leBytes64 0#64 ++ Arm64.leBytes64 256#64 := by decide
  rw [← hb]
  exact roDataAtomLoaded_ptsTo_bounds

/-! ## 3. Exported Symbol Names, Placement Invariants, and Loaded Context -/

@[expose] def montgomeryZeroizeSym : String :=
  "_RNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroize"

@[expose] def montProjectiveAsAffineSym : String :=
  "_RNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affine"

@[expose] def montDiffAddAndDoubleSym : String :=
  "_RNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_double"

@[expose] def montgomeryMulSym : String :=
  "_RNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mul"

@[expose] def montgomeryMulClampedSym : String :=
  "_RNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clamped"

@[expose] def montgomeryToEdwardsSym : String :=
  "_RNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwards"

@[expose] def x25519DiffieHellmanSym : String :=
  "_RNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellman"

@[expose] def x25519SharedSecretDropSym : String :=
  "_RNvXse_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12SharedSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop"

@[expose] def x25519StaticSecretDropSym : String :=
  "_RNvXsa_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4drop"

@[expose] def x25519PublicKeyFromStaticSym : String :=
  "_RNvXs8_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_12StaticSecretE4from"

@[expose] def edwardsDecompressSym : String :=
  "_RNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompress"

@[expose] def edwardsMulBaseClampedSym : String :=
  "_RNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clamped"

@[expose] def edwardsToMontgomerySym : String :=
  "_RNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomery"

@[expose] def asAffineCallOffsets : List Nat := [0x28, 0x5c, 0x6c, 0x7c]

@[expose] def diffAddAndDoubleCallOffsets : List Nat :=
  [0x16c, 0x17c, 0x200, 0x210, 0x2b8, 0x2c8, 0x2dc, 0x2ec, 0x328, 0x338]

@[expose] def montgomeryMulCallOffsets : List Nat := [0x100, 0x204, 0x224, 0x244, 0x29c]

@[expose] def montgomeryToEdwardsCallOffsets : List Nat :=
  [0x198, 0x1a4, 0x230, 0x268, 0x278, 0x288, 0x408]

@[expose] def publicKeyFromSecretCallOffsets : List Nat := [0x24, 0x30]

/-- Static symbol-to-atom and veneer-absence placement conditions for Montgomery & `x25519-dalek`. -/
structure MontgomeryPlacement (pl : LinkPlacement) : Prop where
  sym_mont_zeroize :
    pl.symAddr montgomeryZeroizeSym =
      pl.atomAddr rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id := by
    decide
  sym_as_affine :
    pl.symAddr montProjectiveAsAffineSym =
      pl.atomAddr rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id := by
    decide
  sym_diff_add_double :
    pl.symAddr montDiffAddAndDoubleSym =
      pl.atomAddr rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id := by
    decide
  sym_mont_mul :
    pl.symAddr montgomeryMulSym =
      pl.atomAddr rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id := by
    decide
  sym_mont_mul_clamped :
    pl.symAddr montgomeryMulClampedSym =
      pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id := by
    decide
  sym_mont_to_edwards :
    pl.symAddr montgomeryToEdwardsSym =
      pl.atomAddr rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id := by
    decide
  sym_x25519_dh :
    pl.symAddr x25519DiffieHellmanSym =
      pl.atomAddr rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom.id := by
    decide
  sym_x25519_shared_drop :
    pl.symAddr x25519SharedSecretDropSym =
      pl.atomAddr rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id := by
    decide
  sym_x25519_static_drop :
    pl.symAddr x25519StaticSecretDropSym =
      pl.atomAddr rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom.id := by
    decide
  sym_x25519_pk_from_static :
    pl.symAddr x25519PublicKeyFromStaticSym =
      pl.atomAddr rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom.id := by
    decide
  sym_ed_decompress :
    pl.symAddr edwardsDecompressSym =
      pl.atomAddr rNvMs2_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_18CompressedEdwardsY10decompressAtom.id := by
    decide
  sym_ed_mul_base_clamped :
    pl.symAddr edwardsMulBaseClampedSym =
      pl.atomAddr rNvMss_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint16mul_base_clampedAtom.id := by
    decide
  sym_ed_to_montgomery :
    pl.symAddr edwardsToMontgomerySym =
      pl.atomAddr rNvMsg_NtCsk1SDsd9Puwl_16curve25519_dalek7edwardsNtB5_12EdwardsPoint13to_montgomeryAtom.id := by
    decide
  ven_as_affine :
    ∀ off ∈ asAffineCallOffsets,
      pl.veneerAt rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom.id off = none := by
    decide
  ven_diff_add_double :
    ∀ off ∈ diffAddAndDoubleCallOffsets,
      pl.veneerAt rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom.id off = none := by
    decide
  ven_mont_mul :
    ∀ off ∈ montgomeryMulCallOffsets,
      pl.veneerAt rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom.id off = none := by
    decide
  ven_mont_mul_clamped :
    pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom.id 0x34 = none := by
    decide
  ven_mont_to_edwards :
    ∀ off ∈ montgomeryToEdwardsCallOffsets,
      pl.veneerAt rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom.id off = none := by
    decide
  ven_x25519_dh :
    pl.veneerAt rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom.id 0x24 = none := by
    decide
  ven_x25519_pk_zeroize :
    pl.veneerAt rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom.id 0x0 = none := by
    decide
  ven_x25519_pk_from_secret :
    ∀ off ∈ publicKeyFromSecretCallOffsets,
      pl.veneerAt rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom.id off = none := by
    decide

/-- Persistent loaded `.text` (10 `CodeAtom`s) and `.rodata` (4 `ObjDataAtom`s) context for
    `curve25519-dalek::montgomery` and `x25519-dalek`. -/
@[expose] def MontgomeryLoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvXs4_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPointNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl ∗
  CodeAtomLoaded rNvMs9_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15ProjectivePoint9as_affineAtom pl ∗
  CodeAtomLoaded rNvNtCsk1SDsd9Puwl_16curve25519_dalek10montgomery27differential_add_and_doubleAtom pl ∗
  CodeAtomLoaded rNvXsa_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryRNtB5_15MontgomeryPointINtNtNtCs2kXltWtc1W_4core3ops5arith3MulRNtNtB7_6scalar6ScalarE3mulAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint11mul_clampedAtom pl ∗
  CodeAtomLoaded rNvMs5_NtCsk1SDsd9Puwl_16curve25519_dalek10montgomeryNtB5_15MontgomeryPoint10to_edwardsAtom pl ∗
  CodeAtomLoaded rNvMs6_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_12StaticSecret14diffie_hellmanAtom pl ∗
  CodeAtomLoaded rNvXs1_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyNtCsevU5MPHCGSM_7zeroize7Zeroize7zeroizeAtom pl ∗
  CodeAtomLoaded rNvXs3_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_9PublicKeyINtNtCs2kXltWtc1W_4core7convert4FromRNtB5_15EphemeralSecretE4fromAtom pl ∗
  CodeAtomLoaded rNvXs4_NtCsgAQ1wLecjvz_12x25519_dalek6x25519NtB5_15EphemeralSecretNtNtNtCs2kXltWtc1W_4core3ops4drop4Drop4dropAtom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_0Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_7Atom pl ∗
  RODataAtomLoaded lanon_77ec82538d828664b8f09b792e1c0ea0_35Atom pl ∗
  RODataAtomLoaded cst16_off880Atom pl

instance instSepPersistentMontgomeryLoadedCtx (pl : LinkPlacement) :
    SepPersistent (MontgomeryLoadedCtx pl) := by
  unfold MontgomeryLoadedCtx
  infer_instance

/-! ## 4. Montgomery & `x25519-dalek` `AbiSpec` Contracts -/

/-- Exact 32-byte volatile zeroization contract (`<MontgomeryPoint as Zeroize>::zeroize`,
    `<PublicKey as Zeroize>::zeroize` / `<SharedSecret as Drop>::drop`, and
    `<EphemeralSecret as Drop>::drop` / `<StaticSecret as Drop>::drop`). -/
@[expose] def zeroize32Spec (ptr : BitVec 64) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ bs.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs
  post := fun _ _ => ptsTo ptr .full (List.replicate 32 0#8)

theorem zeroize32Spec_frameX16 (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (zeroize32Spec ptr bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem zeroize32Spec_frameX30 (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (zeroize32Spec ptr bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- `ptsToUninit` drop wrapper definitionally equal to `Protocol.DefsSpecsCrypto.x25519Drop32CallSpec`. -/
@[expose] def x25519Drop32CallSpec (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧ bs.length = 32 ∧ ptr.toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo ptr .full bs
  post := fun _ _ => ptsToUninit ptr 32

theorem x25519Drop32CallSpec_frameX16 (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (x25519Drop32CallSpec stackNeed ptr bs).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem x25519Drop32CallSpec_frameX30 (stackNeed : Nat) (ptr : BitVec 64) (bs : List (BitVec 8)) :
    (x25519Drop32CallSpec stackNeed ptr bs).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `montgomery::ProjectivePoint::as_affine(out_x8, self_x0)`. -/
@[expose] def montProjectiveAsAffineSpec (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : MontProj51) : AbiSpec where
  stackNeed := 1312
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = selfPtr ∧
      MontProj51Wide pt ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      selfPtr.toNat + 80 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    ptsTo selfPtr dqSelf (montProj51Bytes pt)
  post := fun _ _ =>
    ptsTo outPtr .full (natToLeBytes 32 (fpMul (fe51ToFp pt.u) (fpInv (fe51ToFp pt.w)))) ∗
    ptsTo selfPtr dqSelf (montProj51Bytes pt)

theorem montProjectiveAsAffineSpec_frameX16 (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : MontProj51) : (montProjectiveAsAffineSpec outPtr selfPtr dqSelf pt).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem montProjectiveAsAffineSpec_frameX30 (outPtr selfPtr : BitVec 64) (dqSelf : Dfrac)
    (pt : MontProj51) : (montProjectiveAsAffineSpec outPtr selfPtr dqSelf pt).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 contract for `montgomery::differential_add_and_double(p_x0, q_x1, u1_x2)`:
    updates `(P, Q)` in-place to `montDiffAddAndDoublePure (fe51ToFp u1) P Q`. -/
@[expose] def montDiffAddAndDoubleSpec (pPtr qPtr u1Ptr : BitVec 64) (dqU1 : Dfrac)
    (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51) : AbiSpec where
  stackNeed := 1056
  pre := fun rb =>
    ⌜rb.x0 = pPtr ∧
      rb.x1 = qPtr ∧
      rb.x2 = u1Ptr ∧
      MontProj51Valid ptP P ∧
      MontProj51Valid ptQ Q ∧
      Fe51Wide u1 ∧
      pPtr.toNat + 80 ≤ 2 ^ 64 ∧
      qPtr.toNat + 80 ≤ 2 ^ 64 ∧
      u1Ptr.toNat + 40 ≤ 2 ^ 64⌝ ∗
    ptsTo pPtr .full (montProj51Bytes ptP) ∗
    ptsTo qPtr .full (montProj51Bytes ptQ) ∗
    ptsTo u1Ptr dqU1 (fe51Bytes u1)
  post := fun _ _ =>
    let res := montDiffAddAndDoublePure (fe51ToFp u1) P Q
    (sepExists fun ptP' : MontProj51 => sepExists fun ptQ' : MontProj51 =>
      ⌜MontProj51Valid ptP' res.1 ∧ MontProj51Valid ptQ' res.2⌝ ∗
      ptsTo pPtr .full (montProj51Bytes ptP') ∗
      ptsTo qPtr .full (montProj51Bytes ptQ')) ∗
    ptsTo u1Ptr dqU1 (fe51Bytes u1)

theorem montDiffAddAndDoubleSpec_frameX16 (pPtr qPtr u1Ptr : BitVec 64) (dqU1 : Dfrac)
    (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51) :
    (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem montDiffAddAndDoubleSpec_frameX30 (pPtr qPtr u1Ptr : BitVec 64) (dqU1 : Dfrac)
    (ptP ptQ : MontProj51) (P Q : Nat × Nat) (u1 : Fe51) :
    (montDiffAddAndDoubleSpec pPtr qPtr u1Ptr dqU1 ptP ptQ P Q u1).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `<&MontgomeryPoint as Mul<&Scalar>>::mul(out_x8, u_x0, sc_x1)`. -/
@[expose] def montgomeryMulSpec (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 1680
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = uPtr ∧
      rb.x1 = scalarPtr ∧
      uBytes.length = 32 ∧
      scalarBytes.length = 32 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      uPtr.toNat + 32 ≤ 2 ^ 64 ∧
      scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    ptsTo uPtr dqU uBytes ∗
    ptsTo scalarPtr dqSc scalarBytes
  post := fun _ _ =>
    ptsTo outPtr .full (natToLeBytes 32 (x25519LadderPure (leBytesToNat scalarBytes) (decodeU255 uBytes))) ∗
    ptsTo uPtr dqU uBytes ∗
    ptsTo scalarPtr dqSc scalarBytes

theorem montgomeryMulSpec_frameX16 (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) :
    (montgomeryMulSpec outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem montgomeryMulSpec_frameX30 (outPtr uPtr scalarPtr : BitVec 64) (dqU dqSc : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) :
    (montgomeryMulSpec outPtr uPtr scalarPtr dqU dqSc uBytes scalarBytes).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `MontgomeryPoint::mul_clamped(out_x8, u_x0, bytes_x1)`:
    clamps the by-value 32-byte buffer `[scalarPtr]` in-place to `clampScalarBytes scalarBytes`
    and writes `x25519Pure scalarBytes uBytes` to `[outPtr]`. -/
@[expose] def montgomeryMulClampedSpec (outPtr uPtr scalarPtr : BitVec 64) (dqU : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 1728
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = uPtr ∧
      rb.x1 = scalarPtr ∧
      uBytes.length = 32 ∧
      scalarBytes.length = 32 ∧
      outPtr.toNat + 32 ≤ 2 ^ 64 ∧
      uPtr.toNat + 32 ≤ 2 ^ 64 ∧
      scalarPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 32 ∗
    ptsTo uPtr dqU uBytes ∗
    ptsTo scalarPtr .full scalarBytes
  post := fun _ _ =>
    ptsTo outPtr .full (x25519Pure scalarBytes uBytes) ∗
    ptsTo uPtr dqU uBytes ∗
    ptsTo scalarPtr .full (clampScalarBytes scalarBytes)

theorem montgomeryMulClampedSpec_frameX16 (outPtr uPtr scalarPtr : BitVec 64) (dqU : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) :
    (montgomeryMulClampedSpec outPtr uPtr scalarPtr dqU uBytes scalarBytes).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem montgomeryMulClampedSpec_frameX30 (outPtr uPtr scalarPtr : BitVec 64) (dqU : Dfrac)
    (uBytes scalarBytes : List (BitVec 8)) :
    (montgomeryMulClampedSpec outPtr uPtr scalarPtr dqU uBytes scalarBytes).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `MontgomeryPoint::to_edwards(out_x8, self_x0, sign_w1)`. -/
@[expose] def montgomeryToEdwardsSpec (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8) : AbiSpec where
  stackNeed := 2640
  pre := fun rb =>
    ⌜rb.x8 = outPtr ∧
      rb.x0 = uPtr ∧
      rb.x1.truncate 8 = sign ∧
      uBytes.length = 32 ∧
      outPtr.toNat % 8 = 0 ∧
      outPtr.toNat + 168 ≤ 2 ^ 64 ∧
      uPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit outPtr 168 ∗
    ptsTo uPtr dqU uBytes
  post := fun _ _ =>
    optEd51PtsTo outPtr (montToEdwardsPure uBytes (sign.toNat &&& 1)) ∗
    ptsTo uPtr dqU uBytes

theorem montgomeryToEdwardsSpec_frameX16 (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8) :
    (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem montgomeryToEdwardsSpec_frameX30 (outPtr uPtr : BitVec 64) (dqU : Dfrac)
    (uBytes : List (BitVec 8)) (sign : BitVec 8) :
    (montgomeryToEdwardsSpec outPtr uPtr dqU uBytes sign).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `StaticSecret::diffie_hellman(sret_x8, sk_x0, pk_x1)`. -/
@[expose] def x25519DhCallSpec (stackNeed : Nat)
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = skPtr ∧ rb.x1 = pkPtr ∧ rb.x8 = sretPtr ∧ sk.length = 32 ∧ pk.length = 32 ∧
      skPtr.toNat + 32 ≤ 2 ^ 64 ∧ pkPtr.toNat + 32 ≤ 2 ^ 64 ∧ sretPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗ ptsToUninit sretPtr 32
  post := fun _ _ =>
    ptsTo skPtr dqSk sk ∗ ptsTo pkPtr dqPk pk ∗ ptsTo sretPtr .full (x25519Pure sk pk)

theorem x25519DhCallSpec_frameX16 (stackNeed : Nat)
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)) :
    (x25519DhCallSpec stackNeed skPtr pkPtr sretPtr dqSk dqPk sk pk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem x25519DhCallSpec_frameX30 (stackNeed : Nat)
    (skPtr pkPtr sretPtr : BitVec 64) (dqSk dqPk : Dfrac) (sk pk : List (BitVec 8)) :
    (x25519DhCallSpec stackNeed skPtr pkPtr sretPtr dqSk dqPk sk pk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `x8`-sret contract for `<PublicKey as From<&EphemeralSecret>>::from` and
    `<PublicKey as From<&StaticSecret>>::from` (`edToMontU (edSmul (clampScalar sk) edBasepoint)`). -/
@[expose] def x25519PublicKeyFromSecretSpec (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (sk : List (BitVec 8)) : AbiSpec where
  stackNeed := 1920
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧
      rb.x0 = skPtr ∧
      sk.length = 32 ∧
      sretPtr.toNat + 32 ≤ 2 ^ 64 ∧
      skPtr.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 32 ∗
    ptsTo skPtr dqSk sk
  post := fun _ _ =>
    ptsTo sretPtr .full (natToLeBytes 32 (edToMontU (edSmul (clampScalar sk) edBasepoint))) ∗
    ptsTo skPtr dqSk sk

theorem x25519PublicKeyFromSecretSpec_frameX16 (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (sk : List (BitVec 8)) :
    (x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk sk).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem x25519PublicKeyFromSecretSpec_frameX30 (sretPtr skPtr : BitVec 64) (dqSk : Dfrac)
    (sk : List (BitVec 8)) :
    (x25519PublicKeyFromSecretSpec sretPtr skPtr dqSk sk).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

end LibsignalBinary.Proofs.Crypto.Curve25519.MontgomeryDefs
