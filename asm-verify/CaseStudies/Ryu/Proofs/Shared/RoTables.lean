/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import CaseStudies.Ryu.Proofs.Math.D2DModel
public import CaseStudies.Ryu.Generated.RyuAtoms

/-!
# Read-Only Table Realization & Values (`CaseStudies.Ryu.Proofs.RoTables`)

- **Role:** `Role::Proof` (untrusted).
- **Exports:**
  - `RyuRoStrsCtx pl` (`"inf"`, `"-inf"`, `"NaN"`) and `RODataAtomLoaded` → `ptsTo _ .discarded _`
    bridges for all six read-only data atoms of `ryu`.
  - Linear `withNat`-guarded checkers certifying every entry of:
    1. `DIGIT_TABLE` (`200` bytes = `100` 2-byte ASCII digit pairs),
    2. `DOUBLE_POW5_SPLIT` (`5216` bytes = `326` 16-byte `(lo, hi)` `u64` pairs matching
       `pow5Split`), and
    3. `DOUBLE_POW5_INV_SPLIT` (`5472` bytes = `342` 16-byte `(lo, hi)` `u64` pairs matching
       `pow5InvSplit`).
  - Both `word16OfBytesLE`/`word64OfBytesLE` and `AtomSep.Pure.readSlice` read-back lemmas.
-/

public section

set_option autoImplicit false

namespace CaseStudies.Ryu

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Read-Only String Atoms (`"inf"`, `"-inf"`, `"NaN"`) -/

/-- Persistent spatial context for the three special-value `.rodata` string atoms. -/
@[expose] def RyuRoStrsCtx (pl : LinkPlacement) : SepProp :=
  RODataAtomLoaded lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0Atom pl ∗
  RODataAtomLoaded cst4Atom pl ∗
  RODataAtomLoaded lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2Atom pl

instance instSepPersistentRyuRoStrsCtx (pl : LinkPlacement) :
    SepPersistent (RyuRoStrsCtx pl) := by
  unfold RyuRoStrsCtx; infer_instance

theorem infAtom_bytes_eq :
    lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0Atom.bytes = ascii!"inf" := by decide +kernel

theorem negInfAtom_bytes_eq :
    cst4Atom.bytes = ascii!"-inf" := by decide +kernel

theorem nanAtom_bytes_eq :
    lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2Atom.bytes = ascii!"NaN" := by decide +kernel

theorem ro_inf_loaded (pl : LinkPlacement) :
    RODataAtomLoaded lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0Atom pl ⊢
      ptsTo (pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_0AtomId) .discarded ascii!"inf" := by
  rw [← infAtom_bytes_eq]
  exact roDataAtomLoaded_noRelocs

theorem ro_neg_inf_loaded (pl : LinkPlacement) :
    RODataAtomLoaded cst4Atom pl ⊢
      ptsTo (pl.atomAddr cst4AtomId) .discarded ascii!"-inf" := by
  rw [← negInfAtom_bytes_eq]
  exact roDataAtomLoaded_noRelocs

theorem ro_nan_loaded (pl : LinkPlacement) :
    RODataAtomLoaded lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2Atom pl ⊢
      ptsTo (pl.atomAddr lanon_45d842a6183ab5ab11bfc9c0e9e074eb_2AtomId) .discarded ascii!"NaN" := by
  rw [← nanAtom_bytes_eq]
  exact roDataAtomLoaded_noRelocs

/-! ## 2. `DIGIT_TABLE` (`200` bytes = `100` two-digit ASCII pairs) -/

abbrev digitTableAtom : ObjDataAtom :=
  rNvNtCsjwhwT8Uq2Ur_3ryu11digit_table11DIGIT_TABLEAtom

abbrev digitTableAtomId : AtomId :=
  rNvNtCsjwhwT8Uq2Ur_3ryu11digit_table11DIGIT_TABLEAtomId

abbrev digitTableBytes : List (BitVec 8) := digitTableAtom.bytes

theorem digitTableBytes_length : digitTableBytes.length = 200 := by decide +kernel

theorem ro_digit_table_loaded (pl : LinkPlacement) :
    RODataAtomLoaded digitTableAtom pl ⊢
      ptsTo (pl.atomAddr digitTableAtomId) .discarded digitTableBytes :=
  roDataAtomLoaded_noRelocs (hlen := digitTableBytes_length)

private def checkDigitTableAux (idx : Nat) : List (BitVec 8) → Bool
  | [] => Nat.beq idx 100
  | b0 :: b1 :: rest =>
    Nat.beq b0.toNat (48 + idx / 10) &&
    Nat.beq b1.toNat (48 + idx % 10) &&
    AtomSep.Process.withNat (idx + 1) fun next => checkDigitTableAux next rest
  | _ => false

private theorem checkDigitTableAux_ok : checkDigitTableAux 0 digitTableBytes = true := by
  decide +kernel

private theorem checkDigitTableAux_sound (k : Nat) :
    ∀ (bs : List (BitVec 8)) (idx : Nat),
      checkDigitTableAux idx bs = true →
      idx + k < 100 →
      bs.getD (2 * k) 0#8 = BitVec.ofNat 8 (48 + (idx + k) / 10) ∧
      bs.getD (2 * k + 1) 0#8 = BitVec.ofNat 8 (48 + (idx + k) % 10) := by
  induction k with
  | zero =>
    intro bs idx h hk
    match bs with
    | [] => simp [checkDigitTableAux] at h; omega
    | [_] => simp [checkDigitTableAux] at h
    | b0 :: b1 :: tail =>
      simp only [checkDigitTableAux, AtomSep.Process.withNat_eq, Bool.and_eq_true, Nat.beq_eq] at h
      obtain ⟨⟨h0, h1⟩, _⟩ := h
      simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.getD_cons_zero,
        List.getD_cons_succ]
      constructor
      · apply BitVec.eq_of_toNat_eq; simp [h0]; omega
      · apply BitVec.eq_of_toNat_eq; simp [h1]; omega
  | succ k' ih =>
    intro bs idx h hk
    match bs with
    | [] => simp [checkDigitTableAux] at h; omega
    | [_] => simp [checkDigitTableAux] at h
    | b0 :: b1 :: tail =>
      simp only [checkDigitTableAux, AtomSep.Process.withNat_eq, Bool.and_eq_true, Nat.beq_eq] at h
      have hstep := ih tail (idx + 1) h.2 (by omega)
      have hidx : idx + 1 + k' = idx + (k' + 1) := by omega
      rw [hidx] at hstep
      have h1 : 2 * (k' + 1) = (2 * k' + 1) + 1 := by omega
      rw [h1]
      simpa only [List.getD_cons_succ] using hstep

theorem digitTable_getD_hi (i : Nat) (hi : i < 100) :
    digitTableBytes.getD (2 * i) 0#8 = BitVec.ofNat 8 (48 + i / 10) := by
  have h := (checkDigitTableAux_sound i digitTableBytes 0 checkDigitTableAux_ok (by omega)).1
  simpa using h

theorem digitTable_getD_lo (i : Nat) (hi : i < 100) :
    digitTableBytes.getD (2 * i + 1) 0#8 = BitVec.ofNat 8 (48 + i % 10) := by
  have h := (checkDigitTableAux_sound i digitTableBytes 0 checkDigitTableAux_ok (by omega)).2
  simpa using h

theorem digitTable_word16 (i : Nat) (hi : i < 100) :
    Arm64.word16OfBytesLE digitTableBytes (2 * i) =
      BitVec.ofNat 8 (48 + i % 10) ++ BitVec.ofNat 8 (48 + i / 10) := by
  unfold Arm64.word16OfBytesLE
  rw [digitTable_getD_lo i hi, digitTable_getD_hi i hi]

theorem digitTable_readSlice (i : Nat) (hi : i < 100) :
    AtomSep.Pure.readSlice digitTableBytes (2 * i) 2 =
      [BitVec.ofNat 8 (48 + i / 10), BitVec.ofNat 8 (48 + i % 10)] := by
  have hlen : 2 * i + 2 ≤ digitTableBytes.length := by rw [digitTableBytes_length]; omega
  have h1 := digitTable_getD_hi i hi
  have h2 := digitTable_getD_lo i hi
  simp only [List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : 2 * i < digitTableBytes.length),
    List.getElem?_eq_getElem (by omega : 2 * i + 1 < digitTableBytes.length),
    Option.getD_some] at h1 h2
  unfold AtomSep.Pure.readSlice
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    simp only [List.getElem_take, List.getElem_drop]
    match j with
    | 0 => simpa using h1
    | 1 => simpa using h2
    | _ + 2 => simp only [List.length_cons, List.length_nil] at hj2; omega

/-! ## 3. 128-Bit Multiplier Tables (`DOUBLE_POW5_SPLIT`, `DOUBLE_POW5_INV_SPLIT`) -/

abbrev pow5SplitAtom : ObjDataAtom :=
  rNvNtCsjwhwT8Uq2Ur_3ryu14d2s_full_table17DOUBLE_POW5_SPLITAtom

abbrev pow5SplitAtomId : AtomId :=
  rNvNtCsjwhwT8Uq2Ur_3ryu14d2s_full_table17DOUBLE_POW5_SPLITAtomId

abbrev pow5SplitBytes : List (BitVec 8) := pow5SplitAtom.bytes

abbrev invPow5SplitAtom : ObjDataAtom :=
  rNvNtCsjwhwT8Uq2Ur_3ryu14d2s_full_table21DOUBLE_POW5_INV_SPLITAtom

abbrev invPow5SplitAtomId : AtomId :=
  rNvNtCsjwhwT8Uq2Ur_3ryu14d2s_full_table21DOUBLE_POW5_INV_SPLITAtomId

abbrev invPow5SplitBytes : List (BitVec 8) := invPow5SplitAtom.bytes

private def pack8Nat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : Nat :=
  b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat + 256 *
    (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat))))))

private theorem pack8BV_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0) : BitVec 64).toNat =
      pack8Nat b0 b1 b2 b3 b4 b5 b6 b7 := by
  unfold pack8Nat
  simp only [BitVec.toNat_append_eq_mul_add]
  omega

private theorem word64OfBytesLE_drop (bs : List (BitVec 8)) (off n : Nat) :
    Arm64.word64OfBytesLE bs (n + off) = Arm64.word64OfBytesLE (bs.drop n) off := by
  unfold Arm64.word64OfBytesLE Arm64.word32OfBytesLE
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  have h1 : n + (off + 4) = n + off + 4 := by omega
  have h2 : n + (off + 4 + 1) = n + off + 4 + 1 := by omega
  have h3 : n + (off + 4 + 2) = n + off + 4 + 2 := by omega
  have h4 : n + (off + 4 + 3) = n + off + 4 + 3 := by omega
  have h5 : n + (off + 1) = n + off + 1 := by omega
  have h6 : n + (off + 2) = n + off + 2 := by omega
  have h7 : n + (off + 3) = n + off + 3 := by omega
  rw [h1, h2, h3, h4, h5, h6, h7]

private def checkOne16 (expected : Nat → Nat × Nat) (idx : Nat) (bs : List (BitVec 8)) :
    Option (List (BitVec 8)) :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
    c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest =>
    let pair := expected idx
    if Nat.beq (pack8Nat b0 b1 b2 b3 b4 b5 b6 b7) pair.1 &&
       Nat.beq (pack8Nat c0 c1 c2 c3 c4 c5 c6 c7) pair.2 then
      some rest
    else none
  | _ => none

private def checkTable16Tree (expected : Nat → Nat × Nat) :
    Nat → Nat → Nat → List (BitVec 8) → Option (List (BitVec 8))
  | _, 0, _, bs => some bs
  | _, 1, idx, bs => checkOne16 expected idx bs
  | 0, _ + 2, _, _ => none
  | d + 1, count, idx, bs =>
    let half := count / 2
    match checkTable16Tree expected d half idx bs with
    | some rest =>
      AtomSep.Process.withNat (idx + half) fun next =>
        checkTable16Tree expected d (count - half) next rest
    | none => none

private def checkTable16 (expected : Nat → Nat × Nat) (d nTotal : Nat) (bs : List (BitVec 8)) :
    Bool :=
  match checkTable16Tree expected d nTotal 0 bs with
  | some [] => true
  | _ => false

private theorem checkOne16_sound (expected : Nat → Nat × Nat) (idx : Nat)
    (bs rest : List (BitVec 8)) (h : checkOne16 expected idx bs = some rest) :
    bs.length = 16 + rest.length ∧
    rest = bs.drop 16 ∧
    Arm64.word64OfBytesLE bs 0 = BitVec.ofNat 64 (expected idx).1 ∧
    Arm64.word64OfBytesLE bs 8 = BitVec.ofNat 64 (expected idx).2 := by
  unfold checkOne16 at h
  split at h
  · rename_i b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5 c6 c7 tail
    dsimp only at h
    split at h
    · rename_i hcond
      injection h with hrest
      subst hrest
      simp only [Bool.and_eq_true, Nat.beq_eq] at hcond
      refine ⟨by simp; omega, rfl, ?_, ?_⟩
      · apply BitVec.eq_of_toNat_eq
        change ((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0) : BitVec 64).toNat = _
        have hlt := ((b7 ++ b6 ++ b5 ++ b4) ++ (b3 ++ b2 ++ b1 ++ b0) : BitVec 64).isLt
        rw [pack8BV_toNat] at hlt ⊢
        rw [hcond.1, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (hcond.1 ▸ hlt)).symm
      · apply BitVec.eq_of_toNat_eq
        change ((c7 ++ c6 ++ c5 ++ c4) ++ (c3 ++ c2 ++ c1 ++ c0) : BitVec 64).toNat = _
        have hlt := ((c7 ++ c6 ++ c5 ++ c4) ++ (c3 ++ c2 ++ c1 ++ c0) : BitVec 64).isLt
        rw [pack8BV_toNat] at hlt ⊢
        rw [hcond.2, BitVec.toNat_ofNat]
        exact (Nat.mod_eq_of_lt (hcond.2 ▸ hlt)).symm
    · cases h
  · cases h

private theorem checkTable16Tree_sound (expected : Nat → Nat × Nat) (d : Nat) :
    ∀ (count idx : Nat) (bs rest : List (BitVec 8)),
      checkTable16Tree expected d count idx bs = some rest →
      bs.length = 16 * count + rest.length ∧
      rest = bs.drop (16 * count) ∧
      ∀ k, k < count →
        Arm64.word64OfBytesLE bs (16 * k) = BitVec.ofNat 64 (expected (idx + k)).1 ∧
        Arm64.word64OfBytesLE bs (16 * k + 8) = BitVec.ofNat 64 (expected (idx + k)).2 := by
  induction d with
  | zero =>
    intro count idx bs rest h
    match count with
    | 0 =>
      simp only [checkTable16Tree, Option.some.injEq] at h
      subst h
      exact ⟨by simp, by simp, fun k hk => by omega⟩
    | 1 =>
      simp only [checkTable16Tree] at h
      obtain ⟨hlen, hdrop, hlo, hhi⟩ := checkOne16_sound expected idx bs rest h
      refine ⟨hlen, hdrop, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using ⟨hlo, hhi⟩
    | _ + 2 => simp [checkTable16Tree] at h
  | succ d' ih =>
    intro count idx bs rest h
    match count with
    | 0 =>
      simp only [checkTable16Tree, Option.some.injEq] at h
      subst h
      exact ⟨by simp, by simp, fun k hk => by omega⟩
    | 1 =>
      simp only [checkTable16Tree] at h
      obtain ⟨hlen, hdrop, hlo, hhi⟩ := checkOne16_sound expected idx bs rest h
      refine ⟨hlen, hdrop, fun k hk => ?_⟩
      have hk0 : k = 0 := by omega
      subst hk0
      simpa using ⟨hlo, hhi⟩
    | m + 2 =>
      simp only [checkTable16Tree] at h
      cases hL : checkTable16Tree expected d' ((m + 2) / 2) idx bs with
      | none => rw [hL] at h; cases h
      | some mid =>
        simp only [hL, AtomSep.Process.withNat_eq] at h
        obtain ⟨hlenL, hdropL, hvalsL⟩ := ih ((m + 2) / 2) idx bs mid hL
        obtain ⟨hlenR, hdropR, hvalsR⟩ :=
          ih (m + 2 - (m + 2) / 2) (idx + (m + 2) / 2) mid rest h
        refine ⟨by omega, ?_, fun k hk => ?_⟩
        · rw [hdropR, hdropL, List.drop_drop]
          congr 1; omega
        · by_cases hkl : k < (m + 2) / 2
          · exact hvalsL k hkl
          · have hk' := hvalsR (k - (m + 2) / 2) (by omega)
            rw [show idx + (m + 2) / 2 + (k - (m + 2) / 2) = idx + k by omega] at hk'
            rw [show 16 * k = 16 * ((m + 2) / 2) + 16 * (k - (m + 2) / 2) by omega,
                show 16 * ((m + 2) / 2) + 16 * (k - (m + 2) / 2) + 8 =
                  16 * ((m + 2) / 2) + (16 * (k - (m + 2) / 2) + 8) by omega,
                word64OfBytesLE_drop, word64OfBytesLE_drop, ← hdropL]
            exact hk'

private theorem checkTable16_sound (expected : Nat → Nat × Nat) (d nTotal : Nat)
    (bs : List (BitVec 8)) (h : checkTable16 expected d nTotal bs = true) :
    bs.length = 16 * nTotal ∧
    ∀ k, k < nTotal →
      Arm64.word64OfBytesLE bs (16 * k) = BitVec.ofNat 64 (expected k).1 ∧
      Arm64.word64OfBytesLE bs (16 * k + 8) = BitVec.ofNat 64 (expected k).2 := by
  unfold checkTable16 at h
  cases hT : checkTable16Tree expected d nTotal 0 bs with
  | none => rw [hT] at h; cases h
  | some rest =>
    cases rest with
    | nil =>
      obtain ⟨hlen, _, hvals⟩ := checkTable16Tree_sound expected d nTotal 0 bs [] hT
      exact ⟨by simpa using hlen, fun k hk => by simpa using hvals k hk⟩
    | cons _ _ => rw [hT] at h; cases h

private theorem pow5Split_check_ok :
    checkTable16 pow5Split 9 326 pow5SplitBytes = true := by
  decide +kernel

private theorem invPow5Split_check_ok :
    checkTable16 pow5InvSplit 9 342 invPow5SplitBytes = true := by
  decide +kernel

theorem pow5SplitBytes_length : pow5SplitBytes.length = 5216 :=
  (checkTable16_sound pow5Split 9 326 pow5SplitBytes pow5Split_check_ok).1

theorem invPow5SplitBytes_length : invPow5SplitBytes.length = 5472 :=
  (checkTable16_sound pow5InvSplit 9 342 invPow5SplitBytes invPow5Split_check_ok).1

theorem ro_pow5_split_loaded (pl : LinkPlacement) :
    RODataAtomLoaded pow5SplitAtom pl ⊢
      ptsTo (pl.atomAddr pow5SplitAtomId) .discarded pow5SplitBytes :=
  roDataAtomLoaded_noRelocs (hlen := pow5SplitBytes_length)

theorem ro_inv_pow5_split_loaded (pl : LinkPlacement) :
    RODataAtomLoaded invPow5SplitAtom pl ⊢
      ptsTo (pl.atomAddr invPow5SplitAtomId) .discarded invPow5SplitBytes :=
  roDataAtomLoaded_noRelocs (hlen := invPow5SplitBytes_length)

theorem pow5Split_word64_lo (i : Nat) (hi : i < 326) :
    Arm64.word64OfBytesLE pow5SplitBytes (16 * i) =
      BitVec.ofNat 64 (pow5Split i).1 :=
  ((checkTable16_sound pow5Split 9 326 pow5SplitBytes pow5Split_check_ok).2 i hi).1

theorem pow5Split_word64_hi (i : Nat) (hi : i < 326) :
    Arm64.word64OfBytesLE pow5SplitBytes (16 * i + 8) =
      BitVec.ofNat 64 (pow5Split i).2 :=
  ((checkTable16_sound pow5Split 9 326 pow5SplitBytes pow5Split_check_ok).2 i hi).2

theorem invPow5Split_word64_lo (q : Nat) (hq : q < 342) :
    Arm64.word64OfBytesLE invPow5SplitBytes (16 * q) =
      BitVec.ofNat 64 (pow5InvSplit q).1 :=
  ((checkTable16_sound pow5InvSplit 9 342 invPow5SplitBytes invPow5Split_check_ok).2 q hq).1

theorem invPow5Split_word64_hi (q : Nat) (hq : q < 342) :
    Arm64.word64OfBytesLE invPow5SplitBytes (16 * q + 8) =
      BitVec.ofNat 64 (pow5InvSplit q).2 :=
  ((checkTable16_sound pow5InvSplit 9 342 invPow5SplitBytes invPow5Split_check_ok).2 q hq).2

theorem pow5Split_readSlice_lo (i : Nat) (hi : i < 326) :
    AtomSep.Pure.readSlice pow5SplitBytes (16 * i) 8 =
      Arm64.leBytes64 (BitVec.ofNat 64 (pow5Split i).1) := by
  unfold AtomSep.Pure.readSlice
  rw [← pow5Split_word64_lo i hi]
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [pow5SplitBytes_length]; omega)).symm

theorem pow5Split_readSlice_hi (i : Nat) (hi : i < 326) :
    AtomSep.Pure.readSlice pow5SplitBytes (16 * i + 8) 8 =
      Arm64.leBytes64 (BitVec.ofNat 64 (pow5Split i).2) := by
  unfold AtomSep.Pure.readSlice
  rw [← pow5Split_word64_hi i hi]
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [pow5SplitBytes_length]; omega)).symm

theorem invPow5Split_readSlice_lo (q : Nat) (hq : q < 342) :
    AtomSep.Pure.readSlice invPow5SplitBytes (16 * q) 8 =
      Arm64.leBytes64 (BitVec.ofNat 64 (pow5InvSplit q).1) := by
  unfold AtomSep.Pure.readSlice
  rw [← invPow5Split_word64_lo q hq]
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [invPow5SplitBytes_length]; omega)).symm

theorem invPow5Split_readSlice_hi (q : Nat) (hq : q < 342) :
    AtomSep.Pure.readSlice invPow5SplitBytes (16 * q + 8) 8 =
      Arm64.leBytes64 (BitVec.ofNat 64 (pow5InvSplit q).2) := by
  unfold AtomSep.Pure.readSlice
  rw [← invPow5Split_word64_hi q hq]
  exact (AtomSep.Pure.leBytes64_word64OfBytesLE (by rw [invPow5SplitBytes_length]; omega)).symm

end CaseStudies.Ryu

end
