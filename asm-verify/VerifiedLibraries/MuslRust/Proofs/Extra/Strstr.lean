/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Core.ObjUnit
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Strings.StrBasic
public import VerifiedLibraries.MuslRust.Proofs.Extra.Template
public import VerifiedLibraries.MuslRust.Proofs.Extra.StrExtraAtoms
public import VerifiedLibraries.MuslRust.Proofs.Extra.StrstrTwoway
public import VerifiedLibraries.MuslRust.Proofs.Pure.StrExtra

import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.MuslRust.Generated.ExtraStrstrDecomp

/-!
# Verified `strstr` (`VerifiedLibraries.MuslRust.Proofs.Extra.Strstr`)

ProofLib V5 (`MidProg`) verification of stock Rust 1.98.1 musl `strstr`:
- empty needle (`n[0] == 0`) fast return,
- `strchr(h, n[0])` first-byte search + 1-byte fast return,
- inline 2-byte, 3-byte, and 4-byte sliding-window loops,
- tail-call to verified `twoway_strstr` (`StrstrTwoway.lean`) for needles of length `≥ 5`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Extra

open AsmCore AsmCore.Process AtomSep AtomSep.ObjLink AtomSep.ABI AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.MuslRust VerifiedLibraries.MuslRust.Pure
open VerifiedLibraries.MuslRust.Generated.ExtraStrstrDecomp

/-! ## Public Specifications & Atom Template Helpers -/

public section

/-- Canonical `AtomId` remapping for `strstr` + `twoway_strstr` + `.rodata` zero table. -/
@[expose] def strstrIdMap (strstrId twowayId rodataId : AtomId) (id : AtomId) : AtomId :=
  if id == strstrCanonAtomId then strstrId
  else if id == twowayStrstrCanonAtomId then twowayId
  else if id == strstrRodataCanonAtomId then rodataId
  else id

/-- `AbiSpec` for `strstr(hayPtr, needlePtr)` on a padded NUL-terminated haystack
    (`cstrPaddedPtsTo`) and NUL-terminated needle (`cstrPtsTo`), requiring trailing
    `hayPad` headroom for `twoway_strstr`'s `memchr(z, 0, l | 63)` probes whenever
    `5 ≤ needle.length` (`stackNeed := 2224`). -/
@[expose] def strstrPaddedSpec (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayPad needle needleTail : List (BitVec 8)) : AbiSpec where
  stackNeed := 2224
  pre := fun rb =>
    ⌜rb.x0 = hayPtr ∧ rb.x1 = needlePtr ∧
      (5 ≤ needle.length → (needle.length ||| 63) ≤ 1 + hayPad.length)⌝ ∗
    cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
    cstrPtsTo needlePtr dqNeedle needle needleTail
  post := fun _ rb' =>
    ⌜rb'.x0 = strstrPtr hayPtr needle hay⌝ ∗
    cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
    cstrPtsTo needlePtr dqNeedle needle needleTail

#derive_abi_frames strstrPaddedSpec

/-- Specialization of `strstrPaddedSpec` with empty trailing needle tail (`stackNeed := 2224`). -/
@[expose] def strstrSpec (hayPtr needlePtr : BitVec 64)
    (dqHay dqNeedle : Dfrac) (hay hayPad needle : List (BitVec 8)) : AbiSpec :=
  strstrPaddedSpec hayPtr needlePtr dqHay dqNeedle hay hayPad needle []

#derive_abi_frames strstrSpec

end

/-! ## Pure `strstr` Reduction & Window Helpers -/

section PureStrstr

private abbrev byteAt (bs : List (BitVec 8)) (i : Nat) : BitVec 8 := bs.getD i 0#8

private theorem byteAt_eq_getElem {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    byteAt bs i = bs[i]'hi := by
  simp [byteAt, List.getD_eq_getElem?_getD, hi]

private theorem bytesFindIdx_go_eq_some {c : BitVec 8} :
    ∀ (base : Nat) (bs : List (BitVec 8)) (idx : Nat),
      bytesFindIdx.go c base bs = some idx →
      base ≤ idx ∧ ∃ (hlt : idx - base < bs.length),
        bs[idx - base]'hlt = c ∧
        ∀ j (hj : j < idx - base), bs[j]'(by omega) ≠ c := by
  intro base bs
  induction bs generalizing base with
  | nil => intro idx h; simp [bytesFindIdx.go] at h
  | cons b rest ih =>
    intro idx h
    simp only [bytesFindIdx.go] at h
    by_cases hbc : (b == c) = true
    · simp only [hbc, ↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨Nat.le_refl _, by simp, ?_, fun j hj => by omega⟩
      simpa [beq_iff_eq] using hbc
    · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hge, hlt, heq, hpre⟩ := ih (base + 1) idx h
      have hsub : idx - base = (idx - (base + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, ?_, fun j hj => ?_⟩
      · simpa [hsub] using heq
      · cases j with
        | zero =>
          simp only [List.getElem_cons_zero]
          intro hb; exact hbc (by rw [hb, beq_self_eq_true])
        | succ j' =>
          simp only [List.getElem_cons_succ]
          exact hpre j' (by omega)

private theorem bytesFindIdx_go_eq_none {c : BitVec 8} :
    ∀ (base : Nat) (bs : List (BitVec 8)),
      bytesFindIdx.go c base bs = none →
      ∀ j (hj : j < bs.length), bs[j]'hj ≠ c := by
  intro base bs
  induction bs generalizing base with
  | nil => intro _ j hj; simp at hj
  | cons b rest ih =>
    intro h j hj
    simp only [bytesFindIdx.go] at h
    by_cases hbc : (b == c) = true
    · simp [hbc] at h
    · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at h
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero]
        intro hb; exact hbc (by rw [hb, beq_self_eq_true])
      | succ j' =>
        exact ih (base + 1) h j' (by simp at hj; omega)

private theorem bytesFindIdx_cstr_of_nz {hay : List (BitVec 8)} {c : BitVec 8}
    (hc : c ≠ 0#8) :
    (∀ idx, bytesFindIdx (hay ++ [0#8]) c = some idx →
      ∃ hlt : idx < hay.length, hay[idx]'hlt = c ∧
        ∀ j (hj : j < idx), hay[j]'(by omega) ≠ c) ∧
    (bytesFindIdx (hay ++ [0#8]) c = none →
      ∀ j (hj : j < hay.length), hay[j]'hj ≠ c) := by
  constructor
  · intro idx h
    obtain ⟨_, hlt, heq, hpre⟩ := bytesFindIdx_go_eq_some 0 (hay ++ [0#8]) idx h
    simp only [Nat.sub_zero, List.length_append, List.length_singleton] at hlt heq hpre
    have hlt' : idx < hay.length := by
      by_cases hlast : idx = hay.length
      · subst hlast
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero] at heq
        exact absurd heq.symm hc
      · omega
    refine ⟨hlt', ?_, fun j hj => ?_⟩
    · simpa [List.getElem_append_left hlt'] using heq
    · have hne := hpre j hj
      simpa [List.getElem_append_left (by omega : j < hay.length)] using hne
  · intro h j hj
    have hne := bytesFindIdx_go_eq_none 0 (hay ++ [0#8]) h j (by simp; omega)
    simpa [List.getElem_append_left hj] using hne

private theorem hasSubsliceAt_false_of_first_ne {needle hay : List (BitVec 8)} {j : Nat}
    (hne_n : 1 ≤ needle.length) (hj : j < hay.length)
    (hne : hay[j]'hj ≠ needle[0]'(by omega)) :
    hasSubsliceAt needle hay j = false := by
  cases h : hasSubsliceAt needle hay j with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨_, hall⟩ := (hasSubsliceAt_iff needle hay j).mp h
    exact hne (by simpa using hall 0 (by omega))

private theorem hasSubsliceAt_drop_iff (needle hay : List (BitVec 8)) (idx d : Nat)
    (hidx : idx ≤ hay.length) :
    hasSubsliceAt needle (hay.drop idx) d = hasSubsliceAt needle hay (idx + d) := by
  apply Bool.eq_iff_iff.mpr
  rw [hasSubsliceAt_iff, hasSubsliceAt_iff]
  simp only [List.length_drop]
  constructor
  · rintro ⟨hle, hall⟩
    refine ⟨by omega, fun k hk => ?_⟩
    have h := hall k hk
    rw [List.getElem_drop] at h
    have hidx' : idx + (d + k) = idx + d + k := by omega
    simpa [hidx'] using h
  · rintro ⟨hle, hall⟩
    refine ⟨by omega, fun k hk => ?_⟩
    have h := hall k hk
    rw [List.getElem_drop]
    have hidx' : idx + (d + k) = idx + d + k := by omega
    simpa [hidx'] using h

private theorem strstrPtr_drop_eq {hayPtr : BitVec 64} {needle hay : List (BitVec 8)} {idx : Nat}
    (hidx : idx ≤ hay.length)
    (hno : ∀ j, j < idx → hasSubsliceAt needle hay j = false) :
    strstrPtr (hayPtr + BitVec.ofNat 64 idx) needle (hay.drop idx) = strstrPtr hayPtr needle hay := by
  unfold strstrPtr
  cases hdrop : findSubsliceIdx? needle (hay.drop idx) with
  | none =>
    have hnone_d := (findSubsliceIdx?_eq_none_iff needle (hay.drop idx)).mp hdrop
    have hnone_all : ∀ j, hasSubsliceAt needle hay j = false := by
      intro j
      by_cases hj : j < idx
      · exact hno j hj
      · have h := hnone_d (j - idx)
        rw [hasSubsliceAt_drop_iff needle hay idx (j - idx) hidx] at h
        have heq : idx + (j - idx) = j := by omega
        rwa [heq] at h
    rw [(findSubsliceIdx?_eq_none_iff needle hay).mpr hnone_all]
  | some d =>
    obtain ⟨hd_true, hd_min⟩ := (findSubsliceIdx?_eq_some_iff needle (hay.drop idx) d).mp hdrop
    rw [hasSubsliceAt_drop_iff needle hay idx d hidx] at hd_true
    have hmin_all : ∀ j, j < idx + d → hasSubsliceAt needle hay j = false := by
      intro j hj
      by_cases hji : j < idx
      · exact hno j hji
      · have h := hd_min (j - idx) (by omega)
        rw [hasSubsliceAt_drop_iff needle hay idx (j - idx) hidx] at h
        have heq : idx + (j - idx) = j := by omega
        rwa [heq] at h
    rw [(findSubsliceIdx?_eq_some_iff needle hay (idx + d)).mpr ⟨hd_true, hmin_all⟩]
    dsimp only
    rw [BitVec.add_assoc]
    congr 1
    bv_omega

private theorem strstrPtr_eq_of_match {hayPtr : BitVec 64} {needle hay : List (BitVec 8)} {pos : Nat}
    (hmatch : hasSubsliceAt needle hay pos = true)
    (hno : ∀ j, j < pos → hasSubsliceAt needle hay j = false) :
    strstrPtr hayPtr needle hay = hayPtr + BitVec.ofNat 64 pos := by
  unfold strstrPtr
  rw [(findSubsliceIdx?_eq_some_iff needle hay pos).mpr ⟨hmatch, hno⟩]

private theorem strstrPtr_eq_zero_of_no_match {hayPtr : BitVec 64} {needle hay : List (BitVec 8)}
    {bound : Nat} (hbound : hay.length < bound + needle.length)
    (hno : ∀ j, j < bound → hasSubsliceAt needle hay j = false) :
    strstrPtr hayPtr needle hay = 0#64 := by
  unfold strstrPtr
  rw [(findSubsliceIdx?_eq_none_iff needle hay).mpr fun j => by
    by_cases hj : j < bound
    · exact hno j hj
    · cases h : hasSubsliceAt needle hay j with
      | false => rfl
      | true =>
        obtain ⟨hle, _⟩ := (hasSubsliceAt_iff needle hay j).mp h
        omega]

private theorem hasSubsliceAt_two_iff (n0 n1 : BitVec 8) (hay : List (BitVec 8)) (j : Nat) :
    hasSubsliceAt [n0, n1] hay j = true ↔
      ∃ (h1 : j + 1 < hay.length), hay[j]'(by omega) = n0 ∧ hay[j + 1]'h1 = n1 := by
  rw [hasSubsliceAt_iff]
  constructor
  · rintro ⟨hle, hall⟩
    refine ⟨by simp at hle; omega, ?_, ?_⟩
    · simpa using hall 0 (by simp)
    · simpa using hall 1 (by simp)
  · rintro ⟨h1, h0, h1'⟩
    refine ⟨by simp; omega, fun k hk => ?_⟩
    simp at hk
    match k with
    | 0 => simpa using h0
    | 1 => simpa using h1'

private theorem hasSubsliceAt_three_iff (n0 n1 n2 : BitVec 8) (hay : List (BitVec 8)) (j : Nat) :
    hasSubsliceAt [n0, n1, n2] hay j = true ↔
      ∃ (h2 : j + 2 < hay.length),
        hay[j]'(by omega) = n0 ∧ hay[j + 1]'(by omega) = n1 ∧ hay[j + 2]'h2 = n2 := by
  rw [hasSubsliceAt_iff]
  constructor
  · rintro ⟨hle, hall⟩
    refine ⟨by simp at hle; omega, ?_, ?_, ?_⟩
    · simpa using hall 0 (by simp)
    · simpa using hall 1 (by simp)
    · simpa using hall 2 (by simp)
  · rintro ⟨h2, h0, h1, h2'⟩
    refine ⟨by simp; omega, fun k hk => ?_⟩
    simp at hk
    match k with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | 2 => simpa using h2'

private theorem hasSubsliceAt_four_iff (n0 n1 n2 n3 : BitVec 8) (hay : List (BitVec 8)) (j : Nat) :
    hasSubsliceAt [n0, n1, n2, n3] hay j = true ↔
      ∃ (h3 : j + 3 < hay.length),
        hay[j]'(by omega) = n0 ∧ hay[j + 1]'(by omega) = n1 ∧
        hay[j + 2]'(by omega) = n2 ∧ hay[j + 3]'h3 = n3 := by
  rw [hasSubsliceAt_iff]
  constructor
  · rintro ⟨hle, hall⟩
    refine ⟨by simp at hle; omega, ?_, ?_, ?_, ?_⟩
    · simpa using hall 0 (by simp)
    · simpa using hall 1 (by simp)
    · simpa using hall 2 (by simp)
    · simpa using hall 3 (by simp)
  · rintro ⟨h3, h0, h1, h2, h3'⟩
    refine ⟨by simp; omega, fun k hk => ?_⟩
    simp at hk
    match k with
    | 0 => simpa using h0
    | 1 => simpa using h1
    | 2 => simpa using h2
    | 3 => simpa using h3'

private def pack2 (b0 b1 : BitVec 8) : BitVec 32 :=
  b1.zeroExtend 32 ||| (b0.zeroExtend 32 <<< 8)

private def pack3 (b0 b1 b2 : BitVec 8) : BitVec 32 :=
  (b2.zeroExtend 32 <<< 8) ||| (b1.zeroExtend 32 <<< 16) ||| (b0.zeroExtend 32 <<< 24)

private def pack4 (b0 b1 b2 b3 : BitVec 8) : BitVec 32 :=
  (b0.zeroExtend 32 <<< 24) ||| (b1.zeroExtend 32 <<< 16) |||
    (b2.zeroExtend 32 <<< 8) ||| b3.zeroExtend 32

private theorem bv32_trunc_zext64_bv8 (b : BitVec 8) :
    BitVec.truncate 32 (b.zeroExtend 64) = b.zeroExtend 32 := by bv_omega

private theorem bv32_trunc_zext64 (x : BitVec 32) :
    BitVec.truncate 32 (x.zeroExtend 64) = x := by bv_omega

private theorem pack2_eq_iff (a0 a1 b0 b1 : BitVec 8) :
    pack2 a0 a1 = pack2 b0 b1 ↔ a0 = b0 ∧ a1 = b1 := by
  unfold pack2
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getElem_eq; intro i hi
      have h' := congrArg (fun x : BitVec 32 => x[i + 8]'(by omega)) h
      simp [hi, show ¬(i + 8 < 8) by omega] at h'
      exact h'
    · apply BitVec.eq_of_getElem_eq; intro i hi
      have h' := congrArg (fun x : BitVec 32 => x[i]'(by omega)) h
      simp [hi] at h'
      exact h'
  · rintro ⟨rfl, rfl⟩; rfl

private theorem pack3_eq_iff (a0 a1 a2 b0 b1 b2 : BitVec 8) :
    pack3 a0 a1 a2 = pack3 b0 b1 b2 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 := by
  unfold pack3
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · apply BitVec.eq_of_getElem_eq; intro i hi
      have h' := congrArg (fun x : BitVec 32 => x[i + 24]'(by omega)) h
      simp [hi, show ¬(i + 24 < 24) by omega] at h'
      exact h'
    · apply BitVec.eq_of_getElem_eq; intro i hi
      have h' := congrArg (fun x : BitVec 32 => x[i + 16]'(by omega)) h
      simp [hi, show ¬(i + 16 < 16) by omega, show i + 16 < 24 by omega] at h'
      exact h'
    · apply BitVec.eq_of_getElem_eq; intro i hi
      have h' := congrArg (fun x : BitVec 32 => x[i + 8]'(by omega)) h
      simp [hi, show ¬(i + 8 < 8) by omega, show i + 8 < 16 by omega, show i + 8 < 24 by omega] at h'
      exact h'
  · rintro ⟨rfl, rfl, rfl⟩; rfl

private theorem pack4_eq_iff (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 8) :
    pack4 a0 a1 a2 a3 = pack4 b0 b1 b2 b3 ↔ a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  unfold pack4
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply BitVec.eq_of_getElem_eq; intro i hi
      have h' := congrArg (fun x : BitVec 32 => x[i + 24]'(by omega)) h
      simp [hi, show ¬(i + 24 < 8) by omega, show ¬(i + 24 < 24) by omega] at h'
      exact h'
    · apply BitVec.eq_of_getElem_eq; intro i hi
      have h' := congrArg (fun x : BitVec 32 => x[i + 16]'(by omega)) h
      simp [hi, show ¬(i + 16 < 8) by omega, show ¬(i + 16 < 16) by omega, show i + 16 < 24 by omega] at h'
      exact h'
    · apply BitVec.eq_of_getElem_eq; intro i hi
      have h' := congrArg (fun x : BitVec 32 => x[i + 8]'(by omega)) h
      simp [hi, show ¬(i + 8 < 8) by omega, show i + 8 < 16 by omega, show i + 8 < 24 by omega] at h'
      exact h'
    · apply BitVec.eq_of_getElem_eq; intro i hi
      have h' := congrArg (fun x : BitVec 32 => x[i]'(by omega)) h
      simp [hi, show i < 16 by omega, show i < 24 by omega] at h'
      exact h'
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem mask16_getLsbD (i : Fin 32) :
    (65535#32 : BitVec 32).getLsbD i.1 = decide (i.1 < 16) := by
  revert i; decide

private theorem pack2_shift (a b c : BitVec 8) :
    (c.zeroExtend 32 ||| (pack2 a b <<< 8)) &&& 65535#32 = pack2 b c := by
  unfold pack2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hm := mask16_getLsbD ⟨i, hi⟩
  dsimp only [BitVec.zeroExtend] at hm ⊢
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, hm]
  by_cases h8 : i < 8
  · simp [hi, h8, show i < 16 by omega]
  · by_cases h16 : i < 16
    · simp [hi, h8, h16, BitVec.getLsbD_of_ge c i (by omega), show i - 8 < 8 by omega]
    · simp [hi, h8, h16, BitVec.getLsbD_of_ge c i (by omega),
        BitVec.getLsbD_of_ge b (i - 8) (by omega)]

private theorem pack3_shift (a b c d : BitVec 8) :
    (d.zeroExtend 32 ||| pack3 a b c) <<< 8 = pack3 b c d := by
  unfold pack3
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [BitVec.zeroExtend]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [hi, h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [hi, h8, h16, show i < 24 by omega, show i - 8 < 8 by omega,
        show i - 8 < 16 by omega, show i - 8 < 24 by omega]
    · by_cases h24 : i < 24
      · simp [hi, h8, h16, h24, show ¬(i - 8 < 8) by omega,
          show i - 8 < 16 by omega, show i - 8 < 24 by omega, show i - 8 < 32 by omega,
          BitVec.getLsbD_of_ge d (i - 8) (by omega), show i - 8 - 8 = i - 16 by omega]
      · simp [hi, h8, h16, h24, show ¬(i - 8 < 8) by omega, show ¬(i - 8 < 16) by omega,
          show i - 8 < 24 by omega, show i - 8 < 32 by omega,
          BitVec.getLsbD_of_ge d (i - 8) (by omega), BitVec.getLsbD_of_ge c (i - 8 - 8) (by omega),
          BitVec.getLsbD_of_ge c (i - 16) (by omega), show i - 8 - 16 = i - 24 by omega]

private theorem pack4_shift (a b c d e : BitVec 8) :
    e.zeroExtend 32 ||| (pack4 a b c d <<< 8) = pack4 b c d e := by
  unfold pack4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  dsimp only [BitVec.zeroExtend]
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [hi, h8, show i < 16 by omega, show i < 24 by omega]
  · by_cases h16 : i < 16
    · simp [hi, h8, h16, show i < 24 by omega, BitVec.getLsbD_of_ge e i (by omega),
        show i - 8 < 8 by omega, show i - 8 < 16 by omega, show i - 8 < 24 by omega]
    · by_cases h24 : i < 24
      · simp [hi, h8, h16, h24, BitVec.getLsbD_of_ge e i (by omega),
          show ¬(i - 8 < 8) by omega, show i - 8 < 16 by omega, show i - 8 < 24 by omega,
          show i - 8 < 32 by omega, BitVec.getLsbD_of_ge d (i - 8) (by omega),
          show i - 8 - 8 = i - 16 by omega]
      · simp [hi, h8, h16, h24, BitVec.getLsbD_of_ge e i (by omega),
          show ¬(i - 8 < 8) by omega, show ¬(i - 8 < 16) by omega, show i - 8 < 24 by omega,
          show i - 8 < 32 by omega, BitVec.getLsbD_of_ge d (i - 8) (by omega),
          BitVec.getLsbD_of_ge c (i - 8 - 8) (by omega),
          BitVec.getLsbD_of_ge c (i - 16) (by omega), show i - 8 - 16 = i - 24 by omega]

private theorem take4_drop_eq {bs : List (BitVec 8)} {off : Nat} (h : off + 3 < bs.length) :
    (bs.drop off).take 4 =
      [bs[off]'(by omega), bs[off + 1]'(by omega), bs[off + 2]'(by omega), bs[off + 3]'h] := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi _
    simp only [List.length_take, List.length_drop, Nat.lt_min] at hi
    rw [List.getElem_take, List.getElem_drop]
    match i with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | 3 => simp

private theorem leBytes32_pack4_le (b0 b1 b2 b3 : BitVec 8) :
    AsmCore.leBytes32 (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
        (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)) = [b0, b1, b2, b3] := by
  unfold AsmCore.leBytes32
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [BitVec.zeroExtend]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp [hi, show i < 16 by omega, show i < 24 by omega, show i < 32 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [BitVec.zeroExtend]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp [hi, show ¬(8 + i < 8) by omega, show 8 + i < 16 by omega, show 8 + i < 24 by omega,
      show 8 + i < 32 by omega, show i < 32 by omega]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [BitVec.zeroExtend]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp [hi, show ¬(16 + i < 8) by omega, show ¬(16 + i < 16) by omega, show 16 + i < 24 by omega,
      show 16 + i < 32 by omega, show i < 32 by omega, BitVec.getLsbD_of_ge b0 (16 + i) (by omega),
      BitVec.getLsbD_of_ge b1 (16 + i - 8) (by omega)]
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    dsimp only [BitVec.zeroExtend]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    simp [hi, show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega, show ¬(24 + i < 24) by omega,
      show 24 + i < 32 by omega, show i < 32 by omega, BitVec.getLsbD_of_ge b0 (24 + i) (by omega),
      BitVec.getLsbD_of_ge b1 (24 + i - 8) (by omega), BitVec.getLsbD_of_ge b2 (24 + i - 16) (by omega)]

private theorem decodeLE_w32_four (b0 b1 b2 b3 : BitVec 8) :
    Val.decodeLE .w32 [b0, b1, b2, b3] =
      .int .w32 (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
        (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)) := by
  rw [← leBytes32_pack4_le b0 b1 b2 b3, ProofLib.V4.Tactics.val_decodeLE_w32]

private theorem bvBswap_w32_le (b0 b1 b2 b3 : BitVec 8) :
    bvBswap .w32 (b0.zeroExtend 32 ||| (b1.zeroExtend 32 <<< 8) |||
        (b2.zeroExtend 32 <<< 16) ||| (b3.zeroExtend 32 <<< 24)) = pack4 b0 b1 b2 b3 := by
  dsimp only [bvBswap, pack4, BitVec.zeroExtend, W.bits]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change i < 32 at hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  by_cases h8 : i < 8
  · simp [hi, h8, show i < 16 by omega, show i < 24 by omega,
      show ¬(24 + i < 8) by omega, show ¬(24 + i < 16) by omega, show ¬(24 + i < 24) by omega,
      show 24 + i < 32 by omega,
      BitVec.getLsbD_of_ge b0 (24 + i) (by omega), BitVec.getLsbD_of_ge b1 (24 + i - 8) (by omega),
      BitVec.getLsbD_of_ge b2 (24 + i - 16) (by omega)]
  · by_cases h16 : i < 16
    · simp [hi, h8, h16, show i < 24 by omega, show i - 8 < 8 by omega,
        show ¬(16 + (i - 8) < 8) by omega, show ¬(16 + (i - 8) < 16) by omega,
        show 16 + (i - 8) < 24 by omega, show 16 + (i - 8) < 32 by omega,
        BitVec.getLsbD_of_ge b0 (16 + (i - 8)) (by omega),
        BitVec.getLsbD_of_ge b1 (16 + (i - 8) - 8) (by omega),
        BitVec.getLsbD_of_ge b3 i (by omega)]
    · by_cases h24 : i < 24
      · simp [hi, h8, h16, h24, show ¬(i - 8 < 8) by omega,
          show i - 8 - 8 = i - 16 by omega, show i - 16 < 8 by omega,
          show ¬(8 + (i - 16) < 8) by omega, show 8 + (i - 16) < 16 by omega,
          show 8 + (i - 16) < 24 by omega, show 8 + (i - 16) < 32 by omega,
          show i - 16 < 32 by omega,
          BitVec.getLsbD_of_ge b3 i (by omega), BitVec.getLsbD_of_ge b2 (i - 8) (by omega)]
      · simp [hi, h8, h16, h24, show ¬(i - 8 < 8) by omega,
          show i - 8 - 8 = i - 16 by omega, show ¬(i - 16 < 8) by omega,
          show i - 16 - 8 = i - 24 by omega, show i - 24 < 8 by omega,
          show i - 24 < 16 by omega, show i - 24 < 24 by omega, show i - 24 < 32 by omega,
          BitVec.getLsbD_of_ge b3 i (by omega), BitVec.getLsbD_of_ge b2 (i - 8) (by omega),
          BitVec.getLsbD_of_ge b1 (i - 16) (by omega)]

private theorem bswap_decodeLE_w32 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (b0 b1 b2 b3 : BitVec 8) :
    evalCorePureOp symAddr ab tls (.zext .w32 .w64)
      [evalCorePureOp symAddr ab tls (.un .bswap .w32) [Val.decodeLE .w32 [b0, b1, b2, b3]]] =
    .int .w64 ((pack4 b0 b1 b2 b3).zeroExtend 64) := by
  rw [decodeLE_w32_four, ProofLib.Core.V5.evalCorePureOp_un_bswap, bvBswap_w32_le]
  rfl

private theorem bv64_add_sub_ofNat (base : BitVec 64) {pos k : Nat} (hk : k ≤ pos) :
    (base + BitVec.ofNat 64 pos) - BitVec.ofNat 64 k = base + BitVec.ofNat 64 (pos - k) := by
  have h1 : BitVec.ofNat 64 pos = BitVec.ofNat 64 (pos - k) + BitVec.ofNat 64 k := by
    rw [show pos = (pos - k) + k by omega]; bv_omega
  rw [h1]; bv_omega

end PureStrstr

/-! ## Machine Proof (`ProofLib V5` Tier 0 `MidProg`) -/

section MachineProof

private def strchrV4Spec (ptr c : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    V4CallSpec SepProp :=
  { cc := 1
    pre := fun args =>
      ⌜args = [.int .w64 ptr, .int .w64 c]⌝ ∗
      cstrPaddedPtsTo ptr dq s pad
    post := fun _ rets =>
      ⌜rets = [.int .w64 (match bytesFindIdx (s ++ [0#8]) (BitVec.truncate 8 c) with
        | some idx => ptr + BitVec.ofNat 64 idx
        | none => 0#64)]⌝ ∗
      cstrPaddedPtsTo ptr dq s pad }

private def twowayV4Spec (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8)) : V4CallSpec SepProp :=
  { cc := 1
    pre := fun args =>
      ⌜args = [.int .w64 hayPtr, .int .w64 needlePtr] ∧
        hayPtr ≠ 0#64 ∧
        0#8 ∉ hay ∧ 0#8 ∉ needle ∧
        1 ≤ needle.length ∧
        (needle.length ||| 63) ≤ 1 + hayTail.length ∧
        hayPtr.toNat + hay.length + 1 + hayTail.length ≤ 2 ^ 64 ∧
        needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail)
    post := fun _ rets =>
      ⌜rets = [.int .w64 (strstrPtr hayPtr needle hay)]⌝ ∗
      ptsTo hayPtr dqHay (hay ++ 0#8 :: hayTail) ∗
      ptsTo needlePtr dqNeedle (needle ++ 0#8 :: needleTail) }

private def strstrSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 0 => pl.symAddr "strchr"
  | 1 => pl.atomAddr twowayStrstrCanonAtomId
  | 2 => pl.atomAddr strstrCanonAtomId
  | _ => 0#64

private def strstrBaseEnv (pl : LinkPlacement) : Arm64EnvCtx :=
  { symAddr := strstrSymAddr pl
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
    callConvs := extraStrstr_ccTable }

private def strstrExt (pl : LinkPlacement) : Arm64EnvCtx :=
  ((strstrBaseEnv pl).withCallFam 0 1 (fun x : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) × List (BitVec 8) =>
      strchrV4Spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
    |>.withCallFam 1 1 (fun x : BitVec 64 × BitVec 64 × Dfrac × Dfrac ×
        List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × List (BitVec 8) =>
      twowayV4Spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2)

private def strstrProg : MidProg :=
  MidProg.add MidProg.empty 2 { fn := extraStrstr_l2, cc := 0 }

private def strstrPost (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needle needleTail : List (BitVec 8)) (rets : List Val) : SepProp :=
  ⌜rets = [.int .w64 (strstrPtr hayPtr needle hay)]⌝ ∗
  cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
  cstrPtsTo needlePtr dqNeedle needle needleTail

private def strstrCtx (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needle needleTail : List (BitVec 8)) : MidBlockCtx arm64V4Arch .erased where
  prog := strstrProg
  ext := strstrExt pl
  cfg := cfg
  onExit := onExit
  fn := extraStrstr_l2
  ab := ab
  post := strstrPost hayPtr needlePtr dqHay dqNeedle hay hayPad needle needleTail
  tailPost := strstrPost hayPtr needlePtr dqHay dqNeedle hay hayPad needle needleTail

local macro "clean_ops" : tactic =>
  `(tactic| conv =>
    arg 2; arg 7
    try simp only [L2.Fact.resolveAlias_nil, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.cons_append, Nat.reduceAdd])

local macro "clean_term" : tactic =>
  `(tactic| conv =>
    arg 2; arg 8
    try simp only [L2.Fact.resolveAlias_nil, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, Nat.reduceAdd])

local macro "clean_blk_args" : tactic =>
  `(tactic| conv =>
    arg 2; arg 11
    try simp only [envGetList, envGet, List.map_cons, List.map_nil,
      List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some])

private theorem load_u8_at {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hPull : P = (ptsTo base dq bs ∗ F))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLt : off < bs.length)
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit rest (.int .w8 (bs[off]'hLt) :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.load .w8 addrVar :: rest) env k :=
  wpOps_load_slice_u8_pulled_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit)
    hPull hAddr hLt hCont

private theorem load_u32_slice_at {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : SepProp}
    (hPull : P = (ptsTo base dq bs ∗ F))
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + 4 ≤ bs.length)
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit rest (Val.decodeLE .w32 ((bs.drop off).take 4) :: env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.load .w32 addrVar :: rest) env k :=
  wpOps_load_slice_pulled_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit)
    hPull hAddr hBound hCont

private theorem step_nil_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {env : List Val} {k : List Val → SepProp}
    (h : P ⊢ k env) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit [] env k :=
  ProofLib.V4.Tactics.wpOps_nil_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit) h

private theorem step_br_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {bid tgt : BlockId} {argVs : List VarId} {env vals : List Val}
    (hVals : envGetList env argVs = vals)
    (hCont : P ⊢ wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg fn ab post tailPost onExit tgt vals) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext bid
      (wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg fn ab post tailPost onExit)
      post tailPost (.br tgt argVs) env := by
  refine ProofLib.V4.Tactics.wpTerm_br_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit) ?_
  rw [hVals]; exact hCont

private theorem step_condBr_true_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {bid tBlk fBlk : BlockId} {condVar : VarId} {tArgs fArgs : List VarId} {env vals : List Val}
    (hCond : (envGet env condVar).asBool = true)
    (hVals : envGetList env tArgs = vals)
    (hCont : P ⊢ wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg fn ab post tailPost onExit tBlk vals) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext bid
      (wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg fn ab post tailPost onExit)
      post tailPost (.condBr condVar tBlk tArgs fBlk fArgs) env := by
  refine ProofLib.V4.Tactics.wpTerm_condBr_true_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit) hCond ?_
  rw [hVals]; exact hCont

private theorem step_condBr_false_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {bid tBlk fBlk : BlockId} {condVar : VarId} {tArgs fArgs : List VarId} {env vals : List Val}
    (hCond : (envGet env condVar).asBool = false)
    (hVals : envGetList env fArgs = vals)
    (hCont : P ⊢ wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg fn ab post tailPost onExit fBlk vals) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext bid
      (wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg fn ab post tailPost onExit)
      post tailPost (.condBr condVar tBlk tArgs fBlk fArgs) env := by
  refine ProofLib.V4.Tactics.wpTerm_condBr_false_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit) hCond ?_
  rw [hVals]; exact hCont

private theorem step_ret_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {bid : BlockId} {retVs : List VarId} {env vals : List Val}
    (hVals : envGetList env retVs = vals)
    (hCont : P ⊢ post vals) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext bid
      (wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg fn ab post tailPost onExit)
      post tailPost (.ret retVs) env := by
  refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := progArch arm64V4Arch .erased prog ext cfg onExit) ?_
  rw [hVals]; exact hCont

private theorem step_cmp_invert_erased {P : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {pred pred' : CmpPred} {w : W} {args : List VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp}
    (hPred : L2.cmpPredInvert pred = pred')
    (hCont : P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.pure (.cmp pred' w) args :: rest) env k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.pure (.cmp (L2.cmpPredInvert pred) w) args :: rest) env k := by
  rw [hPred]; exact hCont

private theorem call_ext_erased {P F : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env argVals : List Val} {k : List Val → SepProp}
    {spec : V4CallSpec SepProp}
    (hNone : prog.fns sym = none)
    (hExt : arm64V4Arch.hasCall ext sym cc spec)
    (hArgs : envGetList env argVars = argVals)
    (hPre : P ⊢ spec.pre argVals ∗ F)
    (hCont : ∀ rets : List Val,
      (spec.post argVals rets ∗ F) ⊢
      wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg ab onExit rest (rets.reverse ++ env) k) :
    P ⊢ wpOps (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
      ext cfg ab onExit (.call sym cc argVars :: rest) env k := by
  refine wpOps_midCall (A := arm64V4Arch) ?_
  rw [hArgs]
  exact wpProgCall_ext (A := arm64V4Arch) hNone hExt hPre hCont

private theorem tailCall_ext_erased {P F : SepProp} {prog : MidProg} {ext : Arm64EnvCtx}
    {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop}
    {bid : BlockId} {sym : SymId} {cc : CallConvId} {argVars : List VarId}
    {env argVals : List Val} {spec : V4CallSpec SepProp}
    (hNone : prog.fns sym = none)
    (hExt : arm64V4Arch.hasCall ext sym cc spec)
    (hArgs : envGetList env argVars = argVals)
    (hPre : P ⊢ spec.pre argVals ∗ F)
    (hPost : ∀ rets : List Val, (spec.post argVals rets ∗ F) ⊢ tailPost rets) :
    P ⊢ wpTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased ext bid
      (wpBlockTerm (progArch arm64V4Arch .erased prog ext cfg onExit) .erased
        ext cfg fn ab post tailPost onExit)
      post tailPost (.tailCall sym cc argVars) env := by
  refine wpTerm_midTailCall (A := arm64V4Arch) ?_
  rw [hArgs]
  exact wpProgCall_ext (A := arm64V4Arch) hNone hExt hPre hPost

private theorem strstr_has_strchr (pl : LinkPlacement)
    (ptr c : BitVec 64) (dq : Dfrac) (s pad : List (BitVec 8)) :
    arm64V4Arch.hasCall (strstrExt pl) 0 1 (strchrV4Spec ptr c dq s pad) := by
  change (strstrExt pl).calls 0 1 (strchrV4Spec ptr c dq s pad)
  simp only [strstrExt, Arm64EnvCtx.withCallFam]
  right; left
  exact ⟨trivial, trivial, (ptr, c, dq, s, pad), rfl⟩

private theorem strstr_has_twoway (pl : LinkPlacement)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayTail needle needleTail : List (BitVec 8)) :
    arm64V4Arch.hasCall (strstrExt pl) 1 1
      (twowayV4Spec hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail) := by
  change (strstrExt pl).calls 1 1
    (twowayV4Spec hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
  simp only [strstrExt, Arm64EnvCtx.withCallFam]
  left
  exact ⟨trivial, trivial, (hayPtr, needlePtr, dqHay, dqNeedle, hay, hayTail, needle, needleTail), rfl⟩

private theorem wpBlk_congr (ctx : MidBlockCtx arm64V4Arch .erased) {P : SepProp}
    {bid : BlockId} {args1 args2 : List Val} (h : args1 = args2)
    (hwp : P ⊢ ctx.wpBlk bid args2) : P ⊢ ctx.wpBlk bid args1 :=
  h ▸ hwp

private theorem bv64_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  bv_omega

private theorem bv8_zext32_ne_zero (b : BitVec 8) :
    (b.zeroExtend 32 != 0#32) = (b != 0#8) := by
  by_cases h : b = 0#8
  · subst h; rfl
  · rw [bne_iff_ne.mpr h, bne_iff_ne]
    intro h0; apply h; bv_omega

private theorem bv8_zext32_eq_zero (b : BitVec 8) :
    (b.zeroExtend 32 == 0#32) = (b == 0#8) := by
  by_cases h : b = 0#8
  · subst h; rfl
  · rw [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne]
    intro h0; apply h; bv_omega

private theorem bv8_trunc8_zext64 (b : BitVec 8) :
    BitVec.truncate 8 (b.zeroExtend 64) = b := by
  bv_omega

private theorem hay_getElem_lt {hay hayPad : List (BitVec 8)} {k : Nat} (hk : k < hay.length) :
    (hay ++ [0#8] ++ hayPad)[k]'(by simp; omega) = hay[k]'hk := by
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hk]

private theorem hay_getElem_eq_len {hay hayPad : List (BitVec 8)} {k : Nat} (hk : k = hay.length) :
    (hay ++ [0#8] ++ hayPad)[k]'(by simp; omega) = 0#8 := by
  subst hk; simp

private theorem strstr_twobyte_loop (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needleTail : List (BitVec 8))
    (n0 n1 : BitVec 8)
    (hhay0 : 0#8 ∉ hay)
    (hrepack : (ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad) ∗
      ptsTo needlePtr dqNeedle ([n0, n1] ++ [0#8] ++ needleTail)) ⊢
      (cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
        cstrPtsTo needlePtr dqNeedle [n0, n1] needleTail))
    (rem : Nat) :
    ∀ (pos : Nat) (hw : BitVec 32),
      1 ≤ pos → pos ≤ hay.length → hay.length - pos = rem →
      (∀ (hlt : pos < hay.length),
        hw = pack2 (hay[pos - 1]'(by omega)) (hay[pos]'hlt)) →
      (∀ j, j < pos - 1 → hasSubsliceAt [n0, n1] hay j = false) →
      (ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad) ∗
        ptsTo needlePtr dqNeedle ([n0, n1] ++ [0#8] ++ needleTail)) ⊢
      (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad [n0, n1] needleTail).wpBlk
        13 [.int .w64 (hw.zeroExtend 64),
            .int .w64 ((pack2 n0 n1).zeroExtend 64),
            .int .w64 (hayPtr + BitVec.ofNat 64 pos)] := by
  induction rem with
  | zero =>
    intro pos hw hpos1 hpos_le hrem _ hno
    have hpos_eq : pos = hay.length := by omega
    prog_enter; clean_ops
    refine load_u8_at (base := hayPtr) (dq := dqHay)
      (bs := hay ++ [0#8] ++ hayPad) (off := pos)
      (F := ptsTo needlePtr dqNeedle ([n0, n1] ++ [0#8] ++ needleTail))
      (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
    prog_pure_n 6
    refine step_nil_erased ?_; clean_term
    have hb0 : (hay ++ [0#8] ++ hayPad)[pos]'(by simp; omega) = 0#8 := hay_getElem_eq_len hpos_eq
    refine step_condBr_true_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hb0]; rfl) rfl ?_
    clean_blk_args
    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
    refine step_br_erased rfl ?_; clean_blk_args
    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
    refine step_ret_erased rfl ?_
    dsimp only [strstrCtx, strstrPost]
    rw [strstrPtr_eq_zero_of_no_match (bound := pos - 1) (by simp; omega) hno]
    exact pure_sepConj_intro_left rfl hrepack
  | succ rem' ih =>
    intro pos hw hpos1 hpos_le hrem hhw hno
    have hpos_lt : pos < hay.length := by omega
    have hb_nz : hay[pos]'hpos_lt ≠ 0#8 := fun h => hhay0 (h ▸ List.getElem_mem hpos_lt)
    have hb_eq : (hay ++ [0#8] ++ hayPad)[pos]'(by simp; omega) = hay[pos]'hpos_lt :=
      hay_getElem_lt hpos_lt
    prog_enter; clean_ops
    refine load_u8_at (base := hayPtr) (dq := dqHay)
      (bs := hay ++ [0#8] ++ hayPad) (off := pos)
      (F := ptsTo needlePtr dqNeedle ([n0, n1] ++ [0#8] ++ needleTail))
      (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
    prog_pure_n 6
    refine step_nil_erased ?_; clean_term
    refine step_condBr_false_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hb_eq, bv8_zext32_eq_zero, beq_eq_false_iff_ne]; exact hb_nz) rfl ?_
    clean_blk_args
    prog_enter; clean_ops
    refine step_nil_erased ?_; clean_term
    by_cases heq : pack2 n0 n1 = hw
    · refine step_condBr_true_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [heq]; simp) rfl ?_
      clean_blk_args
      prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
      try (refine step_br_erased rfl ?_; clean_blk_args; prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term)
      refine step_ret_erased rfl ?_
      dsimp only [strstrCtx, strstrPost]
      have hhw' := hhw hpos_lt
      rw [hhw', pack2_eq_iff] at heq
      have hmatch : hasSubsliceAt [n0, n1] hay (pos - 1) = true :=
        (hasSubsliceAt_two_iff n0 n1 hay (pos - 1)).mpr
          ⟨by omega, by simpa using heq.1.symm, by simpa [show pos - 1 + 1 = pos by omega] using heq.2.symm⟩
      rw [strstrPtr_eq_of_match hmatch hno,
        show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_sub_ofNat hayPtr hpos1]
      exact pure_sepConj_intro_left rfl hrepack
    · refine step_condBr_false_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [beq_eq_false_iff_ne]; exact heq) rfl ?_
      clean_blk_args
      prog_enter; clean_ops
      prog_pure_n 2
      refine load_u8_at (base := hayPtr) (dq := dqHay)
        (bs := hay ++ [0#8] ++ hayPad) (off := pos + 1)
        (F := ptsTo needlePtr dqNeedle ([n0, n1] ++ [0#8] ++ needleTail))
        (Entails.antisymm (by sep_perm) (by sep_perm))
        (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat])
        (by simp; omega) ?_
      prog_pure_n 8
      refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_; clean_blk_args
      have hno' : ∀ j, j < pos + 1 - 1 → hasSubsliceAt [n0, n1] hay j = false := by
        intro j hj
        by_cases hjp : j < pos - 1
        · exact hno j hjp
        · have hj_eq : j = pos - 1 := by omega
          subst hj_eq
          cases hm : hasSubsliceAt [n0, n1] hay (pos - 1) with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨_, hm0, hm1⟩ := (hasSubsliceAt_two_iff n0 n1 hay (pos - 1)).mp hm
            apply heq
            rw [hhw hpos_lt, pack2_eq_iff]
            exact ⟨hm0.symm, by simpa [show pos - 1 + 1 = pos by omega] using hm1.symm⟩
      let bnext := (hay ++ [0#8] ++ hayPad)[pos + 1]'(by simp; omega)
      let hw' : BitVec 32 := (bnext.zeroExtend 32 ||| (hw <<< 8)) &&& 65535#32
      refine wpBlk_congr
        (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad [n0, n1] needleTail)
        ?_ (ih (pos + 1) hw' (by omega) (by omega) (by omega) ?_ hno')
      · simp only [List.cons.injEq, and_true, true_and, hw', bnext]
        congr 1
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
      · intro hlt'
        dsimp only [hw', bnext]
        rw [hhw hpos_lt, hay_getElem_lt hlt', pack2_shift]
        simp [show pos + 1 - 1 = pos by omega]

private theorem strstr_threebyte_loop (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needleTail : List (BitVec 8))
    (n0 n1 n2 : BitVec 8)
    (hhay0 : 0#8 ∉ hay)
    (hrepack : (ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad) ∗
      ptsTo needlePtr dqNeedle ([n0, n1, n2] ++ [0#8] ++ needleTail)) ⊢
      (cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
        cstrPtsTo needlePtr dqNeedle [n0, n1, n2] needleTail))
    (rem : Nat) :
    ∀ (pos : Nat) (hw : BitVec 32),
      2 ≤ pos → pos ≤ hay.length → hay.length - pos = rem →
      (∀ (hlt : pos < hay.length),
        hw = pack3 (hay[pos - 2]'(by omega)) (hay[pos - 1]'(by omega)) (hay[pos]'hlt)) →
      (∀ j, j < pos - 2 → hasSubsliceAt [n0, n1, n2] hay j = false) →
      (ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad) ∗
        ptsTo needlePtr dqNeedle ([n0, n1, n2] ++ [0#8] ++ needleTail)) ⊢
      (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad [n0, n1, n2] needleTail).wpBlk
        18 [.int .w64 (hw.zeroExtend 64),
            .int .w64 (hayPtr + BitVec.ofNat 64 pos),
            .int .w64 ((pack3 n0 n1 n2).zeroExtend 64)] := by
  induction rem with
  | zero =>
    intro pos hw hpos2 hpos_le hrem _ hno
    have hpos_eq : pos = hay.length := by omega
    prog_enter; clean_ops
    refine load_u8_at (base := hayPtr) (dq := dqHay)
      (bs := hay ++ [0#8] ++ hayPad) (off := pos)
      (F := ptsTo needlePtr dqNeedle ([n0, n1, n2] ++ [0#8] ++ needleTail))
      (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
    prog_pure_n 6
    refine step_nil_erased ?_; clean_term
    have hb0 : (hay ++ [0#8] ++ hayPad)[pos]'(by simp; omega) = 0#8 := hay_getElem_eq_len hpos_eq
    refine step_condBr_true_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hb0]; rfl) rfl ?_
    clean_blk_args
    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
    refine step_br_erased rfl ?_; clean_blk_args
    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
    refine step_ret_erased rfl ?_
    dsimp only [strstrCtx, strstrPost]
    rw [strstrPtr_eq_zero_of_no_match (bound := pos - 2) (by simp; omega) hno]
    exact pure_sepConj_intro_left rfl hrepack
  | succ rem' ih =>
    intro pos hw hpos2 hpos_le hrem hhw hno
    have hpos_lt : pos < hay.length := by omega
    have hb_nz : hay[pos]'hpos_lt ≠ 0#8 := fun h => hhay0 (h ▸ List.getElem_mem hpos_lt)
    have hb_eq : (hay ++ [0#8] ++ hayPad)[pos]'(by simp; omega) = hay[pos]'hpos_lt :=
      hay_getElem_lt hpos_lt
    prog_enter; clean_ops
    refine load_u8_at (base := hayPtr) (dq := dqHay)
      (bs := hay ++ [0#8] ++ hayPad) (off := pos)
      (F := ptsTo needlePtr dqNeedle ([n0, n1, n2] ++ [0#8] ++ needleTail))
      (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
    prog_pure_n 6
    refine step_nil_erased ?_; clean_term
    refine step_condBr_false_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hb_eq, bv8_zext32_eq_zero, beq_eq_false_iff_ne]; exact hb_nz) rfl ?_
    clean_blk_args
    prog_enter; clean_ops
    refine step_nil_erased ?_; clean_term
    by_cases heq : pack3 n0 n1 n2 = hw
    · refine step_condBr_true_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [heq]; simp) rfl ?_
      clean_blk_args
      prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
      try (refine step_br_erased rfl ?_; clean_blk_args; prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term)
      refine step_ret_erased rfl ?_
      dsimp only [strstrCtx, strstrPost]
      have hhw' := hhw hpos_lt
      rw [hhw', pack3_eq_iff] at heq
      have hmatch : hasSubsliceAt [n0, n1, n2] hay (pos - 2) = true :=
        (hasSubsliceAt_three_iff n0 n1 n2 hay (pos - 2)).mpr
          ⟨by omega, by simpa using heq.1.symm,
            by simpa [show pos - 2 + 1 = pos - 1 by omega] using heq.2.1.symm,
            by simpa [show pos - 2 + 2 = pos by omega] using heq.2.2.symm⟩
      rw [strstrPtr_eq_of_match hmatch hno,
        show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_sub_ofNat hayPtr hpos2]
      exact pure_sepConj_intro_left rfl hrepack
    · refine step_condBr_false_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [beq_eq_false_iff_ne]; exact heq) rfl ?_
      clean_blk_args
      prog_enter; clean_ops
      prog_pure_n 2
      refine load_u8_at (base := hayPtr) (dq := dqHay)
        (bs := hay ++ [0#8] ++ hayPad) (off := pos + 1)
        (F := ptsTo needlePtr dqNeedle ([n0, n1, n2] ++ [0#8] ++ needleTail))
        (Entails.antisymm (by sep_perm) (by sep_perm))
        (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat])
        (by simp; omega) ?_
      prog_pure_n 6
      refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_; clean_blk_args
      have hno' : ∀ j, j < pos + 1 - 2 → hasSubsliceAt [n0, n1, n2] hay j = false := by
        intro j hj
        by_cases hjp : j < pos - 2
        · exact hno j hjp
        · have hj_eq : j = pos - 2 := by omega
          subst hj_eq
          cases hm : hasSubsliceAt [n0, n1, n2] hay (pos - 2) with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨_, hm0, hm1, hm2⟩ := (hasSubsliceAt_three_iff n0 n1 n2 hay (pos - 2)).mp hm
            apply heq
            rw [hhw hpos_lt, pack3_eq_iff]
            exact ⟨hm0.symm,
              by simpa [show pos - 2 + 1 = pos - 1 by omega] using hm1.symm,
              by simpa [show pos - 2 + 2 = pos by omega] using hm2.symm⟩
      let bnext := (hay ++ [0#8] ++ hayPad)[pos + 1]'(by simp; omega)
      let hw' : BitVec 32 := (bnext.zeroExtend 32 ||| hw) <<< 8
      refine wpBlk_congr
        (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad [n0, n1, n2] needleTail)
        ?_ (ih (pos + 1) hw' (by omega) (by omega) (by omega) ?_ hno')
      · simp only [List.cons.injEq, and_true, true_and, hw', bnext]
        congr 1
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
      · intro hlt'
        dsimp only [hw', bnext]
        rw [hhw hpos_lt, hay_getElem_lt hlt', pack3_shift]
        simp [show pos + 1 - 2 = pos - 1 by omega, show pos + 1 - 1 = pos by omega]

private theorem strstr_fourbyte_loop (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needleTail : List (BitVec 8))
    (n0 n1 n2 n3 : BitVec 8)
    (hhay0 : 0#8 ∉ hay)
    (hrepack : (ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad) ∗
      ptsTo needlePtr dqNeedle ([n0, n1, n2, n3] ++ [0#8] ++ needleTail)) ⊢
      (cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
        cstrPtsTo needlePtr dqNeedle [n0, n1, n2, n3] needleTail))
    (rem : Nat) :
    ∀ (pos : Nat) (hw : BitVec 32),
      3 ≤ pos → pos ≤ hay.length → hay.length - pos = rem →
      (∀ (hlt : pos < hay.length),
        hw = pack4 (hay[pos - 3]'(by omega)) (hay[pos - 2]'(by omega))
          (hay[pos - 1]'(by omega)) (hay[pos]'hlt)) →
      (∀ j, j < pos - 3 → hasSubsliceAt [n0, n1, n2, n3] hay j = false) →
      (ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad) ∗
        ptsTo needlePtr dqNeedle ([n0, n1, n2, n3] ++ [0#8] ++ needleTail)) ⊢
      (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad [n0, n1, n2, n3] needleTail).wpBlk
        22 [.int .w64 (hw.zeroExtend 64),
            .int .w64 (hayPtr + BitVec.ofNat 64 pos),
            .int .w64 ((pack4 n0 n1 n2 n3).zeroExtend 64)] := by
  induction rem with
  | zero =>
    intro pos hw hpos3 hpos_le hrem _ hno
    have hpos_eq : pos = hay.length := by omega
    prog_enter; clean_ops
    refine load_u8_at (base := hayPtr) (dq := dqHay)
      (bs := hay ++ [0#8] ++ hayPad) (off := pos)
      (F := ptsTo needlePtr dqNeedle ([n0, n1, n2, n3] ++ [0#8] ++ needleTail))
      (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
    prog_pure_n 6
    refine step_nil_erased ?_; clean_term
    have hb0 : (hay ++ [0#8] ++ hayPad)[pos]'(by simp; omega) = 0#8 := hay_getElem_eq_len hpos_eq
    refine step_condBr_true_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hb0]; rfl) rfl ?_
    clean_blk_args
    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
    refine step_br_erased rfl ?_; clean_blk_args
    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
    refine step_ret_erased rfl ?_
    dsimp only [strstrCtx, strstrPost]
    rw [strstrPtr_eq_zero_of_no_match (bound := pos - 3) (by simp; omega) hno]
    exact pure_sepConj_intro_left rfl hrepack
  | succ rem' ih =>
    intro pos hw hpos3 hpos_le hrem hhw hno
    have hpos_lt : pos < hay.length := by omega
    have hb_nz : hay[pos]'hpos_lt ≠ 0#8 := fun h => hhay0 (h ▸ List.getElem_mem hpos_lt)
    have hb_eq : (hay ++ [0#8] ++ hayPad)[pos]'(by simp; omega) = hay[pos]'hpos_lt :=
      hay_getElem_lt hpos_lt
    prog_enter; clean_ops
    refine load_u8_at (base := hayPtr) (dq := dqHay)
      (bs := hay ++ [0#8] ++ hayPad) (off := pos)
      (F := ptsTo needlePtr dqNeedle ([n0, n1, n2, n3] ++ [0#8] ++ needleTail))
      (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
    prog_pure_n 6
    refine step_nil_erased ?_; clean_term
    refine step_condBr_false_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hb_eq, bv8_zext32_eq_zero, beq_eq_false_iff_ne]; exact hb_nz) rfl ?_
    clean_blk_args
    prog_enter; clean_ops
    refine step_nil_erased ?_; clean_term
    by_cases heq : pack4 n0 n1 n2 n3 = hw
    · refine step_condBr_true_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [heq]; simp) rfl ?_
      clean_blk_args
      prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
      try (refine step_br_erased rfl ?_; clean_blk_args; prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term)
      refine step_ret_erased rfl ?_
      dsimp only [strstrCtx, strstrPost]
      have hhw' := hhw hpos_lt
      rw [hhw', pack4_eq_iff] at heq
      have hmatch : hasSubsliceAt [n0, n1, n2, n3] hay (pos - 3) = true :=
        (hasSubsliceAt_four_iff n0 n1 n2 n3 hay (pos - 3)).mpr
          ⟨by omega, by simpa using heq.1.symm,
            by simpa [show pos - 3 + 1 = pos - 2 by omega] using heq.2.1.symm,
            by simpa [show pos - 3 + 2 = pos - 1 by omega] using heq.2.2.1.symm,
            by simpa [show pos - 3 + 3 = pos by omega] using heq.2.2.2.symm⟩
      rw [strstrPtr_eq_of_match hmatch hno,
        show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, bv64_add_sub_ofNat hayPtr hpos3]
      exact pure_sepConj_intro_left rfl hrepack
    · refine step_condBr_false_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [beq_eq_false_iff_ne]; exact heq) rfl ?_
      clean_blk_args
      prog_enter; clean_ops
      prog_pure_n 2
      refine load_u8_at (base := hayPtr) (dq := dqHay)
        (bs := hay ++ [0#8] ++ hayPad) (off := pos + 1)
        (F := ptsTo needlePtr dqNeedle ([n0, n1, n2, n3] ++ [0#8] ++ needleTail))
        (Entails.antisymm (by sep_perm) (by sep_perm))
        (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat])
        (by simp; omega) ?_
      prog_pure_n 6
      refine step_nil_erased ?_; clean_term
      refine step_br_erased rfl ?_; clean_blk_args
      have hno' : ∀ j, j < pos + 1 - 3 → hasSubsliceAt [n0, n1, n2, n3] hay j = false := by
        intro j hj
        by_cases hjp : j < pos - 3
        · exact hno j hjp
        · have hj_eq : j = pos - 3 := by omega
          subst hj_eq
          cases hm : hasSubsliceAt [n0, n1, n2, n3] hay (pos - 3) with
          | false => rfl
          | true =>
            exfalso
            obtain ⟨_, hm0, hm1, hm2, hm3⟩ := (hasSubsliceAt_four_iff n0 n1 n2 n3 hay (pos - 3)).mp hm
            apply heq
            rw [hhw hpos_lt, pack4_eq_iff]
            exact ⟨hm0.symm,
              by simpa [show pos - 3 + 1 = pos - 2 by omega] using hm1.symm,
              by simpa [show pos - 3 + 2 = pos - 1 by omega] using hm2.symm,
              by simpa [show pos - 3 + 3 = pos by omega] using hm3.symm⟩
      let bnext := (hay ++ [0#8] ++ hayPad)[pos + 1]'(by simp; omega)
      let hw' : BitVec 32 := bnext.zeroExtend 32 ||| (hw <<< 8)
      refine wpBlk_congr
        (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad [n0, n1, n2, n3] needleTail)
        ?_ (ih (pos + 1) hw' (by omega) (by omega) (by omega) ?_ hno')
      · simp only [List.cons.injEq, and_true, true_and, hw', bnext]
        congr 1
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
      · intro hlt'
        dsimp only [hw', bnext]
        rw [hhw hpos_lt, hay_getElem_lt hlt', pack4_shift]
        simp [show pos + 1 - 3 = pos - 2 by omega, show pos + 1 - 2 = pos - 1 by omega,
          show pos + 1 - 1 = pos by omega]

private theorem strstr_blk0_wp (pl : LinkPlacement) (cfg : Arm64CallCfg)
    (onExit : ProcessOutcome → List (Effect arm64V4Arch.DivW) → Prop)
    (ab : AllocaId → BitVec 64)
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needle needleTail : List (BitVec 8))
    (hgrow : 5 ≤ needle.length → (needle.length ||| 63) ≤ 1 + hayPad.length) :
    (cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
      cstrPtsTo needlePtr dqNeedle needle needleTail) ⊢
    (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad needle needleTail).wpBlk
      0 [.int .w64 hayPtr, .int .w64 needlePtr] := by
  have hunpack : (cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
      cstrPtsTo needlePtr dqNeedle needle needleTail) ⊢
      (⌜hayPtr ≠ 0#64 ∧ 0#8 ∉ hay ∧ 7 ≤ hayPad.length ∧
        hayPtr.toNat + hay.length + 1 + hayPad.length ≤ 2 ^ 64 ∧
        0#8 ∉ needle ∧ needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
      ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad) ∗
      ptsTo needlePtr dqNeedle (needle ++ [0#8] ++ needleTail)) := by
    unfold cstrPaddedPtsTo cstrPtsTo
    refine Entails.trans (by sep_perm :
        ((⌜hayPtr ≠ 0#64 ∧ 0#8 ∉ hay ∧ 7 ≤ hayPad.length ∧
            hayPtr.toNat + hay.length + 1 + hayPad.length ≤ 2 ^ 64⌝ ∗
          ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad)) ∗
         (⌜0#8 ∉ needle ∧ needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
          ptsTo needlePtr dqNeedle (needle ++ [0#8] ++ needleTail))) ⊢
        (⌜hayPtr ≠ 0#64 ∧ 0#8 ∉ hay ∧ 7 ≤ hayPad.length ∧
            hayPtr.toNat + hay.length + 1 + hayPad.length ≤ 2 ^ 64⌝ ∗
         ⌜0#8 ∉ needle ∧ needlePtr.toNat + needle.length + 1 + needleTail.length ≤ 2 ^ 64⌝ ∗
          ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad) ∗
          ptsTo needlePtr dqNeedle (needle ++ [0#8] ++ needleTail))) ?_
    refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4⟩ => pure_sepConj_elim_left fun ⟨h5, h6⟩ => ?_
    exact pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6⟩ (Entails.refl _)
  refine Entails.trans hunpack (pure_sepConj_elim_left
    fun ⟨hhay_nz, hhay0, hpad7, hhay64, hnee0, hnee64⟩ => ?_)
  have hrepack : (ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad) ∗
      ptsTo needlePtr dqNeedle (needle ++ [0#8] ++ needleTail)) ⊢
      (cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
        cstrPtsTo needlePtr dqNeedle needle needleTail) := by
    unfold cstrPaddedPtsTo cstrPtsTo
    exact sepConj_mono (pure_sepConj_intro_left ⟨hhay_nz, hhay0, hpad7, hhay64⟩ (Entails.refl _))
      (pure_sepConj_intro_left ⟨hnee0, hnee64⟩ (Entails.refl _))
  prog_enter; clean_ops
  prog_pure_n 4
  refine load_u8_at (base := needlePtr) (dq := dqNeedle)
    (bs := needle ++ [0#8] ++ needleTail) (off := 0)
    (F := ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad))
    (Entails.antisymm (by sep_perm) (by sep_perm))
    (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some]
        exact (BitVec.add_zero _).symm)
    (by simp; omega) ?_
  prog_pure_n 4
  refine step_nil_erased ?_; clean_term
  cases needle with
  | nil =>
    have hn0 : (([] ++ [0#8] ++ needleTail)[0]'(by simp)) = 0#8 := rfl
    refine step_condBr_false_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hn0]; rfl) rfl ?_
    clean_blk_args
    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
    refine step_ret_erased rfl ?_
    dsimp only [strstrCtx, strstrPost]
    have hret0 : strstrPtr hayPtr [] hay = hayPtr := by
      simp [strstrPtr, findSubsliceIdx?_nil]
    rw [hret0]
    exact pure_sepConj_intro_left rfl hrepack
  | cons n0 nrest =>
    have hn0_nz : n0 ≠ 0#8 := fun h => hnee0 (h ▸ List.mem_cons_self)
    have hn0_eq : ((n0 :: nrest) ++ [0#8] ++ needleTail)[0]'(by simp) = n0 := rfl
    refine step_condBr_true_erased
      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [hn0_eq, bv8_zext32_ne_zero, bne_iff_ne]; exact hn0_nz) rfl ?_
    clean_blk_args
    prog_enter; clean_ops
    refine call_ext_erased (sym := 0) (cc := 1)
      (spec := strchrV4Spec hayPtr (n0.zeroExtend 64) dqHay hay hayPad)
      (argVals := [.int .w64 hayPtr, .int .w64 (n0.zeroExtend 64)])
      (F := ptsTo needlePtr dqNeedle ((n0 :: nrest) ++ [0#8] ++ needleTail))
      rfl (strstr_has_strchr pl _ _ _ _ _)
      (by dsimp only [envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some]
          rw [hn0_eq])
      (by
        unfold strchrV4Spec cstrPaddedPtsTo; dsimp only
        exact sepConj_mono (pure_sepConj_intro_left rfl
          (pure_sepConj_intro_left ⟨hhay_nz, hhay0, hpad7, hhay64⟩ (Entails.refl _))) (Entails.refl _))
      (fun rets => ?_)
    conv => arg 1; unfold strchrV4Spec cstrPaddedPtsTo; dsimp only
    conv => arg 1; rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun hrets => ?_
    subst hrets
    conv => arg 1; rw [AtomSep.sepConj_assoc]
    refine pure_sepConj_elim_left fun _ => ?_
    conv => arg 2; arg 8; dsimp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    prog_pure_n 4
    refine step_nil_erased ?_; clean_term
    have htr_n0 : BitVec.truncate 8 (n0.zeroExtend 64) = n0 := bv8_trunc8_zext64 n0
    have hfc := bytesFindIdx_cstr_of_nz (hay := hay) hn0_nz
    cases hfind : bytesFindIdx (hay ++ [0#8]) n0 with
    | none =>
      refine step_condBr_true_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [htr_n0, hfind]; rfl) rfl ?_
      clean_blk_args
      prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
      refine step_ret_erased rfl ?_
      dsimp only [strstrCtx, strstrPost]
      have hnone_all : ∀ j, hasSubsliceAt (n0 :: nrest) hay j = false := by
        intro j
        by_cases hj : j < hay.length
        · exact hasSubsliceAt_false_of_first_ne (by simp) hj (hfc.2 hfind j hj)
        · cases h : hasSubsliceAt (n0 :: nrest) hay j with
          | false => rfl
          | true => exfalso; obtain ⟨hle, _⟩ := (hasSubsliceAt_iff _ _ _).mp h; simp at hle; omega
      have hstr0 : strstrPtr hayPtr (n0 :: nrest) hay = 0#64 := by
        simp [strstrPtr, (findSubsliceIdx?_eq_none_iff _ _).mpr hnone_all]
      rw [hstr0]
      exact pure_sepConj_intro_left (by rw [htr_n0, hfind]; rfl) hrepack
    | some idx =>
      obtain ⟨hidx_lt, hhay_idx, hhay_pre⟩ := hfc.1 idx hfind
      have hno_before : ∀ j, j < idx → hasSubsliceAt (n0 :: nrest) hay j = false :=
        fun j hj => hasSubsliceAt_false_of_first_ne (by simp) (by omega) (hhay_pre j hj)
      have hres_nz : hayPtr + BitVec.ofNat 64 idx ≠ 0#64 := by
        intro h0
        have htoNat : (hayPtr + BitVec.ofNat 64 idx).toNat = 0 := by rw [h0]; rfl
        have hhp : 0 < hayPtr.toNat := by
          cases Nat.eq_zero_or_pos hayPtr.toNat with
          | inl h => exact absurd (BitVec.eq_of_toNat_eq h) hhay_nz
          | inr h => exact h
        have hsum : (hayPtr + BitVec.ofNat 64 idx).toNat = hayPtr.toNat + idx := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
              Nat.mod_eq_of_lt (by omega)]
        omega
      refine step_condBr_false_erased
        (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [htr_n0, hfind, beq_eq_false_iff_ne]; exact hres_nz) rfl ?_
      clean_blk_args
      refine wpBlk_congr (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad (n0 :: nrest) needleTail)
        (by rw [htr_n0, hfind]) ?_
      -- Helper: early return 0 when `hay.length - idx < (n0 :: nrest).length`
      have hshort_none : ∀ (hshort : hay.length < idx + (n0 :: nrest).length),
          strstrPtr hayPtr (n0 :: nrest) hay = 0#64 := by
        intro hshort
        have hall : ∀ j, hasSubsliceAt (n0 :: nrest) hay j = false := by
          intro j
          by_cases hj : j < idx
          · exact hno_before j hj
          · cases h : hasSubsliceAt (n0 :: nrest) hay j with
            | false => rfl
            | true => exfalso; obtain ⟨hle, _⟩ := (hasSubsliceAt_iff _ _ _).mp h; omega
        simp [strstrPtr, (findSubsliceIdx?_eq_none_iff _ _).mpr hall]
      -- `blk 2`: load `n[1]`
      prog_enter; clean_ops
      prog_pure_n 2
      refine load_u8_at (base := needlePtr) (dq := dqNeedle)
        (bs := (n0 :: nrest) ++ [0#8] ++ needleTail) (off := 1)
        (F := ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad))
        (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
      prog_pure_n 4
      refine step_nil_erased ?_; clean_term
      cases nrest with
      | nil =>
        have hn1 : (((n0 :: []) ++ [0#8] ++ needleTail)[1]'(by simp)) = 0#8 := rfl
        refine step_condBr_true_erased
          (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
              rw [hn1]; rfl) rfl ?_
        clean_blk_args
        prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
        refine step_ret_erased rfl ?_
        dsimp only [strstrCtx, strstrPost]
        have hm1 : hasSubsliceAt [n0] hay idx = true := by
          rw [hasSubsliceAt_iff]
          refine ⟨by simp; omega, fun k hk => ?_⟩
          have hk0 : k = 0 := by simp at hk; omega
          subst hk0; simpa using hhay_idx
        have hret1 : strstrPtr hayPtr [n0] hay = hayPtr + BitVec.ofNat 64 idx := by
          simp [strstrPtr, (findSubsliceIdx?_eq_some_iff [n0] hay idx).mpr ⟨hm1, hno_before⟩]
        rw [hret1]
        exact pure_sepConj_intro_left rfl hrepack
      | cons n1 nrest1 =>
        have hn1_nz : n1 ≠ 0#8 := fun h => hnee0 (by simp [h])
        have hn1_eq : ((n0 :: n1 :: nrest1) ++ [0#8] ++ needleTail)[1]'(by simp) = n1 := rfl
        refine step_condBr_false_erased
          (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
              rw [hn1_eq, bv8_zext32_eq_zero, beq_eq_false_iff_ne]; exact hn1_nz) rfl ?_
        clean_blk_args
        -- Check `h[idx + 1]`
        prog_enter; clean_ops
        prog_pure_n 2
        refine load_u8_at (base := hayPtr) (dq := dqHay)
          (bs := hay ++ [0#8] ++ hayPad) (off := idx + 1)
          (F := ptsTo needlePtr dqNeedle ((n0 :: n1 :: nrest1) ++ [0#8] ++ needleTail))
          (Entails.antisymm (by sep_perm) (by sep_perm))
          (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
              rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat])
          (by simp; omega) ?_
        prog_pure_n 4
        refine step_nil_erased ?_; clean_term
        by_cases hlen1 : idx + 1 = hay.length
        · have hh1 : (hay ++ [0#8] ++ hayPad)[idx + 1]'(by simp; omega) = 0#8 :=
            hay_getElem_eq_len hlen1
          refine step_condBr_true_erased
            (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                rw [hh1]; rfl) rfl ?_
          clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_br_erased rfl ?_; clean_blk_args
          prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
          refine step_ret_erased rfl ?_
          dsimp only [strstrCtx, strstrPost]
          rw [hshort_none (by simp; omega)]
          exact pure_sepConj_intro_left rfl hrepack
        · have hh1_lt : idx + 1 < hay.length := by omega
          have hh1_nz : hay[idx + 1]'hh1_lt ≠ 0#8 := fun h => hhay0 (h ▸ List.getElem_mem hh1_lt)
          have hh1_eq : (hay ++ [0#8] ++ hayPad)[idx + 1]'(by simp; omega) = hay[idx + 1]'hh1_lt :=
            hay_getElem_lt hh1_lt
          refine step_condBr_false_erased
            (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                rw [hh1_eq, bv8_zext32_eq_zero, beq_eq_false_iff_ne]; exact hh1_nz) rfl ?_
          clean_blk_args
          -- Load `n[2]`
          prog_enter; clean_ops
          prog_pure_n 2
          refine load_u8_at (base := needlePtr) (dq := dqNeedle)
            (bs := (n0 :: n1 :: nrest1) ++ [0#8] ++ needleTail) (off := 2)
            (F := ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad))
            (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
          prog_pure_n 4
          refine step_nil_erased ?_; clean_term
          cases nrest1 with
          | nil =>
            have hn2 : (((n0 :: n1 :: []) ++ [0#8] ++ needleTail)[2]'(by simp)) = 0#8 := rfl
            refine step_condBr_true_erased
              (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                  rw [hn2]; rfl) rfl ?_
            clean_blk_args
            -- 2-byte fast path!
            prog_enter; clean_ops
            refine load_u8_at (base := needlePtr) (dq := dqNeedle)
              (bs := (n0 :: n1 :: []) ++ [0#8] ++ needleTail) (off := 0)
              (F := ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad))
              (Entails.antisymm (by sep_perm) (by sep_perm))
              (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                  simp) (by simp) ?_
            prog_pure_n 2
            refine load_u8_at (base := hayPtr) (dq := dqHay)
              (bs := hay ++ [0#8] ++ hayPad) (off := idx)
              (F := ptsTo needlePtr dqNeedle ((n0 :: n1 :: []) ++ [0#8] ++ needleTail))
              (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
            prog_pure_n 12
            refine step_nil_erased ?_; clean_term
            refine step_br_erased rfl ?_; clean_blk_args
            refine wpBlk_congr
              (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad [n0, n1] needleTail)
              ?_ (strstr_twobyte_loop pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad needleTail
                n0 n1 hhay0 hrepack (hay.length - (idx + 1)) (idx + 1)
                (pack2 (hay[idx]'hidx_lt) (hay[idx + 1]'hh1_lt))
                (by omega) (by omega) rfl (fun _ => by simp) (by simpa using hno_before))
            simp only [List.cons.injEq, and_true]
            refine ⟨?_, ?_, ?_⟩
            · congr 2
              rw [hay_getElem_lt hidx_lt, hh1_eq, bv32_trunc_zext64_bv8]; rfl
            · congr 2
              rw [hn0_eq, hn1_eq, bv32_trunc_zext64_bv8]; rfl
            · congr 1
              rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
          | cons n2 nrest2 =>
            have hn2_nz : n2 ≠ 0#8 := fun h => hnee0 (by simp [h])
            have hn2_eq : ((n0 :: n1 :: n2 :: nrest2) ++ [0#8] ++ needleTail)[2]'(by simp) = n2 := rfl
            refine step_condBr_false_erased
              (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                  rw [hn2_eq, bv8_zext32_eq_zero, beq_eq_false_iff_ne]; exact hn2_nz) rfl ?_
            clean_blk_args
            -- Check `h[idx + 2]`
            prog_enter; clean_ops
            prog_pure_n 2
            refine load_u8_at (base := hayPtr) (dq := dqHay)
              (bs := hay ++ [0#8] ++ hayPad) (off := idx + 2)
              (F := ptsTo needlePtr dqNeedle ((n0 :: n1 :: n2 :: nrest2) ++ [0#8] ++ needleTail))
              (Entails.antisymm (by sep_perm) (by sep_perm))
              (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
                  rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat])
              (by simp; omega) ?_
            prog_pure_n 4
            refine step_nil_erased ?_; clean_term
            by_cases hlen2 : idx + 2 = hay.length
            · have hh2 : (hay ++ [0#8] ++ hayPad)[idx + 2]'(by simp; omega) = 0#8 :=
                hay_getElem_eq_len hlen2
              refine step_condBr_true_erased
                (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                    rw [hh2]; rfl) rfl ?_
              clean_blk_args
              prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
              refine step_br_erased rfl ?_; clean_blk_args
              prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
              refine step_ret_erased rfl ?_
              dsimp only [strstrCtx, strstrPost]
              rw [hshort_none (by simp; omega)]
              exact pure_sepConj_intro_left rfl hrepack
            · have hh2_lt : idx + 2 < hay.length := by omega
              have hh2_nz : hay[idx + 2]'hh2_lt ≠ 0#8 := fun h => hhay0 (h ▸ List.getElem_mem hh2_lt)
              have hh2_eq : (hay ++ [0#8] ++ hayPad)[idx + 2]'(by simp; omega) = hay[idx + 2]'hh2_lt :=
                hay_getElem_lt hh2_lt
              refine step_condBr_false_erased
                (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                    rw [hh2_eq, bv8_zext32_eq_zero, beq_eq_false_iff_ne]; exact hh2_nz) rfl ?_
              clean_blk_args
              -- Load `n[3]`
              prog_enter; clean_ops
              prog_pure_n 2
              refine load_u8_at (base := needlePtr) (dq := dqNeedle)
                (bs := (n0 :: n1 :: n2 :: nrest2) ++ [0#8] ++ needleTail) (off := 3)
                (F := ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad))
                (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
              prog_pure_n 4
              refine step_nil_erased ?_; clean_term
              cases nrest2 with
              | nil =>
                have hn3 : (((n0 :: n1 :: n2 :: []) ++ [0#8] ++ needleTail)[3]'(by simp)) = 0#8 := rfl
                refine step_condBr_true_erased
                  (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                      rw [hn3]; rfl) rfl ?_
                clean_blk_args
                -- 3-byte fast path!
                prog_enter; clean_ops
                prog_pure_n 3
                refine load_u8_at (base := needlePtr) (dq := dqNeedle)
                  (bs := (n0 :: n1 :: n2 :: []) ++ [0#8] ++ needleTail) (off := 0)
                  (F := ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad))
                  (Entails.antisymm (by sep_perm) (by sep_perm))
                  (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                      simp) (by simp) ?_
                prog_pure_n 6
                refine load_u8_at (base := hayPtr) (dq := dqHay)
                  (bs := hay ++ [0#8] ++ hayPad) (off := idx)
                  (F := ptsTo needlePtr dqNeedle ((n0 :: n1 :: n2 :: []) ++ [0#8] ++ needleTail))
                  (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
                prog_pure_n 17
                refine step_nil_erased ?_; clean_term
                refine step_br_erased rfl ?_; clean_blk_args
                refine wpBlk_congr
                  (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad [n0, n1, n2] needleTail)
                  ?_ (strstr_threebyte_loop pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad needleTail
                    n0 n1 n2 hhay0 hrepack (hay.length - (idx + 2)) (idx + 2)
                    (pack3 (hay[idx]'hidx_lt) (hay[idx + 1]'hh1_lt) (hay[idx + 2]'hh2_lt))
                    (by omega) (by omega) rfl
                    (fun _ => by simp [show idx + 2 - 2 = idx by omega, show idx + 2 - 1 = idx + 1 by omega])
                    (by simpa using hno_before))
                simp only [List.cons.injEq, and_true]
                refine ⟨?_, ?_, ?_⟩
                · congr 2
                  rw [hay_getElem_lt hidx_lt, hh1_eq, hh2_eq, bv32_trunc_zext64_bv8, bv32_trunc_zext64_bv8]; rfl
                · congr 1
                  rw [BitVec.add_assoc, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat]
                · congr 2
                  rw [hn0_eq, hn1_eq, hn2_eq, bv32_trunc_zext64_bv8, bv32_trunc_zext64_bv8]; rfl
              | cons n3 nrest3 =>
                have hn3_nz : n3 ≠ 0#8 := fun h => hnee0 (by simp [h])
                have hn3_eq : ((n0 :: n1 :: n2 :: n3 :: nrest3) ++ [0#8] ++ needleTail)[3]'(by simp) = n3 := rfl
                refine step_condBr_false_erased
                  (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                      rw [hn3_eq, bv8_zext32_eq_zero, beq_eq_false_iff_ne]; exact hn3_nz) rfl ?_
                clean_blk_args
                -- Check `h[idx + 3]`
                prog_enter; clean_ops
                prog_pure_n 2
                refine load_u8_at (base := hayPtr) (dq := dqHay)
                  (bs := hay ++ [0#8] ++ hayPad) (off := idx + 3)
                  (F := ptsTo needlePtr dqNeedle ((n0 :: n1 :: n2 :: n3 :: nrest3) ++ [0#8] ++ needleTail))
                  (Entails.antisymm (by sep_perm) (by sep_perm))
                  (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, Option.getD_some]
                      rw [BitVec.add_assoc, show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, bv64_add_ofNat])
                  (by simp; omega) ?_
                prog_pure_n 4
                refine step_nil_erased ?_; clean_term
                by_cases hlen3 : idx + 3 = hay.length
                · have hh3 : (hay ++ [0#8] ++ hayPad)[idx + 3]'(by simp; omega) = 0#8 :=
                    hay_getElem_eq_len hlen3
                  refine step_condBr_true_erased
                    (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                        rw [hh3]; rfl) rfl ?_
                  clean_blk_args
                  prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
                  refine step_br_erased rfl ?_; clean_blk_args
                  prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
                  refine step_ret_erased rfl ?_
                  dsimp only [strstrCtx, strstrPost]
                  rw [hshort_none (by simp; omega)]
                  exact pure_sepConj_intro_left rfl hrepack
                · have hh3_lt : idx + 3 < hay.length := by omega
                  have hh3_nz : hay[idx + 3]'hh3_lt ≠ 0#8 := fun h => hhay0 (h ▸ List.getElem_mem hh3_lt)
                  have hh3_eq : (hay ++ [0#8] ++ hayPad)[idx + 3]'(by simp; omega) = hay[idx + 3]'hh3_lt :=
                    hay_getElem_lt hh3_lt
                  refine step_condBr_false_erased
                    (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                        rw [hh3_eq, bv8_zext32_eq_zero, beq_eq_false_iff_ne]; exact hh3_nz) rfl ?_
                  clean_blk_args
                  -- Load `n[4]`
                  prog_enter; clean_ops
                  prog_pure_n 2
                  refine load_u8_at (base := needlePtr) (dq := dqNeedle)
                    (bs := (n0 :: n1 :: n2 :: n3 :: nrest3) ++ [0#8] ++ needleTail) (off := 4)
                    (F := ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad))
                    (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
                  prog_pure_n 4
                  refine step_nil_erased ?_; clean_term
                  cases nrest3 with
                  | nil =>
                    have hn4 : (((n0 :: n1 :: n2 :: n3 :: []) ++ [0#8] ++ needleTail)[4]'(by simp)) = 0#8 := rfl
                    refine step_condBr_true_erased
                      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                          rw [hn4]; rfl) rfl ?_
                    clean_blk_args
                    -- 4-byte fast path!
                    prog_enter; clean_ops
                    prog_pure_n 2
                    refine load_u32_slice_at (base := hayPtr) (dq := dqHay)
                      (bs := hay ++ [0#8] ++ hayPad) (off := idx)
                      (F := ptsTo needlePtr dqNeedle ((n0 :: n1 :: n2 :: n3 :: []) ++ [0#8] ++ needleTail))
                      (Entails.antisymm (by sep_perm) (by sep_perm)) rfl (by simp; omega) ?_
                    refine load_u32_slice_at (base := needlePtr) (dq := dqNeedle)
                      (bs := (n0 :: n1 :: n2 :: n3 :: []) ++ [0#8] ++ needleTail) (off := 0)
                      (F := ptsTo hayPtr dqHay (hay ++ [0#8] ++ hayPad))
                      (Entails.antisymm (by sep_perm) (by sep_perm))
                      (by dsimp only [envGet, Val.as64, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
                          simp) (by simp) ?_
                    prog_pure_n 4
                    refine step_nil_erased ?_; clean_term
                    refine step_br_erased rfl ?_; clean_blk_args
                    refine wpBlk_congr
                      (strstrCtx pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad [n0, n1, n2, n3] needleTail)
                      ?_ (strstr_fourbyte_loop pl cfg onExit ab hayPtr needlePtr dqHay dqNeedle hay hayPad needleTail
                        n0 n1 n2 n3 hhay0 hrepack (hay.length - (idx + 3)) (idx + 3)
                        (pack4 (hay[idx]'hidx_lt) (hay[idx + 1]'hh1_lt) (hay[idx + 2]'hh2_lt) (hay[idx + 3]'hh3_lt))
                        (by omega) (by omega) rfl
                        (fun _ => by simp [show idx + 3 - 3 = idx by omega, show idx + 3 - 2 = idx + 1 by omega,
                          show idx + 3 - 1 = idx + 2 by omega])
                        (by simpa using hno_before))
                    simp only [List.cons.injEq, and_true]
                    refine ⟨?_, ?_, ?_⟩
                    · rw [take4_drop_eq (by simp; omega), hay_getElem_lt hidx_lt, hh1_eq, hh2_eq, hh3_eq]
                      exact bswap_decodeLE_w32 _ _ _ _ _ _ _
                    · simp only [Val.int.injEq]
                      rw [BitVec.add_assoc, show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, bv64_add_ofNat]
                      simp
                    · rw [take4_drop_eq (by simp)]
                      exact bswap_decodeLE_w32 _ _ _ n0 n1 n2 n3
                  | cons n4 nrest4 =>
                    have hn4_nz : n4 ≠ 0#8 := fun h => hnee0 (by simp [h])
                    have hn4_eq : ((n0 :: n1 :: n2 :: n3 :: n4 :: nrest4) ++ [0#8] ++ needleTail)[4]'(by simp) = n4 := rfl
                    refine step_condBr_false_erased
                      (by dsimp only [envGet, Val.asBool, List.getD, List.getElem?_cons_zero, Option.getD_some]
                          rw [hn4_eq, bv8_zext32_eq_zero, beq_eq_false_iff_ne]; exact hn4_nz) rfl ?_
                    clean_blk_args
                    -- Tail-call `twoway_strstr(hayPtr + idx, needlePtr)`!
                    prog_enter; clean_ops; try prog_pure_n 64; refine step_nil_erased ?_; clean_term
                    let n5 := n0 :: n1 :: n2 :: n3 :: n4 :: nrest4
                    let allH := hay ++ [0#8] ++ hayPad
                    have hallH_len : allH.length = hay.length + 1 + hayPad.length := by simp [allH]; omega
                    have hspH := AtomSep.ptsTo_split_at (addr := hayPtr) (dq := dqHay) (bs := allH)
                      (n := idx) (by omega) (by omega)
                    have hdropH : allH.drop idx = hay.drop idx ++ 0#8 :: hayPad := by
                      dsimp only [allH]
                      rw [List.append_assoc, List.drop_append_of_le_length (by omega)]; rfl
                    have hdrop_len : (hay.drop idx).length = hay.length - idx := List.length_drop
                    have hdrop_0 : 0#8 ∉ hay.drop idx := fun hm => hhay0 (List.mem_of_mem_drop hm)
                    have hidx_nat : (hayPtr + BitVec.ofNat 64 idx).toNat = hayPtr.toNat + idx := by
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                          Nat.mod_eq_of_lt (by omega)]
                    have hnee_cons : n5 ++ [0#8] ++ needleTail = n5 ++ 0#8 :: needleTail := by
                      simp [List.append_assoc]
                    refine tailCall_ext_erased (sym := 1) (cc := 1)
                      (spec := twowayV4Spec (hayPtr + BitVec.ofNat 64 idx) needlePtr dqHay dqNeedle
                        (hay.drop idx) hayPad n5 needleTail)
                      (argVals := [.int .w64 (hayPtr + BitVec.ofNat 64 idx), .int .w64 needlePtr])
                      (F := ptsTo hayPtr dqHay (allH.take idx))
                      rfl (strstr_has_twoway pl _ _ _ _ _ _ _ _) rfl ?_ ?_
                    · unfold twowayV4Spec; dsimp only
                      have hpre : ([Val.int W.w64 (hayPtr + BitVec.ofNat 64 idx), Val.int W.w64 needlePtr] =
                            [.int .w64 (hayPtr + BitVec.ofNat 64 idx), .int .w64 needlePtr] ∧
                          hayPtr + BitVec.ofNat 64 idx ≠ 0#64 ∧
                          0#8 ∉ hay.drop idx ∧ 0#8 ∉ n5 ∧
                          1 ≤ n5.length ∧
                          (n5.length ||| 63) ≤ 1 + hayPad.length ∧
                          (hayPtr + BitVec.ofNat 64 idx).toNat + (hay.drop idx).length + 1 + hayPad.length ≤ 2 ^ 64 ∧
                          needlePtr.toNat + n5.length + 1 + needleTail.length ≤ 2 ^ 64) :=
                        ⟨rfl, hres_nz, hdrop_0, hnee0, by simp [n5], hgrow (by simp),
                          by rw [hidx_nat, hdrop_len]; omega, hnee64⟩
                      refine Entails.trans (by
                          show (ptsTo hayPtr dqHay allH ∗ ptsTo needlePtr dqNeedle (n5 ++ [0#8] ++ needleTail)) ⊢ _
                          rw [hspH, hdropH, hnee_cons]; sep_perm)
                        (sepConj_mono (pure_sepConj_intro_left hpre (Entails.refl _)) (Entails.refl _))
                    · intro rets
                      unfold twowayV4Spec; dsimp only
                      dsimp only [strstrCtx, strstrPost]
                      conv => arg 1; rw [AtomSep.sepConj_assoc]
                      refine pure_sepConj_elim_left fun hrets => ?_
                      subst hrets
                      rw [strstrPtr_drop_eq (by omega) hno_before]
                      refine pure_sepConj_intro_left rfl (Entails.trans ?_ hrepack)
                      show ((ptsTo (hayPtr + BitVec.ofNat 64 idx) dqHay (hay.drop idx ++ 0#8 :: hayPad) ∗
                          ptsTo needlePtr dqNeedle (n5 ++ 0#8 :: needleTail)) ∗
                          ptsTo hayPtr dqHay (allH.take idx)) ⊢
                        (ptsTo hayPtr dqHay allH ∗ ptsTo needlePtr dqNeedle (n5 ++ [0#8] ++ needleTail))
                      rw [hspH, hdropH, hnee_cons]
                      sep_perm

private def strstrStackOf : SymId → Nat
  | 0 => 64
  | 1 => 2192
  | 2 => 2224
  | _ => 0

private theorem strstr_ext_sound {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hStrchr : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strchr") ctx (strchrSpec ptr dq s pad))
    (hTwoway : ∀ hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail,
      AbiCallOk onExit (pl.atomAddr twowayStrstrCanonAtomId) ctx
        (twowayStrstrSpec hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)) :
    Arm64ExtSound onExit ctx (strstrExt pl) strstrStackOf .sysv := by
  have hbase : Arm64ExtSound onExit ctx (strstrBaseEnv pl) strstrStackOf .sysv := by
    intro s cId c sig sp hcalls; cases hcalls
  have hcc0 : (strstrBaseEnv pl).callConvs.lookup 1 = some (aapcs64CallConv 2 1 0 0 false) := by
    show extraStrstr_ccTable.lookup 1 = some (aapcs64CallConv 2 1 0 0 false); decide
  have hsig0 : callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) 64 .sysv =
      some (CallSig.c 2 1 64 .sysv) := rfl
  have hsig1 : callConvToCallSig? (aapcs64CallConv 2 1 0 0 false) 2192 .sysv =
      some (CallSig.c 2 1 2192 .sysv) := rfl
  have hStrchrC : ∀ ptr c dq s pad,
      AbiCallOk onExit (pl.symAddr "strchr") ctx
        { stackNeed := 64
          pre := fun rb => ⌜rb.x1 = c⌝ ∗ (strchrSpec ptr dq s pad).pre rb
          post := fun rb0 rb' => ⌜rb0.x1 = c⌝ ∗ (strchrSpec ptr dq s pad).post rb0 rb' } := by
    intro ptr c dq s pad
    rw [AbiCallOk.def_iff]
    intro rb cap hsp hcap
    refine Reaches.conseq (by sep_perm :
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ⌜rb.x1 = c⌝ ∗ (strchrSpec ptr dq s pad).pre rb) ⊢
        (⌜rb.x1 = c⌝ ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (strchrSpec ptr dq s pad).pre rb))
      (fun _ => Entails.refl _)
      (AtomSep.Reaches.pure_left fun hxc => ?_)
    have h := (AbiCallOk.def_iff.mp (hStrchr ptr dq s pad)) rb cap hsp hcap
    refine Reaches.conseq (Entails.refl _) (fun pc' => sepConj_mono_right _ (AtomSep.sepExists_elim fun rb' => ?_)) h
    refine Entails.trans ?_ (AtomSep.sepExists_intro _ rb')
    exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left hxc (Entails.refl _))))
  have h1 : Arm64ExtSound onExit ctx
      ((strstrBaseEnv pl).withCallFam 0 1 (fun x : BitVec 64 × BitVec 64 × Dfrac × List (BitVec 8) × List (BitVec 8) =>
        strchrV4Spec x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2))
      strstrStackOf .sysv := by
    refine arm64ExtSound_withCallFam hbase hcc0 hsig0 fun ⟨ptr, c, dq, s, pad⟩ => ?_
    refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl 64) ?_ ?_ (hStrchrC ptr c dq s pad)
    · intro rb
      have hargs : List.map abiValToValExact ((CallSig.c 2 1 64 .sysv).readArgs rb) =
          [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
      dsimp only [V4CallSpec.toCallSpec, strchrV4Spec, strchrSpec]
      rw [hargs]
      refine pure_sepConj_elim_left fun heq => ?_
      have ⟨hx0, hx1⟩ : rb.x0 = ptr ∧ rb.x1 = c := by simpa using heq
      exact pure_sepConj_intro_left hx1 (pure_sepConj_intro_left hx0 (Entails.refl _))
    · intro rb rb' _
      have hrets : List.map abiValToValExact ((CallSig.c 2 1 64 .sysv).readRets rb') =
          [.int .w64 rb'.x0] := rfl
      dsimp only [V4CallSpec.toCallSpec, strchrV4Spec, strchrSpec]
      rw [hrets]
      refine pure_sepConj_elim_left fun hxc => pure_sepConj_elim_left fun hret => ?_
      rw [hxc] at hret
      exact pure_sepConj_intro_left (congrArg (fun x => [Val.int .w64 x]) hret) (Entails.refl _)
  refine arm64ExtSound_withCallFam h1 hcc0 hsig1
    fun ⟨hayPtr, needlePtr, dqHay, dqNeedle, hay, hayTail, needle, needleTail⟩ => ?_
  refine fnSpecAt_of_abiCallOk_conseq (Nat.le_refl 2192) ?_ ?_
    (hTwoway hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)
  · intro rb
    have hargs : List.map abiValToValExact ((CallSig.c 2 1 2192 .sysv).readArgs rb) =
        [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
    dsimp only [V4CallSpec.toCallSpec, twowayV4Spec, twowayStrstrSpec]
    rw [hargs]
    refine pure_sepConj_elim_left fun ⟨heq, hrest⟩ => ?_
    have ⟨hx0, hx1⟩ : rb.x0 = hayPtr ∧ rb.x1 = needlePtr := by simpa using heq
    exact pure_sepConj_intro_left ⟨hx0, hx1, hrest⟩ (Entails.refl _)
  · intro rb rb' _
    have hrets : List.map abiValToValExact ((CallSig.c 2 1 2192 .sysv).readRets rb') =
        [.int .w64 rb'.x0] := rfl
    dsimp only [V4CallSpec.toCallSpec, twowayV4Spec, twowayStrstrSpec]
    rw [hrets]
    refine pure_sepConj_elim_left fun hret => ?_
    exact pure_sepConj_intro_left (congrArg (fun x => [Val.int .w64 x]) hret) (Entails.refl _)

private theorem strstr_prog_linked {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strstrCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strstrCanonAtom pl)
    (hStrchr : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strchr") ctx (strchrSpec ptr dq s pad))
    (hTwoway : ∀ hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail,
      AbiCallOk onExit (pl.atomAddr twowayStrstrCanonAtomId) ctx
        (twowayStrstrSpec hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail)) :
    Arm64ProgLinked onExit ctx strstrProg (strstrExt pl) strstrStackOf .sysv := by
  have hExt := strstr_ext_sound hStrchr hTwoway
  have hcc0 : (strstrExt pl).callConvs.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by
    show extraStrstr_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false); decide
  refine arm64ProgLinked_single hExt hcc0 fun envCtx hSym hInd hCc hCalls => ?_
  have hLower := extraStrstr_lowerSoundWith onExit pl ctx envCtx 2192
    (fun d => if d.sym == 0 then 64 else 2192)
    hCode hVen
    (fun d hd => by
      simp only [extraStrstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide)
    (fun desc calleeCc sig spec hmem hlk hsig hcall => by
      simp only [extraStrstr_hints, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · refine ⟨rfl, ?_⟩
        have hres := hCalls 0 1 calleeCc sig spec hlk hsig hcall
        simpa [strstrExt, strstrBaseEnv, strstrSymAddr, strstrStackOf,
          Arm64EnvCtx.withCallFam, LinkPlacement.resolveTarget] using hres
      · refine ⟨rfl, ?_⟩
        have hres := hCalls 1 1 calleeCc sig spec hlk hsig hcall
        simpa [strstrExt, strstrBaseEnv, strstrSymAddr, strstrStackOf,
          Arm64EnvCtx.withCallFam, LinkPlacement.resolveTarget] using hres)
  intro tp rb cap post tailPost hsp hcap
  obtain ⟨ab, _, hR⟩ := hLower tp rb cap post tailPost hsp (by
    have hf : extraStrstr_hints.frameSize + 2192 = 2224 := by decide
    rw [hf]; exact hcap)
  exact ⟨ab, hR⟩

/-- Canonical `CodeAtomLoaded` verification of `strstr` (`stackNeed := 2224`). -/
private theorem strstr_canon_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded strstrCanonAtom pl)
    (hVen : ctx ⊢ AtomVeneersLoaded strstrCanonAtom pl)
    (hStrchr : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strchr") ctx (strchrSpec ptr dq s pad))
    (hTwoway : ∀ hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail,
      AbiCallOk onExit (pl.atomAddr twowayStrstrCanonAtomId) ctx
        (twowayStrstrSpec hayPtr needlePtr dqHay dqNeedle hay hayTail needle needleTail))
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needle needleTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strstrCanonAtomId) ctx
      (strstrPaddedSpec hayPtr needlePtr dqHay dqNeedle hay hayPad needle needleTail) := by
  have hLinked := strstr_prog_linked hCode hVen hStrchr hTwoway
  have hcc0 : (strstrExt pl).callConvs.lookup 0 = some (aapcs64CallConv 2 1 0 0 false) := by
    show extraStrstr_ccTable.lookup 0 = some (aapcs64CallConv 2 1 0 0 false); decide
  change AbiCallOk onExit ((strstrExt pl).symAddr 2) ctx _ .sysv
  refine abiCallOk_of_wpProgCall_gpr (tp := 0#64) hLinked hcc0 (Nat.le_refl 2224)
    (fun xs =>
      ⌜xs = [hayPtr, needlePtr] ∧
        (5 ≤ needle.length → (needle.length ||| 63) ≤ 1 + hayPad.length)⌝ ∗
      cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
      cstrPtsTo needlePtr dqNeedle needle needleTail)
    (fun _ rs =>
      ⌜rs = [strstrPtr hayPtr needle hay]⌝ ∗
      cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
      cstrPtsTo needlePtr dqNeedle needle needleTail)
    (fun rb => by
      simp only [strstrPaddedSpec, aapcs64GprVals, List.cons.injEq, and_true]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hgrow⟩ => ?_
      exact pure_sepConj_intro_left ⟨⟨hx0, hx1⟩, hgrow⟩ (Entails.refl _))
    (fun rb rb' => by
      simp only [strstrPaddedSpec, aapcs64GprVals, List.cons.injEq, and_true]
      exact Entails.refl _)
    (fun xs hlen => ?_)
  refine Entails.trans (by sep_perm :
      (ctx ∗
        ⌜xs = [hayPtr, needlePtr] ∧
          (5 ≤ needle.length → (needle.length ||| 63) ≤ 1 + hayPad.length)⌝ ∗
        cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
        cstrPtsTo needlePtr dqNeedle needle needleTail) ⊢
      (⌜xs = [hayPtr, needlePtr] ∧
          (5 ≤ needle.length → (needle.length ||| 63) ≤ 1 + hayPad.length)⌝ ∗
        ctx ∗
        cstrPaddedPtsTo hayPtr dqHay hay hayPad ∗
        cstrPtsTo needlePtr dqNeedle needle needleTail))
    (pure_sepConj_elim_left fun ⟨hxs, hgrow⟩ => ?_)
  subst hxs
  refine Entails.trans (sepConj_mono (AtomSep.affine_elim ctx) (Entails.refl _)) ?_
  refine Entails.trans (by sep_perm : (emp ∗ _) ⊢ _) ?_
  refine wpProgCall_enter_noAllocas (A := arm64V4Arch) (sym := 2) (cc := 0)
    (mf := { fn := extraStrstr_l2, cc := 0 }) rfl rfl rfl fun ab _ => ?_
  have hwp := strstr_blk0_wp pl { tlsBase := 0#64 } (fun o _ => onExit o) ab
    hayPtr needlePtr dqHay dqNeedle hay hayPad needle needleTail hgrow
  refine Entails.trans hwp ?_
  change wpFnTerm (progArch arm64V4Arch .erased strstrProg (strstrExt pl) { tlsBase := 0#64 } (fun o _ => onExit o))
    .erased (strstrExt pl) { tlsBase := 0#64 } extraStrstr_l2 ab _ _ (fun o _ => onExit o) _ ⊢ _
  refine wpFnTerm_of_call_imp arm64V4Arch .erased (fun _ _ _ _ => Entails.refl _)
    (strstrExt pl) { tlsBase := 0#64 } extraStrstr_l2 ab (fun o _ => onExit o)
    (fun rets => ?_) (fun rets => ?_) _
  · dsimp only [strstrCtx, strstrPost]
    refine pure_sepConj_elim_left fun hrets => ?_
    subst hrets
    simp only [Bridges.matchGprList]
    exact pure_sepConj_intro_left trivial (Entails.refl _)
  · dsimp only [strstrCtx, strstrPost]
    refine pure_sepConj_elim_left fun hrets => ?_
    subst hrets
    simp only [Bridges.matchGprList]
    exact pure_sepConj_intro_left trivial (Entails.refl _)

end MachineProof

public section

/-- Template-remapped `CodeAtomLoaded` verification of `strstr` (`strstrPaddedSpec`,
    `stackNeed := 2224`) for any `strstrAtom`/`twowayAtom`/`rodataAtom` matching their canonical
    templates under `idMap`. -/
public theorem strstr_padded_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {idMap : AtomId → AtomId}
    {strstrAtom twowayAtom : CodeAtom} {rodataAtom : ObjDataAtom}
    (hMatchStrstr : matchesCodeAtomTemplate idMap strstrCanonAtom strstrAtom = true)
    (hMatchTwoway : matchesCodeAtomTemplate idMap twowayStrstrCanonAtom twowayAtom = true)
    (hMatchRodata : matchesRODataAtomTemplate idMap strstrRodataCanonAtom rodataAtom = true)
    (hStrstr : ctx ⊢ CodeAtomLoaded strstrAtom pl)
    (hNoVenStrstr : ∀ off, pl.veneerAt strstrAtom.id off = none)
    (hTwoway : ctx ⊢ CodeAtomLoaded twowayAtom pl)
    (hNoVenTwoway : ∀ off, pl.veneerAt twowayAtom.id off = none)
    (hRodata : ctx ⊢ RODataAtomLoaded rodataAtom pl)
    (hStrchr : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strchr") ctx (strchrSpec ptr dq s pad))
    (hMemcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hMemchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr dq bs))
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needle needleTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strstrAtom.id) ctx
      (strstrPaddedSpec hayPtr needlePtr dqHay dqNeedle hay hayPad needle needleTail) := by
  let pl' := remapAtomPlacement idMap pl
  have hAddrStrstr : pl'.atomAddr strstrCanonAtomId = pl.atomAddr strstrAtom.id :=
    remapAtomPlacement_atomAddr hMatchStrstr
  have hAddrTwoway : pl'.atomAddr twowayStrstrCanonAtomId = pl.atomAddr twowayAtom.id :=
    remapAtomPlacement_atomAddr hMatchTwoway
  have hCode' : ctx ⊢ CodeAtomLoaded strstrCanonAtom pl' :=
    Entails.trans hStrstr (codeAtomLoaded_of_matchesCodeAtomTemplate hMatchStrstr)
  have hVen' : ctx ⊢ AtomVeneersLoaded strstrCanonAtom pl' :=
    Entails.trans (AtomSep.affine_elim ctx)
      (AtomSep.ABI.V2.atomVeneersLoaded_of_noVeneers fun off => by
        rw [remapAtomPlacement_veneerAt hMatchStrstr off]; exact hNoVenStrstr off)
  have hTwoway' : ∀ hP nP dqH dqN h hT n nT,
      AbiCallOk onExit (pl'.atomAddr twowayStrstrCanonAtomId) ctx
        (twowayStrstrSpec hP nP dqH dqN h hT n nT) := by
    intro hP nP dqH dqN h hT n nT
    rw [hAddrTwoway]
    exact twowayStrstr_codeAtom_ok hMatchTwoway hMatchRodata hTwoway hNoVenTwoway hRodata
      hMemcmp hMemchr hP nP dqH dqN h hT n nT
  rw [← hAddrStrstr]
  exact strstr_canon_ok (pl := pl') hCode' hVen' hStrchr hTwoway'
    hayPtr needlePtr dqHay dqNeedle hay hayPad needle needleTail

/-- Template-remapped `CodeAtomLoaded` verification of `strstr` (`strstrSpec`,
    `stackNeed := 2224`). -/
public theorem strstr_codeAtom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {idMap : AtomId → AtomId}
    {strstrAtom twowayAtom : CodeAtom} {rodataAtom : ObjDataAtom}
    (hMatchStrstr : matchesCodeAtomTemplate idMap strstrCanonAtom strstrAtom = true)
    (hMatchTwoway : matchesCodeAtomTemplate idMap twowayStrstrCanonAtom twowayAtom = true)
    (hMatchRodata : matchesRODataAtomTemplate idMap strstrRodataCanonAtom rodataAtom = true)
    (hStrstr : ctx ⊢ CodeAtomLoaded strstrAtom pl)
    (hNoVenStrstr : ∀ off, pl.veneerAt strstrAtom.id off = none)
    (hTwoway : ctx ⊢ CodeAtomLoaded twowayAtom pl)
    (hNoVenTwoway : ∀ off, pl.veneerAt twowayAtom.id off = none)
    (hRodata : ctx ⊢ RODataAtomLoaded rodataAtom pl)
    (hStrchr : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strchr") ctx (strchrSpec ptr dq s pad))
    (hMemcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hMemchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr dq bs))
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needle : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr strstrAtom.id) ctx
      (strstrSpec hayPtr needlePtr dqHay dqNeedle hay hayPad needle) :=
  strstr_padded_codeAtom_ok hMatchStrstr hMatchTwoway hMatchRodata
    hStrstr hNoVenStrstr hTwoway hNoVenTwoway hRodata hStrchr hMemcmp hMemchr
    hayPtr needlePtr dqHay dqNeedle hay hayPad needle []

/-- Symbol-addressed verification of `strstr` (`strstrPaddedSpec`, `stackNeed := 2224`). -/
public theorem strstr_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {idMap : AtomId → AtomId}
    {strstrAtom twowayAtom : CodeAtom} {rodataAtom : ObjDataAtom}
    (hsym : pl.symAddr "strstr" = pl.atomAddr strstrAtom.id)
    (hMatchStrstr : matchesCodeAtomTemplate idMap strstrCanonAtom strstrAtom = true)
    (hMatchTwoway : matchesCodeAtomTemplate idMap twowayStrstrCanonAtom twowayAtom = true)
    (hMatchRodata : matchesRODataAtomTemplate idMap strstrRodataCanonAtom rodataAtom = true)
    (hStrstr : ctx ⊢ CodeAtomLoaded strstrAtom pl)
    (hNoVenStrstr : ∀ off, pl.veneerAt strstrAtom.id off = none)
    (hTwoway : ctx ⊢ CodeAtomLoaded twowayAtom pl)
    (hNoVenTwoway : ∀ off, pl.veneerAt twowayAtom.id off = none)
    (hRodata : ctx ⊢ RODataAtomLoaded rodataAtom pl)
    (hStrchr : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strchr") ctx (strchrSpec ptr dq s pad))
    (hMemcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hMemchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr dq bs))
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needle needleTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strstr") ctx
      (strstrPaddedSpec hayPtr needlePtr dqHay dqNeedle hay hayPad needle needleTail) := by
  rw [hsym]
  exact strstr_padded_codeAtom_ok hMatchStrstr hMatchTwoway hMatchRodata
    hStrstr hNoVenStrstr hTwoway hNoVenTwoway hRodata hStrchr hMemcmp hMemchr
    hayPtr needlePtr dqHay dqNeedle hay hayPad needle needleTail

/-- Symbol-addressed verification of `strstr` (`strstrSpec`, `stackNeed := 2224`). -/
public theorem strstr_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {idMap : AtomId → AtomId}
    {strstrAtom twowayAtom : CodeAtom} {rodataAtom : ObjDataAtom}
    (hsym : pl.symAddr "strstr" = pl.atomAddr strstrAtom.id)
    (hMatchStrstr : matchesCodeAtomTemplate idMap strstrCanonAtom strstrAtom = true)
    (hMatchTwoway : matchesCodeAtomTemplate idMap twowayStrstrCanonAtom twowayAtom = true)
    (hMatchRodata : matchesRODataAtomTemplate idMap strstrRodataCanonAtom rodataAtom = true)
    (hStrstr : ctx ⊢ CodeAtomLoaded strstrAtom pl)
    (hNoVenStrstr : ∀ off, pl.veneerAt strstrAtom.id off = none)
    (hTwoway : ctx ⊢ CodeAtomLoaded twowayAtom pl)
    (hNoVenTwoway : ∀ off, pl.veneerAt twowayAtom.id off = none)
    (hRodata : ctx ⊢ RODataAtomLoaded rodataAtom pl)
    (hStrchr : ∀ ptr dq s pad,
      AbiCallOk onExit (pl.symAddr "strchr") ctx (strchrSpec ptr dq s pad))
    (hMemcmp : ∀ p1 p2 dq1 dq2 bs1 bs2,
      AbiCallOk onExit (pl.symAddr "memcmp") ctx (memcmpSpec p1 p2 dq1 dq2 bs1 bs2))
    (hMemchr : ∀ ptr dq bs,
      AbiCallOk onExit (pl.symAddr "memchr") ctx (memchrSpec ptr dq bs))
    (hayPtr needlePtr : BitVec 64) (dqHay dqNeedle : Dfrac)
    (hay hayPad needle : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strstr") ctx
      (strstrSpec hayPtr needlePtr dqHay dqNeedle hay hayPad needle) :=
  strstr_padded_codeAtom_sym_ok hsym hMatchStrstr hMatchTwoway hMatchRodata
    hStrstr hNoVenStrstr hTwoway hNoVenTwoway hRodata hStrchr hMemcmp hMemchr
    hayPtr needlePtr dqHay dqNeedle hay hayPad needle []

end

end VerifiedLibraries.MuslRust.Extra
