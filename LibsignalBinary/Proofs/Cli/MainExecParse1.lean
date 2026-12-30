/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Runtime.Defs

/-!
# `libsignal-cli` `main` `argv` UTF-8 & Slice-Descriptor Invariants (`Cli.MainExecParse1`)

Defines printable-ASCII UTF-8 validation (`utf8Validate_eq_none_of_ascii`,
`printableAsciiArg_bytesOfString`, `argvFitsInitialStack_count_and_len`), geometric growth-step
counting (`remArgvGrowSteps`), persistent `CliArgvCstrsOwn`, flat slice-descriptor byte images
(`sliceDescsBytes`), and `MainCstrBufOwn` / `MainStrVecOwn` heap ownership for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse1

open Arm64 ProofLib
open Arm64.Process (bytesOfString)
open AtomSep (
  SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_elim_left sepConj_elim_right
)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack)
open LibsignalBinary.Proofs.Runtime.Defs (
  cstrPaddedPtsTo utf8StepChar utf8ValidateAux utf8Validate
)

/-! ## 1. Printable ASCII, `utf8Validate`, & Growth-Step Arithmetic -/

private theorem utf8ValidateAux_eq_none_of_ascii :
    ∀ (bs : List (BitVec 8)) (idx : Nat),
      (∀ b ∈ bs, b.toNat < 128) → utf8ValidateAux idx bs = none
  | [], _, _ => by unfold utf8ValidateAux; rfl
  | b :: rest, idx, hasc => by
    have hb : b.toNat < 0x80 := hasc b List.mem_cons_self
    have hrest : ∀ x ∈ rest, x.toNat < 128 := fun x hx => hasc x (List.mem_cons_of_mem b hx)
    unfold utf8ValidateAux utf8StepChar
    simp only [hb, ↓reduceIte]
    exact utf8ValidateAux_eq_none_of_ascii rest (idx + 1) hrest

theorem utf8Validate_eq_none_of_ascii {bs : List (BitVec 8)}
    (hasc : ∀ b ∈ bs, b.toNat < 128) : utf8Validate bs = none :=
  utf8ValidateAux_eq_none_of_ascii bs 0 hasc

theorem printableAsciiArg_bytesOfString {s : String} (hs : PrintableAsciiArg s) :
    let bs := bytesOfString s
    1 ≤ bs.length ∧
    bs.length = s.length ∧
    0#8 ∉ bs ∧
    (∀ b ∈ bs, b.toNat < 128) ∧
    utf8Validate bs = none := by
  rcases hs with ⟨hne, hchars⟩
  have hlen : (bytesOfString s).length = s.length := by
    simp only [bytesOfString, List.length_map]
    exact String.length_toList
  have hpos : 1 ≤ (bytesOfString s).length := by
    rw [hlen]
    exact Nat.pos_of_ne_zero fun h0 => hne (String.ext_iff.mpr (List.eq_nil_of_length_eq_zero h0))
  have hasc : ∀ b ∈ bytesOfString s, b.toNat < 128 := by
    intro b hb
    simp only [bytesOfString, List.mem_map] at hb
    rcases hb with ⟨c, hc, rfl⟩
    have ⟨_, hlt⟩ := hchars c hc
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hlt
  have hnonul : 0#8 ∉ bytesOfString s := by
    intro hmem
    simp only [bytesOfString, List.mem_map] at hmem
    rcases hmem with ⟨c, hc, heq⟩
    have ⟨hgt, hlt⟩ := hchars c hc
    have htn : (BitVec.ofNat 8 c.toNat).toNat = 0 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at htn
    omega
  exact ⟨hpos, hlen, hnonul, hasc, utf8Validate_eq_none_of_ascii hasc⟩

theorem argvFitsInitialStack_count_and_len {argv : List String}
    (hfit : ArgvFitsInitialStack argv) :
    argv.length ≤ 2048 ∧ ∀ a ∈ argv, (bytesOfString a).length ≤ 16384 := by
  unfold ArgvFitsInitialStack at hfit
  have hsum_ge : ∀ xs : List String, 9 * xs.length ≤ (xs.map fun a => a.length + 1 + 8).sum := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have hcnt := hsum_ge argv
  refine ⟨by omega, fun a ha => ?_⟩
  have hmem_le : ∀ xs : List String, a ∈ xs →
      a.length + 9 ≤ (xs.map fun x => x.length + 1 + 8).sum := by
    intro xs hmem; induction xs with
    | nil => cases hmem
    | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hmem with rfl | hr
      · omega
      · have := ih hr; omega
  have ha_le := hmem_le argv ha
  simp only [bytesOfString, List.length_map, String.length_toList]
  omega

/-- Remaining geometric `do_reserve` capacity-doubling steps from `cap` up to `maxLen ≤ 2048`. -/
@[expose] def remArgvGrowSteps (maxLen cap : Nat) : Nat :=
  (if cap < maxLen ∧ cap < 2048 then 1 else 0) +
  (if cap < maxLen ∧ cap < 1024 then 1 else 0) +
  (if cap < maxLen ∧ cap < 512 then 1 else 0) +
  (if cap < maxLen ∧ cap < 256 then 1 else 0) +
  (if cap < maxLen ∧ cap < 128 then 1 else 0) +
  (if cap < maxLen ∧ cap < 64 then 1 else 0) +
  (if cap < maxLen ∧ cap < 32 then 1 else 0) +
  (if cap < maxLen ∧ cap < 16 then 1 else 0) +
  (if cap < maxLen ∧ cap < 8 then 1 else 0)

theorem remArgvGrowSteps_four_of_le_four {n : Nat} (hle : n ≤ 4) :
    remArgvGrowSteps n 4 = 0 := by
  unfold remArgvGrowSteps
  have h : ¬ (4 < n) := by omega
  simp [h]

theorem remArgvGrowSteps_le_nine (maxLen cap : Nat) : remArgvGrowSteps maxLen cap ≤ 9 := by
  have ind1 : ∀ P : Prop, [Decidable P] → (if P then 1 else 0) ≤ 1 := fun _ _ => by split <;> omega
  unfold remArgvGrowSteps
  have i1 := ind1 (cap < maxLen ∧ cap < 2048); have i2 := ind1 (cap < maxLen ∧ cap < 1024)
  have i3 := ind1 (cap < maxLen ∧ cap < 512); have i4 := ind1 (cap < maxLen ∧ cap < 256)
  have i5 := ind1 (cap < maxLen ∧ cap < 128); have i6 := ind1 (cap < maxLen ∧ cap < 64)
  have i7 := ind1 (cap < maxLen ∧ cap < 32); have i8 := ind1 (cap < maxLen ∧ cap < 16)
  have i9 := ind1 (cap < maxLen ∧ cap < 8)
  omega

theorem remArgvGrowSteps_step {maxLen cap newCap : Nat}
    (hmax : maxLen ≤ 2048) (h4 : 4 ≤ cap) (hlt : cap < maxLen) (hdbl : 2 * cap ≤ newCap) :
    remArgvGrowSteps maxLen newCap + 1 ≤ remArgvGrowSteps maxLen cap := by
  have anti : ∀ t, (if newCap < maxLen ∧ newCap < t then 1 else 0) ≤
      (if cap < maxLen ∧ cap < t then 1 else 0) := fun t => by split <;> split <;> omega
  have strict : ∀ t, cap < t → t ≤ newCap →
      (if newCap < maxLen ∧ newCap < t then 1 else 0) + 1 ≤
        (if cap < maxLen ∧ cap < t then 1 else 0) := by
    intro t hct htn
    have hc1 : cap < maxLen ∧ cap < t := ⟨hlt, hct⟩
    have hc2 : ¬ (newCap < maxLen ∧ newCap < t) := by omega
    simp [hc1, hc2]
  have m1 := anti 2048; have m2 := anti 1024; have m3 := anti 512
  have m4 := anti 256; have m5 := anti 128; have m6 := anti 64
  have m7 := anti 32; have m8 := anti 16; have m9 := anti 8
  unfold remArgvGrowSteps
  have hcross :
      (cap < 2048 ∧ 2048 ≤ newCap) ∨ (cap < 1024 ∧ 1024 ≤ newCap) ∨
      (cap < 512 ∧ 512 ≤ newCap) ∨ (cap < 256 ∧ 256 ≤ newCap) ∨
      (cap < 128 ∧ 128 ≤ newCap) ∨ (cap < 64 ∧ 64 ≤ newCap) ∨
      (cap < 32 ∧ 32 ≤ newCap) ∨ (cap < 16 ∧ 16 ≤ newCap) ∨
      (cap < 8 ∧ 8 ≤ newCap) := by omega
  rcases hcross with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
    (have s := strict _ a b; omega)

/-! ## 2. Persistent `CliArgvCstrsOwn` & Slice-Descriptor Buffers -/

/-- Persistent `.discarded` ownership of an `argv` pointer slice paired with explicit `(argPtr, arg)`
descriptors (`cstrPaddedPtsTo` with `≥ 7` trailing bytes for musl `strlen`). -/
@[expose] def CliArgvCstrsOwn (argvPtr : BitVec 64) :
    List (BitVec 64 × List (BitVec 8)) → SepProp
  | [] => emp
  | (argPtr, arg) :: rest =>
    (∃ₛ pad : List (BitVec 8),
      ptsToU64 argvPtr .discarded argPtr ∗
      cstrPaddedPtsTo argPtr .discarded arg pad) ∗
    CliArgvCstrsOwn (argvPtr + 8#64) rest

instance instSepPersistentCliArgvCstrsOwn (argvPtr : BitVec 64)
    (pairs : List (BitVec 64 × List (BitVec 8))) :
    SepPersistent (CliArgvCstrsOwn argvPtr pairs) := by
  induction pairs generalizing argvPtr with
  | nil => unfold CliArgvCstrsOwn; infer_instance
  | cons p rest ih =>
    rcases p with ⟨argPtr, arg⟩
    have _ := ih (argvPtr + 8#64)
    unfold CliArgvCstrsOwn
    infer_instance

theorem cliArgvCstrsOwn_getElem {argvPtr : BitVec 64}
    {pairs : List (BitVec 64 × List (BitVec 8))} {k : Nat}
    (hk : k < pairs.length)
    (hbnd : argvPtr.toNat + 8 * pairs.length ≤ 2 ^ 64) :
    CliArgvCstrsOwn argvPtr pairs ⊢
      ∃ₛ pad : List (BitVec 8),
        ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * k)) .discarded pairs[k].1 ∗
        cstrPaddedPtsTo pairs[k].1 .discarded pairs[k].2 pad := by
  induction pairs generalizing argvPtr k with
  | nil => cases hk
  | cons p rest ih =>
    rcases p with ⟨argPtr, arg⟩
    cases k with
    | zero =>
      unfold CliArgvCstrsOwn
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      exact sepConj_elim_left _ _
    | succ j =>
      unfold CliArgvCstrsOwn
      have hj : j < rest.length := Nat.lt_of_succ_lt_succ hk
      have hbnd' : (argvPtr + 8#64).toNat + 8 * rest.length ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hbnd
        rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        omega
      have haddr : (argvPtr + 8#64) + BitVec.ofNat 64 (8 * j) =
          argvPtr + BitVec.ofNat 64 (8 * (j + 1)) := by
        rw [BitVec.add_assoc]
        congr 1
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      simp only [List.getElem_cons_succ]
      rw [← haddr]
      exact Entails.trans (sepConj_elim_right _ _) (ih hj hbnd')

theorem cliArgvCstrsOwn_slice_ptsTo {argvPtr : BitVec 64}
    {pairs : List (BitVec 64 × List (BitVec 8))} {k : Nat}
    (hk : k < pairs.length)
    (hbnd : argvPtr.toNat + 8 * pairs.length ≤ 2 ^ 64) :
    CliArgvCstrsOwn argvPtr pairs ⊢
      ⌜pairs[k].1 ≠ 0#64 ∧ 0#8 ∉ pairs[k].2 ∧
        pairs[k].1.toNat + pairs[k].2.length < 2 ^ 64⌝ ∗
      ptsTo pairs[k].1 .discarded pairs[k].2 := by
  refine Entails.trans (cliArgvCstrsOwn_getElem hk hbnd) ?_
  apply sepExists_elim; intro pad
  unfold cstrPaddedPtsTo
  refine Entails.trans (sepConj_elim_right _ _) ?_
  apply pure_sepConj_elim_left; intro ⟨hnz, hnn, hpad, hp_bnd⟩
  refine pure_sepConj_intro_left ⟨hnz, hnn, by omega⟩ ?_
  rw [List.append_assoc, ptsTo_append (by simp; omega)]
  exact sepConj_elim_left _ _

/-- Flat 16-byte `(ptr, len)` slice-descriptor byte image used by both `cstrBuf` and `Vec<&str>`. -/
@[expose] def sliceDescsBytes (pairs : List (BitVec 64 × List (BitVec 8))) : List (BitVec 8) :=
  pairs.flatMap fun (p, s) => leBytes64 p ++ leBytes64 (BitVec.ofNat 64 s.length)

@[simp] theorem sliceDescsBytes_nil : sliceDescsBytes [] = [] := rfl

@[simp] theorem sliceDescsBytes_cons (p : BitVec 64) (s : List (BitVec 8))
    (rest : List (BitVec 64 × List (BitVec 8))) :
    sliceDescsBytes ((p, s) :: rest) =
      leBytes64 p ++ leBytes64 (BitVec.ofNat 64 s.length) ++ sliceDescsBytes rest := by
  simp [sliceDescsBytes, List.append_assoc]

theorem sliceDescsBytes_append (xs ys : List (BitVec 64 × List (BitVec 8))) :
    sliceDescsBytes (xs ++ ys) = sliceDescsBytes xs ++ sliceDescsBytes ys := by
  simp [sliceDescsBytes, List.flatMap_append]

@[simp] theorem sliceDescsBytes_length (pairs : List (BitVec 64 × List (BitVec 8))) :
    (sliceDescsBytes pairs).length = 16 * pairs.length := by
  induction pairs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨ptr, s⟩
    simp only [sliceDescsBytes_cons, List.length_append, List.length_cons, ih]
    have h1 : (leBytes64 ptr).length = 8 := rfl
    have h2 : (leBytes64 (BitVec.ofNat 64 s.length)).length = 8 := rfl
    omega

theorem sliceDescsBytes_take_succ (pairs : List (BitVec 64 × List (BitVec 8)))
    {k : Nat} (hk : k < pairs.length) :
    sliceDescsBytes (pairs.take (k + 1)) =
      sliceDescsBytes (pairs.take k) ++
        (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)) := by
  rw [List.take_succ_eq_append_getElem hk, sliceDescsBytes_append]
  rcases pairs[k] with ⟨p, s⟩
  simp [sliceDescsBytes]

/-- Heap buffer holding the `16 * pairs.length`-byte `strlen` descriptor array (`x19`, `x24`). -/
@[expose] def MainCstrBufOwn (block : BitVec 64 → Nat → SepProp)
    (cstrBufPtr : BitVec 64) (pairs : List (BitVec 64 × List (BitVec 8))) : SepProp :=
  if pairs.isEmpty then
    ⌜cstrBufPtr = 8#64⌝
  else
    ⌜cstrBufPtr ≠ 0#64 ∧ cstrBufPtr.toNat % 16 = 0 ∧
      cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64⌝ ∗
    ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗
    block cstrBufPtr (16 * pairs.length)

/-- Heap buffer holding the `Vec<&str>` descriptor buffer (`x20 = strBufPtr`, `x23 = strCap`). -/
@[expose] def MainStrVecOwn (block : BitVec 64 → Nat → SepProp)
    (strCap : Nat) (strBufPtr : BitVec 64) (pairs : List (BitVec 64 × List (BitVec 8))) : SepProp :=
  if pairs.isEmpty then
    ⌜strCap = 0 ∧ strBufPtr = 8#64⌝
  else
    ⌜4 ≤ strCap ∧ pairs.length ≤ strCap ∧ strCap ≤ 4096 ∧
      strBufPtr ≠ 0#64 ∧ strBufPtr.toNat % 16 = 0 ∧
      strBufPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
    ptsTo strBufPtr .full (sliceDescsBytes pairs) ∗
    ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pairs.length)) (16 * (strCap - pairs.length)) ∗
    block strBufPtr (16 * strCap)

theorem mainCstrBufOwn_dealloc (block : BitVec 64 → Nat → SepProp)
    {cstrBufPtr : BitVec 64} {pairs : List (BitVec 64 × List (BitVec 8))}
    (hne : pairs.isEmpty = false) :
    MainCstrBufOwn block cstrBufPtr pairs ⊢
      |==> (⌜cstrBufPtr ≠ 0#64⌝ ∗
        ptsToUninit cstrBufPtr (16 * pairs.length) ∗
        block cstrBufPtr (16 * pairs.length)) := by
  unfold MainCstrBufOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  apply pure_sepConj_elim_left; intro ⟨hnz, _, _⟩
  have hlen : (sliceDescsBytes pairs).length = 16 * pairs.length := sliceDescsBytes_length pairs
  rw [← hlen]
  refine Entails.trans ?_ (AtomSep.bupd_mono (pure_sepConj_intro_left hnz Entails.rfl))
  sep_frame

theorem mainStrVecOwn_dealloc (block : BitVec 64 → Nat → SepProp)
    {strCap : Nat} {strBufPtr : BitVec 64} {pairs : List (BitVec 64 × List (BitVec 8))}
    (hne : pairs.isEmpty = false) :
    MainStrVecOwn block strCap strBufPtr pairs ⊢
      |==> (⌜strBufPtr ≠ 0#64 ∧ 4 ≤ strCap ∧ strCap ≤ 4096⌝ ∗
        ptsToUninit strBufPtr (16 * strCap) ∗
        block strBufPtr (16 * strCap)) := by
  unfold MainStrVecOwn
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  apply pure_sepConj_elim_left; intro ⟨h4, hle, hmax, hnz, _, _⟩
  have hlen : (sliceDescsBytes pairs).length = 16 * pairs.length := sliceDescsBytes_length pairs
  have hmerge : ptsToUninit strBufPtr (16 * strCap) =
      (ptsToUninit strBufPtr (sliceDescsBytes pairs).length ∗
        ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * pairs.length))
          (16 * (strCap - pairs.length))) := by
    rw [hlen]
    have heq : 16 * strCap = 16 * pairs.length + 16 * (strCap - pairs.length) := by omega
    rw [heq]
    exact AtomSep.ptsToUninit_add (addr := strBufPtr)
      (m := 16 * pairs.length) (n := 16 * (strCap - pairs.length)) (by omega)
  rw [hmerge, AtomSep.sepConj_assoc]
  refine Entails.trans ?_
    (AtomSep.bupd_mono (pure_sepConj_intro_left ⟨hnz, h4, hmax⟩ Entails.rfl))
  sep_frame

end LibsignalBinary.Proofs.Cli.MainExecParse1
