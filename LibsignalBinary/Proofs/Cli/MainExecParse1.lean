/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.ParseAlloc -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecDefs
import GeneratedLean.CliAtoms

/-!
# `libsignal-cli` `main` Prologue & `argv` Collection (`Cli.MainExecParse1`)

Proves:
1. Printable-ASCII UTF-8 validation (`utf8Validate (bytesOfString s) = none`) and initial-stack
   `ExecveStackLayout` extraction to persistent `CliArgvCstrsOwn`,
2. `mainAtom` prologue (`+0x00..+0xa0`), `strlen` loop (`+0xa4..+0xc0`), initial `from_utf8` +
   `Vec<&str>` allocation (`+0xc0..+0x114`), and geometric `from_utf8` + `do_reserve` push loop
   (`+0x120..+0x2f0`), unifying all `0 ≤ args.length ≤ 2048` into `MainVecCollected` at
   `if args.length = 2 then +0x2f4 else +0x1b0` in
   [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParse1

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open Carbon (
  SepProp SepPersistent Dfrac Entails AbiCallOk CodeAtomLoaded MachineRegs StackBelow Reaches
  emp ptsTo ptsToU64 ptsToUninit regsOwn
  ptsTo_append sepExists_elim
  pure_sepConj_elim_left pure_sepConj_intro_left
  sepConj_mono_left sepConj_elim_left sepConj_elim_right
  pers_dup
)
open Carbon.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (
  MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund
)
open VerifiedLibraries.RustStd (
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  doReserveGrowSpec doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  rawVecGrowCapGen rawVecGrowCapGen_ge_double
)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack)
open LibsignalBinary.Proofs.Runtime.Defs (
  cstrPaddedPtsTo strlenPaddedSpec_frameX16 strlenPaddedSpec_frameX30
  utf8StepChar utf8ValidateAux utf8Validate FromUtf8ResultOwn
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
)
open LibsignalBinary.Proofs.Cli.Base (CliLoadedCtx)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliHrmLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_hrm cliAllLoadedCtx_to_parse)
open LibsignalBinary.Proofs.Cli.IoDefs (
  IO_STEP_PHYS IO_STEP_SLOTS
  reaches_inspect_regs reaches_extract_pure
  bv_add_nat64
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (cliDoReserveAtom cli_do_reserve_grow_atom_ok)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  MainCalleeDeps MainSimdPreserved mainSimdPreserved_refl mainSimdPreserved_trans
  mainSimdPreserved_of_cs mainStackNeed
)
open LibsignalBinary.Generated.Cli (mainAtom)

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rdlAllocSpec_frameX16 rdlAllocSpec_frameX30
  strlenPaddedSpec_frameX16 strlenPaddedSpec_frameX30
  fromUtf8Spec_frameX16 fromUtf8Spec_frameX30
  doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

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
  refine Entails.trans ?_ (Carbon.bupd_mono (pure_sepConj_intro_left hnz Entails.rfl))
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
    exact Carbon.ptsToUninit_add (addr := strBufPtr)
      (m := 16 * pairs.length) (n := 16 * (strCap - pairs.length)) (by omega)
  rw [hmerge, Carbon.sepConj_assoc]
  refine Entails.trans ?_
    (Carbon.bupd_mono (pure_sepConj_intro_left ⟨hnz, h4, hmax⟩ Entails.rfl))
  sep_frame

/-! ## 3. `main` `strlen` Loop (`+0xa4..+0xc0`), Push Loop (`+0x120..+0x2dc`), & Entry (`+0x00`) -/

theorem main_strlen_loop {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {argvPtr cstrBufPtr spF : BitVec 64}
    {pairs : List (BitVec 64 × List (BitVec 8))}
    {rest : SepProp} {post : BitVec 64 → SepProp}
    (hspF_al : spF.toNat % 16 = 0)
    (hn_le : pairs.length ≤ 2048)
    (hargv_bnd : argvPtr.toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hcstr_bnd : cstrBufPtr.toNat + 16 * pairs.length ≤ 2 ^ 64)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn argvPtr pairs) :
    ∀ (k : Nat) (rb : MachineRegs),
      k < pairs.length →
      rb.sp = spF →
      rb.x19 = cstrBufPtr →
      rb.x21 = argvPtr →
      rb.x22 = cstrBufPtr + BitVec.ofNat 64 (16 * k) →
      rb.x23 = BitVec.ofNat 64 pairs.length →
      rb.x24 = BitVec.ofNat 64 pairs.length →
      rb.x25 = BitVec.ofNat 64 k →
      (∀ rbOut : MachineRegs,
        rbOut.sp = spF →
        rbOut.x19 = cstrBufPtr →
        rbOut.x22 = cstrBufPtr + BitVec.ofNat 64 (16 * pairs.length) →
        rbOut.x24 = BitVec.ofNat 64 pairs.length →
        rbOut.x25 = BitVec.ofNat 64 pairs.length →
        rbOut.x29 = rb.x29 →
        MainSimdPreserved rb rbOut →
        Reaches onExit (pl.atomAddr mainAtom.id + 0xc0#64)
          (ctx ∗ regsOwn rbOut ∗ StackBelow spF 64 ∗
            ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗ rest) post) →
      Reaches onExit (pl.atomAddr mainAtom.id + 0xa4#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF 64 ∗
          ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take k)) ∗
          ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * (pairs.length - k)) ∗
          rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl :=
    Entails.trans (cliAllLoadedCtx_to_hrm deps.loadedCtx)
      (by unfold CliHrmLoadedCtx CliLoadedCtx; sep_cancel)
  have hven_ac := deps.placement.hrm.no_veneers mainAtom.id 0xac
  intro k
  induction hrem : pairs.length - k generalizing k with
  | zero => intro _ hlt; omega
  | succ d ih =>
    intro rb hlt hsp h19 h21 h22 h23 h24 h25 hk
    have hget_ctx := Entails.trans hctx_argv (cliArgvCstrsOwn_getElem hlt hargv_bnd)
    refine Reaches.mono_pre
      (P' := ∃ₛ pad : List (BitVec 8),
          ctx ∗ regsOwn rb ∗ StackBelow spF 64 ∗
          ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take k)) ∗
          ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * (pairs.length - k)) ∗
          ptsToU64 (argvPtr + BitVec.ofNat 64 (8 * k)) .discarded pairs[k].1 ∗
          cstrPaddedPtsTo pairs[k].1 .discarded pairs[k].2 pad ∗
          rest)
      (by
        rw [hrem]
        conv_lhs => rw [pers_dup ctx, Carbon.sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _ hget_ctx) ?_
        rw [Carbon.sepExists_sepConj_left]
        exact Carbon.sepExists_mono fun pad => by sep_perm) ?_
    refine Reaches.exists_left fun pad => ?_
    have hrb_eq : rb = { rb with
        sp := spF, x19 := cstrBufPtr, x21 := argvPtr,
        x22 := cstrBufPtr + BitVec.ofNat 64 (16 * k),
        x23 := BitVec.ofNat 64 pairs.length,
        x24 := BitVec.ofNat 64 pairs.length,
        x25 := BitVec.ofNat 64 k } := by
      cases rb; dsimp only at hsp h19 h21 h22 h23 h24 h25
      subst hsp h19 h21 h22 h23 h24 h25; rfl
    rw [show regsOwn rb = regsOwn _ from congrArg regsOwn hrb_eq]; clear hrb_eq
    have hshl3 : (BitVec.ofNat 64 k) <<< 3 = BitVec.ofNat 64 (8 * k) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have huninit_split :
        ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) (16 * (pairs.length - k)) =
          (ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * k)) 16 ∗
            ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1)))
              (16 * (pairs.length - (k + 1)))) := by
      have heq : 16 * (pairs.length - k) = 16 + 16 * (pairs.length - (k + 1)) := by omega
      have haddr : (cstrBufPtr + BitVec.ofNat 64 (16 * k)) + 16#64 =
          cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
        exact congrArg (BitVec.ofNat 64) (by omega)
      rw [heq, Carbon.ptsToUninit_add (m := 16) (n := 16 * (pairs.length - (k + 1))) (by omega), haddr]
    rw [huninit_split, ← hshl3]
    let ctxPad : SepProp :=
      ctx ∗
        ptsToU64 (argvPtr + BitVec.ofNat 64 k <<< 3) .discarded pairs[k].1 ∗
        cstrPaddedPtsTo pairs[k].1 .discarded pairs[k].2 pad
    have hctxPad_to_ctx : ctxPad ⊢ ctx := sepConj_elim_left _ _
    have hcodePad : ctxPad ⊢ CodeAtomLoaded mainAtom pl :=
      Entails.trans hctxPad_to_ctx hcode
    sym_steps 3
    sym_call (AbiCallOk.mono_ctx hctxPad_to_ctx
      (deps.runtime.strlen_ok pairs[k].1 .discarded pairs[k].2 pad deps.runtimeCtx))
    have hcs1 := mainSimdPreserved_of_cs hcs
    refine reaches_extract_pure (P := ⌜rb_ret.x0 = BitVec.ofNat 64 pairs[k].2.length⌝)
      (by sep_cancel; exact Entails.rfl) Entails.rfl fun hx0_r => ?_
    sym_steps 3
    have hk1_eq : BitVec.ofNat 64 k + 1#64 = BitVec.ofNat 64 (k + 1) :=
      bv_add_nat64 (by omega)
    have hx22_next : cstrBufPtr + BitVec.ofNat 64 (16 * k + 16) =
        cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1)) :=
      congrArg (cstrBufPtr + BitVec.ofNat 64 ·) (by omega)
    have htake_len : (pairs.take k).length = k := List.length_take_of_le (Nat.le_of_lt hlt)
    have hmerge_take :
        (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take k)) ∗
          ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full
            (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length))) =
        ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take (k + 1))) := by
      have hl2 : (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length)).length = 16 := rfl
      rw [sliceDescsBytes_take_succ pairs hlt,
          ptsTo_append (bs1 := sliceDescsBytes (pairs.take k))
            (by rw [sliceDescsBytes_length, htake_len, hl2]; omega),
          sliceDescsBytes_length, htake_len]
    sym_branch hbr_ne
    · -- `k + 1 ≠ pairs.length`: continue loop
      have hne_nat : k + 1 ≠ pairs.length := by
        intro heq
        rw [hk1_eq, heq, bne_self_eq_false] at hbr_ne
        cases hbr_ne
      refine reaches_inspect_regs fun rbNext hrbNext => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbNext ∗ StackBelow spF 64 ∗
          ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take (k + 1))) ∗
          ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1)))
            (16 * (pairs.length - (k + 1))) ∗ rest)
        (by
          rw [hx0_r]
          refine Entails.trans
            (Q := (ctx ∗ regsOwn rbNext ∗ StackBelow spF 64 ∗
              (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take k)) ∗
                ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full
                  (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length))) ∗
              ptsToUninit (cstrBufPtr + BitVec.ofNat 64 (16 * (k + 1)))
                (16 * (pairs.length - (k + 1))) ∗ rest) ∗
              (ptsToU64 (argvPtr + BitVec.ofNat 64 k <<< 3) .discarded pairs[k].1 ∗
                cstrPaddedPtsTo pairs[k].1 .discarded pairs[k].2 pad))
            (by sep_perm) ?_
          rw [hmerge_take]
          exact sepConj_elim_left _ _) ?_
      have hd_eq : pairs.length - (k + 1) = d := by omega
      rw [hd_eq]
      exact ih (k := k + 1) hd_eq rbNext (by omega)
        (by rw [hrbNext])
        (by rw [hrbNext])
        (by rw [hrbNext])
        (by rw [hrbNext]; dsimp only; rw [hx22_next])
        (by rw [hrbNext])
        (by rw [hrbNext])
        (by rw [hrbNext]; dsimp only; rw [hk1_eq])
        (fun rbOut ho1 ho2 ho3 ho4 ho5 ho29 hosimd =>
          hk rbOut ho1 ho2 ho3 ho4 ho5
            (ho29.trans (by rw [hrbNext]))
            (mainSimdPreserved_trans (by rw [hrbNext]; exact hcs1) hosimd))
    · -- `k + 1 == pairs.length`: loop finished at `+0xc0`
      have heq_nat : k + 1 = pairs.length := by
        rw [hk1_eq] at hbr_ne
        have hb_eq : BitVec.ofNat 64 pairs.length = BitVec.ofNat 64 (k + 1) :=
          bne_eq_false_iff_eq.mp hbr_ne
        have htn := congrArg BitVec.toNat hb_eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
        exact htn.symm
      refine reaches_inspect_regs fun rbOut hrbOut => ?_
      refine Reaches.mono_pre
        (P' := ctx ∗ regsOwn rbOut ∗ StackBelow spF 64 ∗
          ptsTo cstrBufPtr .full (sliceDescsBytes pairs) ∗ rest)
        (by
          have htake_all : pairs.take (k + 1) = pairs := by
            rw [heq_nat, List.take_length]
          have hrem0 : 16 * (pairs.length - (k + 1)) = 0 := by omega
          rw [hx0_r, hrem0, Carbon.ptsToUninit_zero]
          refine Entails.trans
            (Q := (ctx ∗ regsOwn rbOut ∗ StackBelow spF 64 ∗
              (ptsTo cstrBufPtr .full (sliceDescsBytes (pairs.take k)) ∗
                ptsTo (cstrBufPtr + BitVec.ofNat 64 (16 * k)) .full
                  (leBytes64 pairs[k].1 ++ leBytes64 (BitVec.ofNat 64 pairs[k].2.length))) ∗
              rest) ∗
              (ptsToU64 (argvPtr + BitVec.ofNat 64 k <<< 3) .discarded pairs[k].1 ∗
                cstrPaddedPtsTo pairs[k].1 .discarded pairs[k].2 pad))
            (by sep_perm) ?_
          rw [hmerge_take, htake_all]
          exact sepConj_elim_left _ _) ?_
      exact hk rbOut
        (by rw [hrbOut])
        (by rw [hrbOut])
        (by rw [hrbOut]; dsimp only; rw [hx22_next, heq_nat])
        (by rw [hrbOut])
        (by rw [hrbOut]; dsimp only; rw [hk1_eq, heq_nat])
        (by rw [hrbOut])
        (by rw [hrbOut]; exact hcs1)

end LibsignalBinary.Proofs.Cli.MainExecParse1
