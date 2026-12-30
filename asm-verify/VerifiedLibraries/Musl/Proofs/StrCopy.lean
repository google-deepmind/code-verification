/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Logic.ABI
public import ProofLib.Arm64.Core.ObjUnit
public import ProofLib.Arm64.Object.Types
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
public import VerifiedLibraries.Musl.Proofs.Pure.StrCopy
public import VerifiedLibraries.Musl.Proofs.StrCopyAtoms
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Proofs.V5Helpers
import VerifiedLibraries.Musl.Generated.StrcpyV4
import VerifiedLibraries.Musl.Generated.StrncpyV4

/-!
# ProofLib V5 String-Copy Proofs (`VerifiedLibraries.Musl.Proofs.StrCopy`)

Canonical zero-relocation ProofLib V5 (Tier 1 `BufReaches` + `Mem2RegPlan.empty`) proofs for stock
Zig 0.17.1 / musl `strcpy` and `strncpy` (`stackNeed = 16`, `0` relocations) backed by out-of-source
generated `NoTpidr` V4/V5 certificates (`Generated/{StrcpyV4,StrncpyV4}`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open _root_.Arm64 _root_.Arm64.Process
open AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.V5Helpers
open VerifiedLibraries.Musl.Generated.StrcpyV4
open VerifiedLibraries.Musl.Generated.StrncpyV4

/-! ## Shared Private Helpers -/

private theorem bv64_add_one {n : Nat} (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

private theorem bv64_sub {a b : Nat} (hab : a ≤ b) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 b - BitVec.ofNat 64 a = BitVec.ofNat 64 (b - a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le]
  · simp [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : b - a < 2 ^ 64)]
  · change (BitVec.ofNat 64 a).toNat ≤ (BitVec.ofNat 64 b).toNat
    simp [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), hab]

private theorem zext32_ne_zero_iff (b : BitVec 8) :
    (BitVec.zeroExtend 32 b != 0#32) = true ↔ b ≠ 0#8 := by
  constructor
  · intro h hb; subst hb; exact absurd h (by decide)
  · intro hNe
    simp only [bne_iff_ne, ne_eq]
    intro hZ
    apply hNe; apply BitVec.eq_of_toNat_eq
    have hNat := congrArg BitVec.toNat hZ
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hNat
    have := b.isLt; change b.toNat = 0; omega

private theorem zext32_eq_zero_iff (b : BitVec 8) :
    (BitVec.zeroExtend 32 b == 0#32) = true ↔ b = 0#8 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have hZ : BitVec.zeroExtend 32 b = 0#32 := beq_iff_eq.mp h
    have hNat := congrArg BitVec.toNat hZ
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hNat
    have := b.isLt; change b.toNat = 0; omega
  · intro hb; subst hb; decide

private theorem list_set_prefix_step (pref oldDst : List (BitVec 8)) (j : Nat) (b : BitVec 8)
    (hp : pref.length = j) (hj : j < oldDst.length) :
    (pref ++ oldDst.drop j).set j b = (pref ++ [b]) ++ oldDst.drop (j + 1) := by
  rw [List.set_append, ite_eq_right (by omega), show j - pref.length = 0 by omega,
    List.drop_eq_getElem_cons hj, List.set_cons_zero]
  simp [List.append_assoc]

private theorem matchesNoRelocAtom_strcpyAtomOf (id : AtomId) :
    matchesNoRelocAtom strcpyCanonAtom (strcpyAtomOf id) = true := by
  simp [matchesNoRelocAtom, strcpyCanonAtom, strcpyAtomOf]

private theorem matchesNoRelocAtom_strncpyAtomOf (id : AtomId) :
    matchesNoRelocAtom strncpyCanonAtom (strncpyAtomOf id) = true := by
  simp [matchesNoRelocAtom, strncpyCanonAtom, strncpyAtomOf]

private theorem ptsTo_va_lt_2_64 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length < 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  refine Entails.trans (extract_pers (ptsTo_va_bound hne)) ?_
  refine sepConj_mono_left _ (pure_elim fun h => pure_intro ?_)
  change addr.toNat + bs.length ≤ 2 ^ 48 at h; omega

private theorem ptsToUninit_va_lt_2_64 {addr : BitVec 64} {len : Nat} (hpos : 0 < len) :
    ptsToUninit addr len ⊢ ⌜addr.toNat + len < 2 ^ 64⌝ ∗ ptsToUninit addr len := by
  refine Entails.trans (extract_pers (ptsToUninit_va_bound hpos)) ?_
  refine sepConj_mono_left _ (pure_elim fun h => pure_intro ?_)
  change addr.toNat + len ≤ 2 ^ 48 at h; omega

private theorem ptsToUninit_noWrap_local (addr : BitVec 64) (len : Nat) :
    ptsToUninit addr len ⊢ ⌜addr.toNat + len ≤ 2 ^ 64⌝ ∗ ptsToUninit addr len := by
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · exact pure_sepConj_intro_left (by have := addr.isLt; omega) (Entails.refl _)
  · exact Entails.trans (ptsToUninit_va_lt_2_64 hpos)
      (sepConj_mono_left _ (pure_elim fun h => pure_intro (by omega)))

private theorem ptsTo_n_lt_2_64 {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hle : n ≤ bs.length) :
    ptsTo addr dq bs ⊢ ⌜n < 2 ^ 64 ∧ addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine Entails.trans ptsTo_noWrap (sepConj_mono_left _ (pure_elim fun h => pure_intro ⟨by omega, h⟩))
  · have hne : bs ≠ [] := fun h => by subst h; simp at hle; omega
    exact Entails.trans (ptsTo_va_lt_2_64 hne)
      (sepConj_mono_left _ (pure_elim fun h => pure_intro ⟨by omega, by omega⟩))

private theorem ptsToUninit_n_lt_2_64 {addr : BitVec 64} {len n : Nat} (hle : n ≤ len) :
    ptsToUninit addr len ⊢ ⌜n < 2 ^ 64 ∧ addr.toNat + len ≤ 2 ^ 64⌝ ∗ ptsToUninit addr len := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · refine Entails.trans (ptsToUninit_noWrap_local addr len)
      (sepConj_mono_left _ (pure_elim fun h => pure_intro ⟨by omega, h⟩))
  · exact Entails.trans (ptsToUninit_va_lt_2_64 (by omega))
      (sepConj_mono_left _ (pure_elim fun h => pure_intro ⟨by omega, by omega⟩))

private theorem strncpySrcOk_lt {srcBs : List (BitVec 8)} {n i : Nat}
    (hok : strncpySrcOk srcBs n) (hi : i < n)
    (hnz : ∀ j, j < i → ∃ hj', srcBs[j]'hj' ≠ 0#8) :
    i < srcBs.length := by
  rcases hok with hle | ⟨k, hk, _, hzk⟩
  · omega
  · cases Nat.lt_or_ge k i with
    | inl hki =>
      rcases hnz k hki with ⟨_, hne⟩
      exact absurd hzk hne
    | inr hik => omega

/-! ## `strcpy` Specifications -/

public section

@[expose] def strcpyPaddedSpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s srcTail : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ oldDst.length ∧
      s.length + 1 < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
      src.toNat + s.length + 1 + srcTail.length ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ 0#8 :: srcTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full ((s ++ [0#8]) ++ oldDst.drop (s.length + 1)) ∗
      ptsTo src dq (s ++ 0#8 :: srcTail)

@[expose] def strcpySpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ oldDst.length = s.length + 1⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8])

@[expose] def strcpyUninitSpec (dst src : BitVec 64) (dq : Dfrac)
    (s : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s⌝ ∗
      ptsToUninit dst (s.length + 1) ∗ ptsTo src dq (s ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (s ++ [0#8]) ∗ ptsTo src dq (s ++ [0#8])

@[expose] def strcpyUninitPaddedSpec (dst src : BitVec 64) (dq : Dfrac)
    (dstLen : Nat) (s srcTail : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ dstLen⌝ ∗
      ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (s ++ [0#8]) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (s.length + 1)) (dstLen - (s.length + 1)) ∗
      ptsTo src dq (s ++ 0#8 :: srcTail)

/-! ## `strncpy` Specifications -/

@[expose] def strncpyBufPaddedSpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧
      n ≤ oldDst.length ∧ strncpySrcOk srcBs n ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
      src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq srcBs
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBufBytes srcBs n ++ oldDst.drop n) ∗
      ptsTo src dq srcBs

@[expose] def strncpyBufSpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧
      oldDst.length = n ∧ n ≤ srcBs.length⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq srcBs
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBufBytes srcBs n) ∗ ptsTo src dq srcBs

@[expose] def strncpyPaddedSpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s srcTail : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ oldDst.length⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ 0#8 :: srcTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBytes s n ++ oldDst.drop n) ∗
      ptsTo src dq (s ++ 0#8 :: srcTail)

@[expose] def strncpySpec (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ oldDst.length = n⌝ ∗
      ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBytes s n) ∗ ptsTo src dq (s ++ [0#8])

@[expose] def strncpyUninitSpec (dst src : BitVec 64) (dq : Dfrac)
    (s : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s⌝ ∗
      ptsToUninit dst n ∗ ptsTo src dq (s ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBytes s n) ∗ ptsTo src dq (s ++ [0#8])

@[expose] def strncpyUninitPaddedSpec (dst src : BitVec 64) (dq : Dfrac)
    (dstLen : Nat) (s srcTail : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ dstLen⌝ ∗
      ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)
  post := fun _ rb' =>
    ⌜rb'.x0 = dst⌝ ∗ ptsTo dst .full (cStrncpyBytes s n) ∗
      ptsToUninit (dst + BitVec.ofNat 64 n) (dstLen - n) ∗
      ptsTo src dq (s ++ 0#8 :: srcTail)

#derive_abi_frames strcpyPaddedSpec strcpySpec strcpyUninitSpec strcpyUninitPaddedSpec
#derive_abi_frames strncpyBufPaddedSpec strncpyBufSpec strncpyPaddedSpec strncpySpec strncpyUninitSpec strncpyUninitPaddedSpec

end

/-! ## `strcpy` Proofs (ProofLib V5 Tier 1 `BufReaches`) -/

private theorem strcpy_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8))
    (hNoNul : 0#8 ∉ s) (hDstLen : s.length + 1 ≤ oldDst.length)
    (hLen64 : s.length + 1 < 2 ^ 64)
    (hDstNw : dst.toNat + oldDst.length ≤ 2 ^ 64)
    (hSrcNw : src.toNat + s.length + 1 + srcTail.length ≤ 2 ^ 64) :
    let srcBs := s ++ 0#8 :: srcTail
    let finalDst := (s ++ [0#8]) ++ oldDst.drop (s.length + 1)
    BufReaches (promoteFn strcpy_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 dst] nrs) ∧
        m' = [.init dst .full finalDst, .init src dq srcBs])
      0 [.int .w64 dst, .int .w64 src] (initRegs Mem2RegPlan.empty)
      [.init dst .full oldDst, .init src dq srcBs] := by
  intro srcBs finalDst
  have hSrcBsLen : srcBs.length = s.length + 1 + srcTail.length := by
    simp only [srcBs, List.length_append, List.length_cons]; omega
  have hSrcBound : srcBs.length ≤ 2 ^ 64 := by omega
  have hDstBound : oldDst.length ≤ 2 ^ 64 := by omega
  have hSrcTake : srcBs.take (s.length + 1) = s ++ [0#8] := by
    simp only [srcBs]
    rw [List.take_append, List.take_of_length_le (by omega),
      show s.length + 1 - s.length = 1 by omega]; rfl
  let pfn := promoteFn strcpy_l2 Mem2RegPlan.empty
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 dst] nrs) ∧
    m' = [.init dst .full finalDst, .init src dq srcBs]
  -- Phase 2 (block 4): copy loop `j = 0 .. s.length`
  have hCopy : ∀ (rem j : Nat), j + rem = s.length + 1 → 0 < rem →
      BufReaches pfn symAddr ab 0#64 Stop 4
        [.int .w64 dst, .int .w64 src,
         .int .w64 (BitVec.ofNat 64 (s.length + 1)), .int .w64 (BitVec.ofNat 64 j)]
        [] [.init dst .full (srcBs.take j ++ oldDst.drop j), .init src dq srcBs] := by
    intro rem
    induction rem with
    | zero => intro _ _ hpos; omega
    | succ rem' ih =>
      intro j hsum _
      have hjSrc : j < srcBs.length := by omega
      have hjDst : j < oldDst.length := by omega
      have hCurLen : (srcBs.take j ++ oldDst.drop j).length = oldDst.length := by
        simp [List.length_take, List.length_drop]; omega
      buf_enter
      buf_pure 1
      buf_load 1
      · exact BufCell.read_init_w8 src dq srcBs j hSrcBound hjSrc
      buf_pure 1
      buf_store 0
      · exact BufCell.write_init_w8 dst _ j (srcBs[j]'hjSrc) (by omega) (by omega)
      have hSetEq : (srcBs.take j ++ oldDst.drop j).set j (srcBs[j]'hjSrc) =
          srcBs.take (j + 1) ++ oldDst.drop (j + 1) := by
        rw [list_set_prefix_step (srcBs.take j) oldDst j (srcBs[j]'hjSrc)
          (by rw [List.length_take]; omega) hjDst,
          List.take_add_one, List.getElem?_eq_getElem hjSrc, Option.toList_some]
      rw [hSetEq]
      buf_pure
      have hAdd := bv64_add_one (by omega : j + 1 < 2 ^ 64)
      rw [hAdd]
      buf_branch
      · -- `j + 1 < s.length + 1` → continue copy loop
        rename_i hUlt
        have hLtNat : j + 1 < s.length + 1 := by
          have hLtBv : (j + 1) % 2 ^ 64 < (s.length + 1) % 2 ^ 64 := by
            simpa [BitVec.ult] using hUlt
          rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64), Nat.mod_eq_of_lt hLen64] at hLtBv
          exact hLtBv
        exact ih (j + 1) (by omega) (by omega)
      · -- `j + 1 = s.length + 1` → block 5, return `dst`
        rename_i hGe
        have hjEq : j + 1 = s.length + 1 := by
          have hGeBv : (s.length + 1) % 2 ^ 64 ≤ (j + 1) % 2 ^ 64 := by
            simpa [BitVec.ult] using hGe
          rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64), Nat.mod_eq_of_lt hLen64] at hGeBv
          omega
        rw [hjEq, hSrcTake]
        buf_enter; buf_pure
        exact ⟨⟨[], rfl⟩, rfl⟩
  -- Phase 1 (block 1): NUL-scan loop `i = 0 .. s.length`
  have hScan : ∀ (rem i : Nat), i + rem = s.length + 1 → 0 < rem →
      BufReaches pfn symAddr ab 0#64 Stop 1
        [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 i)]
        [] [.init dst .full oldDst, .init src dq srcBs] := by
    intro rem
    induction rem with
    | zero => intro _ _ hpos; omega
    | succ rem' ih =>
      intro i hsum _
      have hiSrc : i < srcBs.length := by omega
      buf_enter
      buf_pure 1
      buf_load 1
      · exact BufCell.read_init_w8 src dq srcBs i hSrcBound hiSrc
      buf_pure
      have hAdd := bv64_add_one (by omega : i + 1 < 2 ^ 64)
      buf_branch
      · -- `srcBs[i] ≠ 0#8` → loop at `i + 1`
        rename_i hNe
        have hbNe : srcBs[i]'hiSrc ≠ 0#8 := (zext32_ne_zero_iff _).mp hNe
        have hiLtS : i < s.length := by
          cases Nat.lt_or_eq_of_le (by omega : i ≤ s.length) with
          | inl h => exact h
          | inr hiEq => subst hiEq; exact absurd (by simp [srcBs]) hbNe
        rw [hAdd]
        exact ih (i + 1) (by omega) (by omega)
      · -- `srcBs[i] = 0#8` → block 2 → block 3 → block 4
        rename_i hEqZ
        have hbEq : srcBs[i]'hiSrc = 0#8 := Classical.byContradiction fun hNe => by
          rw [(zext32_ne_zero_iff _).mpr hNe] at hEqZ; exact hEqZ rfl
        have hiEq : i = s.length := by
          cases Nat.lt_or_eq_of_le (by omega : i ≤ s.length) with
          | inr h => exact h
          | inl hiLtS =>
            have hMem : srcBs[i]'hiSrc = s[i]'hiLtS := by
              simp [srcBs, List.getElem_append_left hiLtS]
            rw [hMem] at hbEq; exact absurd (hbEq ▸ List.getElem_mem hiLtS) hNoNul
        subst hiEq
        rw [hAdd]
        buf_enter; buf_pure; buf_branch
        · rename_i hZ
          have hZero : (BitVec.ofNat 64 (s.length + 1)).toNat = 0 := by
            have hEq := of_decide_eq_true (by simpa using hZ)
            simpa using congrArg BitVec.toNat hEq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLen64] at hZero; omega
        · buf_enter; buf_pure
          simpa using hCopy (s.length + 1) 0 (by omega) (by omega)
  -- Entry block 0 → block 1
  buf_enter; buf_pure
  exact hScan (s.length + 1) 0 (by omega) (by omega)

public section

theorem strcpy_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s srcTail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strcpyPaddedSpec dst src dq oldDst s srcTail) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcpy_ccTable
  have hLower := strcpy_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let srcBs := s ++ 0#8 :: srcTail
  let finalDst := (s ++ [0#8]) ++ oldDst.drop (s.length + 1)
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = dst ∧ x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ oldDst.length ∧
          s.length + 1 < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
          src.toNat + s.length + 1 + srcTail.length ≤ 2 ^ 64⌝ ∗
          ptsTo dst .full oldDst ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = dst⌝ ∗ ptsTo dst .full finalDst ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hNoNul, hDstLen, hLen64, hDstNw, hSrcNw⟩ => ?_
    subst x0; subst x1
    let m₀ : BufMem := [.init dst .full oldDst, .init src dq srcBs]
    let m₁ : BufMem := [.init dst .full finalDst, .init src dq srcBs]
    refine bufWitness_intro (m₀ := m₀) (m₁ := m₁) (F := emp) (rets := [.int .w64 dst])
      (strcpy_bufReaches envCtx.symAddr ab dst src dq oldDst s srcTail
        hNoNul hDstLen hLen64 hDstNw hSrcNw)
      (by simp only [m₀, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m₁, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

theorem strcpy_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strcpyAtomOf id) pl)
      (strcpyPaddedSpec dst src dq oldDst s srcTail) :=
  strcpy_padded_codeAtom_ok onExit (strcpyAtomOf id) pl dst src dq oldDst s srcTail
    (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyPaddedSpec dst src dq oldDst s srcTail) := by
  rw [hsym]; exact (strcpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s srcTail hMatch).mono_ctx hcode

theorem strcpy_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyPaddedSpec dst src dq oldDst s srcTail) :=
  strcpy_padded_codeAtom_sym_ok hsym hcode dst src dq oldDst s srcTail (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strcpySpec dst src dq oldDst s) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ oldDst.length = s.length + 1⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8])))
    (by dsimp only [strcpySpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hNoNul, hLen⟩ => ?_
  have hDrop : oldDst.drop (s.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
  refine Reaches.conseq ?_ (fun pc' => ?_)
    (strcpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s [] hMatch rb 16 hsp (Nat.le_refl 16))
  · dsimp only [strcpyPaddedSpec]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono ptsTo_noWrap (ptsTo_va_lt_2_64 (by simp)))))) ?_
    refine Entails.trans (Q := ⌜dst.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗
        ⌜src.toNat + (s ++ [0#8]).length < 2 ^ 64⌝ ∗
        (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
          ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8]))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hDstNw => pure_sepConj_elim_left fun hSrcLt => ?_
    simp only [List.length_append, List.length_singleton] at hSrcLt
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ oldDst.length ∧
      s.length + 1 < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
      src.toNat + s.length + 1 + ([] : List (BitVec 8)).length ≤ 2 ^ 64)
      ⟨hx0, hx1, hNoNul, by omega, by omega, hDstNw, by simp; omega⟩)) ?_; sep_perm
  · dsimp only [strcpyPaddedSpec, strcpySpec]; rw [hDrop, List.append_nil]; exact Entails.refl _

theorem strcpy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strcpyAtomOf id) pl)
      (strcpySpec dst src dq oldDst s) :=
  strcpy_codeAtom_ok onExit (strcpyAtomOf id) pl dst src dq oldDst s (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpySpec dst src dq oldDst s) := by
  rw [hsym]; exact (strcpy_codeAtom_ok onExit atom pl dst src dq oldDst s hMatch).mono_ctx hcode

theorem strcpy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strcpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpySpec dst src dq oldDst s) :=
  strcpy_codeAtom_sym_ok hsym hcode dst src dq oldDst s (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_uninit_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (dstLen : Nat) (s srcTail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strcpyUninitPaddedSpec dst src dq dstLen s srcTail) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ dstLen⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by dsimp only [strcpyUninitPaddedSpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hNoNul, hDstLen⟩ => ?_
  refine Reaches.conseq (P' := ⌜dst.toNat + dstLen < 2 ^ 64⌝ ∗
      ⌜src.toNat + (s ++ 0#8 :: srcTail).length < 2 ^ 64⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono (ptsToUninit_va_lt_2_64 (by omega)) (ptsTo_va_lt_2_64 (by simp)))))) (by sep_perm))
    (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun hDstLt => Reaches.pure_left fun hSrcLt => ?_
  simp only [List.length_append, List.length_cons] at hSrcLt
  have hSplit : ptsToUninit dst dstLen = (ptsToUninit dst (s.length + 1) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (s.length + 1)) (dstLen - (s.length + 1))) := by
    rw [← ptsToUninit_add (by omega), Nat.add_sub_cancel' hDstLen]
  refine Reaches.conseq (P' := ptsToUninit dst (s.length + 1) ∗
      (ptsToUninit (dst + BitVec.ofNat 64 (s.length + 1)) (dstLen - (s.length + 1)) ∗
        CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by rw [hSplit]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.materialize_uninit dst (s.length + 1) fun oldDst hOldLen => ?_
  have hDrop : oldDst.drop (s.length + 1) = [] := List.drop_eq_nil_of_le (by omega)
  have hPad := (strcpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s srcTail hMatch).frame
    (ptsToUninit (dst + BitVec.ofNat 64 (s.length + 1)) (dstLen - (s.length + 1)))
  refine Reaches.conseq ?_ (fun pc' => ?_) (hPad rb 16 hsp (Nat.le_refl 16))
  · dsimp only [AbiSpec.frame, strcpyPaddedSpec]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ 0#8 ∉ s ∧ s.length + 1 ≤ oldDst.length ∧
      s.length + 1 < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
      src.toNat + s.length + 1 + srcTail.length ≤ 2 ^ 64)
      ⟨hx0, hx1, hNoNul, by omega, by omega, by omega, by omega⟩)) ?_; sep_perm
  · dsimp only [AbiSpec.frame, strcpyPaddedSpec, strcpyUninitPaddedSpec]
    rw [hDrop, List.append_nil]; refine sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)

theorem strcpy_uninit_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (dstLen : Nat) (s srcTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strcpyAtomOf id) pl)
      (strcpyUninitPaddedSpec dst src dq dstLen s srcTail) :=
  strcpy_uninit_padded_codeAtom_ok onExit (strcpyAtomOf id) pl dst src dq dstLen s srcTail
    (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_uninit_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (dstLen : Nat) (s srcTail : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyUninitPaddedSpec dst src dq dstLen s srcTail) := by
  rw [hsym]; exact (strcpy_uninit_padded_codeAtom_ok onExit atom pl dst src dq dstLen s srcTail hMatch).mono_ctx hcode

theorem strcpy_uninit_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strcpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (dstLen : Nat) (s srcTail : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyUninitPaddedSpec dst src dq dstLen s srcTail) :=
  strcpy_uninit_padded_codeAtom_sym_ok hsym hcode dst src dq dstLen s srcTail (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_uninit_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strcpyUninitSpec dst src dq s) := by
  refine AbiCallOk.conseq (spec := strcpyUninitPaddedSpec dst src dq (s.length + 1) s [])
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
    (strcpy_uninit_padded_codeAtom_ok onExit atom pl dst src dq (s.length + 1) s [] hMatch)
  · dsimp only [strcpyUninitSpec, strcpyUninitPaddedSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hNoNul⟩ => ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]; exact sepConj_mono (pure_intro ⟨hx0, hx1, hNoNul, Nat.le_refl _⟩) (Entails.refl _)
  · dsimp only [strcpyUninitPaddedSpec, strcpyUninitSpec]; rw [Nat.sub_self, ptsToUninit_zero]; sep_perm

theorem strcpy_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strcpyAtomOf id) pl)
      (strcpyUninitSpec dst src dq s) :=
  strcpy_uninit_codeAtom_ok onExit (strcpyAtomOf id) pl dst src dq s (matchesNoRelocAtom_strcpyAtomOf id)

theorem strcpy_uninit_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyUninitSpec dst src dq s) := by
  rw [hsym]; exact (strcpy_uninit_codeAtom_ok onExit atom pl dst src dq s hMatch).mono_ctx hcode

theorem strcpy_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strcpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcpy") ctx (strcpyUninitSpec dst src dq s) :=
  strcpy_uninit_codeAtom_sym_ok hsym hcode dst src dq s (matchesNoRelocAtom_strcpyAtomOf id)

end

/-! ## `strncpy` Proofs (ProofLib V5 Tier 1 `BufReaches`) -/

private theorem strncpy_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (hn64 : n < 2 ^ 64) (hDstLen : n ≤ oldDst.length) (hSrcOk : strncpySrcOk srcBs n)
    (hDstNw : dst.toNat + oldDst.length ≤ 2 ^ 64)
    (hSrcNw : src.toNat + srcBs.length ≤ 2 ^ 64) :
    let finalDst := cStrncpyBufBytes srcBs n ++ oldDst.drop n
    BufReaches (promoteFn strncpy_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 dst] nrs) ∧
        m' = [.init dst .full finalDst, .init src dq srcBs])
      0 [.int .w64 dst, .int .w64 src, .int .w64 (BitVec.ofNat 64 n)]
      (initRegs Mem2RegPlan.empty)
      [.init dst .full oldDst, .init src dq srcBs] := by
  intro finalDst
  have hSrcBound : srcBs.length ≤ 2 ^ 64 := by omega
  have hDstBound : oldDst.length ≤ 2 ^ 64 := by omega
  let nBv := BitVec.ofNat 64 n
  let pfn := promoteFn strncpy_l2 Mem2RegPlan.empty
  let Stop : StepOutcome → BufMem → Prop := fun out m' =>
    (∃ nrs, out = .ret [.int .w64 dst] nrs) ∧
    m' = [.init dst .full finalDst, .init src dq srcBs]
  -- Helper: zero-fill loop (block 12), `p = k .. n - 1`
  have hZeroFill : ∀ (k : Nat) (hkSrc : k < srcBs.length) (hkN : k < n)
      (hNzK : ∀ t (ht : t < k), srcBs[t]'(Nat.lt_trans ht hkSrc) ≠ 0#8)
      (hzk : srcBs[k]'hkSrc = 0#8)
      (rem p : Nat), k ≤ p → p + rem = n → 0 < rem →
      BufReaches pfn symAddr ab 0#64 Stop 12
        [.int .w64 dst, .int .w64 (dst + BitVec.ofNat 64 p), .int .w64 (BitVec.ofNat 64 (n - p))]
        [] [.init dst .full ((srcBs.take k ++ List.replicate (p - k) 0#8) ++ oldDst.drop p),
            .init src dq srcBs] := by
    intro k hkSrc hkN hNzK hzk rem
    induction rem with
    | zero => intro _ _ _ hpos; omega
    | succ rem' ih =>
      intro p hkp hsum _
      have hpN : p < n := by omega
      have hpDst : p < oldDst.length := by omega
      have hPrefLen : (srcBs.take k ++ List.replicate (p - k) 0#8).length = p := by
        simp [List.length_take]; omega
      have hCurLen : ((srcBs.take k ++ List.replicate (p - k) 0#8) ++ oldDst.drop p).length =
          oldDst.length := by
        simp [List.length_append, List.length_drop]; omega
      buf_enter
      buf_pure
      buf_store 0
      · exact BufCell.write_init_w8 dst _ p 0#8 (by omega) (by omega)
      have hSetEq :
          ((srcBs.take k ++ List.replicate (p - k) 0#8) ++ oldDst.drop p).set p 0#8 =
          (srcBs.take k ++ List.replicate (p + 1 - k) 0#8) ++ oldDst.drop (p + 1) := by
        rw [list_set_prefix_step _ oldDst p 0#8 hPrefLen hpDst, List.append_assoc (srcBs.take k),
          show List.replicate (p - k) 0#8 ++ [0#8] = List.replicate (p + 1 - k) 0#8 by
            rw [show p + 1 - k = (p - k) + 1 by omega, List.replicate_succ']]
      rw [hSetEq]
      buf_pure
      have hPtrAdd : dst + BitVec.ofNat 64 p + 1#64 = dst + BitVec.ofNat 64 (p + 1) := by
        rw [BitVec.add_assoc, bv64_add_one (by omega : p + 1 < 2 ^ 64)]
      have hRemSub : BitVec.ofNat 64 (n - p) - 1#64 = BitVec.ofNat 64 (n - (p + 1)) := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
          bv64_sub (by omega : 1 ≤ n - p) (by omega : n - p < 2 ^ 64),
          show n - p - 1 = n - (p + 1) by omega]
      buf_branch
      · -- `n - p ≠ 1` → continue zero-fill at `p + 1`
        rename_i hNe1
        have hp'N : p + 1 < n := by
          have hNe : BitVec.ofNat 64 (n - p) ≠ 1#64 := by simpa [bne_iff_ne] using hNe1
          cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hpN) with
          | inl h => exact h
          | inr heq =>
            exact absurd (show BitVec.ofNat 64 (n - p) = 1#64 by rw [show n - p = 1 by omega]) hNe
        rw [hPtrAdd, hRemSub]
        exact ih (p + 1) (by omega) (by omega) (by omega)
      · -- `n - p = 1` → block 13, return `dst`
        rename_i hEq1
        have hp'Eq : p + 1 = n := by
          have hEq : BitVec.ofNat 64 (n - p) = 1#64 := by simpa [bne_iff_ne] using hEq1
          have hNat := congrArg BitVec.toNat hEq
          simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n - p < 2 ^ 64)] at hNat
          omega
        have hBuf := cStrncpyBufBytes_of_first_nul hkSrc hkN hNzK hzk
        rw [hp'Eq, ← hBuf]
        buf_enter; buf_pure
        exact ⟨⟨[], rfl⟩, rfl⟩
  -- Helper: block 10 → 11 → 12 (start zero-fill from `k` after prefix copy)
  have hFromBlk10 : ∀ (k : Nat) (hkSrc : k < srcBs.length) (hkN : k < n)
      (hNzK : ∀ t (ht : t < k), srcBs[t]'(Nat.lt_trans ht hkSrc) ≠ 0#8)
      (hzk : srcBs[k]'hkSrc = 0#8),
      BufReaches pfn symAddr ab 0#64 Stop 10
        [.int .w64 dst, .int .w64 nBv, .int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 k)]
        [] [.init dst .full (srcBs.take k ++ oldDst.drop k), .init src dq srcBs] := by
    intro k hkSrc hkN hNzK hzk
    have hSub := bv64_sub (Nat.le_of_lt hkN) hn64
    buf_enter; buf_pure; buf_branch
    · rename_i hLe
      have hLeBv : n % 2 ^ 64 ≤ k % 2 ^ 64 := by simpa [nBv, BitVec.ule] using hLe
      rw [Nat.mod_eq_of_lt hn64, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hLeBv; omega
    · rw [hSub]
      have hUle : (BitVec.ofNat 64 k).ule nBv = true := by
        simp only [nBv, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
          Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), decide_eq_true_eq]; omega
      buf_enter; buf_pure
      simp [hUle]
      simpa using hZeroFill k hkSrc hkN hNzK hzk (n - k) k (Nat.le_refl k) (by omega) (by omega)
  -- Helper: prefix copy loop (block 9), `j = 0 .. k - 1`
  have hPrefixCopy : ∀ (k : Nat) (hkSrc : k < srcBs.length) (hkN : k < n)
      (hNzK : ∀ t (ht : t < k), srcBs[t]'(Nat.lt_trans ht hkSrc) ≠ 0#8)
      (hzk : srcBs[k]'hkSrc = 0#8)
      (rem j : Nat), j + rem = k → 0 < rem →
      BufReaches pfn symAddr ab 0#64 Stop 9
        [.int .w64 dst, .int .w64 src, .int .w64 nBv,
         .int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 k), .int .w64 (BitVec.ofNat 64 j)]
        [] [.init dst .full (srcBs.take j ++ oldDst.drop j), .init src dq srcBs] := by
    intro k hkSrc hkN hNzK hzk rem
    induction rem with
    | zero => intro _ _ hpos; omega
    | succ rem' ih =>
      intro j hsum _
      have hjSrc : j < srcBs.length := by omega
      have hjDst : j < oldDst.length := by omega
      have hCurLen : (srcBs.take j ++ oldDst.drop j).length = oldDst.length := by
        simp [List.length_take, List.length_drop]; omega
      buf_enter
      buf_pure 1
      buf_load 1
      · exact BufCell.read_init_w8 src dq srcBs j hSrcBound hjSrc
      buf_pure 1
      buf_store 0
      · exact BufCell.write_init_w8 dst _ j (srcBs[j]'hjSrc) (by omega) (by omega)
      have hSetEq : (srcBs.take j ++ oldDst.drop j).set j (srcBs[j]'hjSrc) =
          srcBs.take (j + 1) ++ oldDst.drop (j + 1) := by
        rw [list_set_prefix_step (srcBs.take j) oldDst j (srcBs[j]'hjSrc)
          (by rw [List.length_take]; omega) hjDst,
          List.take_add_one, List.getElem?_eq_getElem hjSrc, Option.toList_some]
      rw [hSetEq]
      buf_pure
      have hAdd := bv64_add_one (by omega : j + 1 < 2 ^ 64)
      rw [hAdd]
      buf_branch
      · rename_i hUlt
        have hLtNat : j + 1 < k := by
          have hLtBv : (j + 1) % 2 ^ 64 < k % 2 ^ 64 := by simpa [BitVec.ult] using hUlt
          rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hLtBv
          exact hLtBv
        exact ih (j + 1) (by omega) (by omega)
      · rename_i hGe
        have hjEq : j + 1 = k := by
          have hGeBv : k % 2 ^ 64 ≤ (j + 1) % 2 ^ 64 := by simpa [BitVec.ult] using hGe
          rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)] at hGeBv
          omega
        rw [hjEq]
        exact hFromBlk10 k hkSrc hkN hNzK hzk
  -- Helper: full copy loop (block 5), `j = 0 .. n - 1` when no NUL in first `n` bytes
  have hFullCopy : ∀ (hnSrc : n ≤ srcBs.length)
      (hNzN : ∀ t, t < n → ∃ ht', srcBs[t]'ht' ≠ 0#8)
      (rem j : Nat), j + rem = n → 0 < rem →
      BufReaches pfn symAddr ab 0#64 Stop 5
        [.int .w64 dst, .int .w64 src, .int .w64 nBv, .int .w64 (BitVec.ofNat 64 j)]
        [] [.init dst .full (srcBs.take j ++ oldDst.drop j), .init src dq srcBs] := by
    intro hnSrc hNzN rem
    induction rem with
    | zero => intro _ _ hpos; omega
    | succ rem' ih =>
      intro j hsum _
      have hjSrc : j < srcBs.length := by omega
      have hjDst : j < oldDst.length := by omega
      have hCurLen : (srcBs.take j ++ oldDst.drop j).length = oldDst.length := by
        simp [List.length_take, List.length_drop]; omega
      buf_enter
      buf_pure 1
      buf_load 1
      · exact BufCell.read_init_w8 src dq srcBs j hSrcBound hjSrc
      buf_pure 1
      buf_store 0
      · exact BufCell.write_init_w8 dst _ j (srcBs[j]'hjSrc) (by omega) (by omega)
      have hSetEq : (srcBs.take j ++ oldDst.drop j).set j (srcBs[j]'hjSrc) =
          srcBs.take (j + 1) ++ oldDst.drop (j + 1) := by
        rw [list_set_prefix_step (srcBs.take j) oldDst j (srcBs[j]'hjSrc)
          (by rw [List.length_take]; omega) hjDst,
          List.take_add_one, List.getElem?_eq_getElem hjSrc, Option.toList_some]
      rw [hSetEq]
      buf_pure
      have hAdd := bv64_add_one (by omega : j + 1 < 2 ^ 64)
      rw [hAdd]
      buf_branch
      · rename_i hUlt
        have hLtNat : j + 1 < n := by
          have hLtBv : (j + 1) % 2 ^ 64 < n % 2 ^ 64 := by simpa [nBv, BitVec.ult] using hUlt
          rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64), Nat.mod_eq_of_lt hn64] at hLtBv
          exact hLtBv
        exact ih (j + 1) (by omega) (by omega)
      · rename_i hGe
        have hjEq : j + 1 = n := by
          have hGeBv : n % 2 ^ 64 ≤ (j + 1) % 2 ^ 64 := by simpa [nBv, BitVec.ult] using hGe
          rw [Nat.mod_eq_of_lt (by omega : j + 1 < 2 ^ 64), Nat.mod_eq_of_lt hn64] at hGeBv
          omega
        have hBuf : cStrncpyBufBytes srcBs n = srcBs.take n :=
          cStrncpyBufBytes_of_no_nul hnSrc fun t ht => by rcases hNzN t ht with ⟨_, hne⟩; exact hne
        rw [hjEq, ← hBuf]
        buf_enter; buf_pure
        exact ⟨⟨[], rfl⟩, rfl⟩
  -- Phase 1 (block 2): NUL-scan loop `i = 0 .. n - 1`
  have hScan : ∀ (rem i : Nat), i + rem = n → 0 < rem →
      (∀ t, t < i → ∃ ht', srcBs[t]'ht' ≠ 0#8) →
      BufReaches pfn symAddr ab 0#64 Stop 2
        [.int .w64 dst, .int .w64 src, .int .w64 nBv, .int .w64 (BitVec.ofNat 64 i)]
        [] [.init dst .full oldDst, .init src dq srcBs] := by
    intro rem
    induction rem with
    | zero => intro _ _ hpos _; omega
    | succ rem' ih =>
      intro i hsum _ hNz
      have hiN : i < n := by omega
      have hiSrc : i < srcBs.length := strncpySrcOk_lt hSrcOk hiN hNz
      buf_enter
      buf_pure 1
      buf_load 1
      · exact BufCell.read_init_w8 src dq srcBs i hSrcBound hiSrc
      buf_pure
      buf_branch
      · -- `srcBs[i] = 0#8` → block 7 (first NUL at `i`)
        rename_i hEqZ
        have hb0 : srcBs[i]'hiSrc = 0#8 := (zext32_eq_zero_iff _).mp hEqZ
        have hNzI : ∀ t (ht : t < i), srcBs[t]'(Nat.lt_trans ht hiSrc) ≠ 0#8 :=
          fun t ht => by rcases hNz t ht with ⟨_, hne⟩; exact hne
        have hNotUlt : nBv.ult (BitVec.ofNat 64 i) = false := by
          simp only [nBv, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), decide_eq_false_iff_not]; omega
        buf_enter; buf_pure
        simp only [hNotUlt, Bool.false_eq_true, ↓reduceIte]
        buf_branch
        · -- `i = 0` → block 10
          rename_i hiZ
          have hi0 : i = 0 := by
            have hEq := of_decide_eq_true (by simpa using hiZ)
            have hNat := congrArg BitVec.toNat hEq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64)] at hNat
            omega
          subst hi0
          simpa using hFromBlk10 0 hiSrc hiN hNzI hb0
        · -- `0 < i` → block 8 → block 9
          rename_i hiNz
          have hiPos : 0 < i := by
            rcases Nat.eq_zero_or_pos i with rfl | h
            · exfalso; simp at hiNz
            · exact h
          buf_enter; buf_pure
          simpa using hPrefixCopy i hiSrc hiN hNzI hb0 i 0 (by omega) hiPos
      · -- `srcBs[i] ≠ 0#8` → block 3: increment `i`, check `n ≠ i + 1`
        rename_i hNeZ
        have hbNe : srcBs[i]'hiSrc ≠ 0#8 := fun hb => by
          rw [(zext32_eq_zero_iff _).mpr hb] at hNeZ; exact hNeZ rfl
        have hNz' : ∀ t, t < i + 1 → ∃ ht', srcBs[t]'ht' ≠ 0#8 := fun t ht => by
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with
          | inl hlt => exact hNz t hlt
          | inr heq => subst heq; exact ⟨hiSrc, hbNe⟩
        have hAdd := bv64_add_one (by omega : i + 1 < 2 ^ 64)
        buf_enter; buf_pure
        rw [hAdd]
        buf_branch
        · -- `n ≠ i + 1` → continue scan at `i + 1`
          rename_i hNeEnd
          have hi'N : i + 1 < n := by
            have hNe : nBv ≠ BitVec.ofNat 64 (i + 1) := by simpa [bne_iff_ne] using hNeEnd
            cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hiN) with
            | inl h => exact h
            | inr heq => exact absurd (congrArg (BitVec.ofNat 64) heq.symm) hNe
          exact ih (i + 1) (by omega) (by omega) hNz'
        · -- `n = i + 1` → block 4 → block 5 (full copy loop)
          rename_i hEqEnd
          have hi'Eq : i + 1 = n := by
            have hEq : nBv = BitVec.ofNat 64 (i + 1) := by simpa [bne_iff_ne] using hEqEnd
            have hNat := congrArg BitVec.toNat hEq
            simp only [nBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64,
              Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)] at hNat; omega
          have hNzN : ∀ t, t < n → ∃ ht', srcBs[t]'ht' ≠ 0#8 := hi'Eq ▸ hNz'
          buf_enter; buf_pure
          simpa using hFullCopy (by omega) hNzN n 0 (by omega) (by omega)
  -- Entry block 0: check `n == 0`
  buf_enter; buf_pure; buf_branch
  · -- `n = 0` → block 6, return `dst`
    rename_i hnZ
    have hn0 : n = 0 := by
      have hEq := of_decide_eq_true (by simpa using hnZ)
      have hNat := congrArg BitVec.toNat hEq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64] at hNat; omega
    subst hn0
    buf_enter; buf_pure
    refine ⟨⟨[], rfl⟩, ?_⟩
    simp [finalDst, cStrncpyBufBytes_zero]
  · -- `0 < n` → block 1 → block 2
    rename_i hnNz
    have hnPos : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exfalso; simp at hnNz
      · exact h
    buf_enter; buf_pure
    exact hScan n 0 (by omega) hnPos (fun _ ht => by omega)

public section

theorem strncpy_buf_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpyBufPaddedSpec dst src dq oldDst srcBs n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncpy_ccTable
  have hLower := strncpy_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let finalDst := cStrncpyBufBytes srcBs n ++ oldDst.drop n
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = dst ∧ x1 = src ∧ x2 = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧
          n ≤ oldDst.length ∧ strncpySrcOk srcBs n ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
          src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
          ptsTo dst .full oldDst ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = dst⌝ ∗ ptsTo dst .full finalDst ∗ ptsTo src dq srcBs
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hn64, hDstLen, hSrcOk, hDstNw, hSrcNw⟩ => ?_
    subst x0; subst x1; subst x2
    let m₀ : BufMem := [.init dst .full oldDst, .init src dq srcBs]
    let m₁ : BufMem := [.init dst .full finalDst, .init src dq srcBs]
    refine bufWitness_intro (m₀ := m₀) (m₁ := m₁) (F := emp) (rets := [.int .w64 dst])
      (strncpy_bufReaches envCtx.symAddr ab dst src dq oldDst srcBs n
        hn64 hDstLen hSrcOk hDstNw hSrcNw)
      (by simp only [m₀, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m₁, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

theorem strncpy_buf_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpyBufPaddedSpec dst src dq oldDst srcBs n) :=
  strncpy_buf_padded_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq oldDst srcBs n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_buf_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyBufPaddedSpec dst src dq oldDst srcBs n) := by
  rw [hsym]; exact (strncpy_buf_padded_codeAtom_ok onExit atom pl dst src dq oldDst srcBs n hMatch).mono_ctx hcode

theorem strncpy_buf_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyBufPaddedSpec dst src dq oldDst srcBs n) :=
  strncpy_buf_padded_codeAtom_sym_ok hsym hcode dst src dq oldDst srcBs n (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpyBufSpec dst src dq oldDst srcBs n) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ oldDst.length = n ∧ n ≤ srcBs.length⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo dst .full oldDst ∗ ptsTo src dq srcBs))
    (by dsimp only [strncpyBufSpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hDstEq, hSrcLe⟩ => ?_
  have hDrop : oldDst.drop n = [] := List.drop_eq_nil_of_le (by omega)
  refine Reaches.conseq ?_ (fun pc' => ?_)
    (strncpy_buf_padded_codeAtom_ok onExit atom pl dst src dq oldDst srcBs n hMatch rb 16 hsp (Nat.le_refl 16))
  · dsimp only [strncpyBufPaddedSpec]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono (ptsTo_n_lt_2_64 (n := n) (by omega)) ptsTo_noWrap)))) ?_
    refine Entails.trans (Q := ⌜n < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗
        ⌜src.toNat + srcBs.length ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
          ptsTo dst .full oldDst ∗ ptsTo src dq srcBs)) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hn64, hDstNw⟩ => pure_sepConj_elim_left fun hSrcNw => ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧
      n ≤ oldDst.length ∧ strncpySrcOk srcBs n ∧ dst.toNat + oldDst.length ≤ 2 ^ 64 ∧
      src.toNat + srcBs.length ≤ 2 ^ 64)
      ⟨hx0, hx1, hx2, hn64, by omega, Or.inl hSrcLe, hDstNw, hSrcNw⟩)) ?_; sep_perm
  · dsimp only [strncpyBufPaddedSpec, strncpyBufSpec]; rw [hDrop, List.append_nil]; exact Entails.refl _

theorem strncpy_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpyBufSpec dst src dq oldDst srcBs n) :=
  strncpy_buf_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq oldDst srcBs n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_buf_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyBufSpec dst src dq oldDst srcBs n) := by
  rw [hsym]; exact (strncpy_buf_codeAtom_ok onExit atom pl dst src dq oldDst srcBs n hMatch).mono_ctx hcode

theorem strncpy_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst srcBs : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyBufSpec dst src dq oldDst srcBs n) :=
  strncpy_buf_codeAtom_sym_ok hsym hcode dst src dq oldDst srcBs n (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s srcTail : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpyPaddedSpec dst src dq oldDst s srcTail n) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ oldDst.length⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by dsimp only [strncpyPaddedSpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hNoNul, hDstLen⟩ => ?_
  refine Reaches.conseq ?_ (fun pc' => ?_)
    (strncpy_buf_padded_codeAtom_ok onExit atom pl dst src dq oldDst (s ++ 0#8 :: srcTail) n hMatch
      rb 16 hsp (Nat.le_refl 16))
  · dsimp only [strncpyBufPaddedSpec]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono (ptsTo_n_lt_2_64 hDstLen) ptsTo_noWrap)))) ?_
    refine Entails.trans (Q := ⌜n < 2 ^ 64 ∧ dst.toNat + oldDst.length ≤ 2 ^ 64⌝ ∗
        ⌜src.toNat + (s ++ 0#8 :: srcTail).length ≤ 2 ^ 64⌝ ∗
        (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
          ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ 0#8 :: srcTail))) (by sep_perm) ?_
    refine pure_sepConj_elim_left fun ⟨hn64, hDstNw⟩ => pure_sepConj_elim_left fun hSrcNw => ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ n < 2 ^ 64 ∧
      n ≤ oldDst.length ∧ strncpySrcOk (s ++ 0#8 :: srcTail) n ∧
      dst.toNat + oldDst.length ≤ 2 ^ 64 ∧ src.toNat + (s ++ 0#8 :: srcTail).length ≤ 2 ^ 64)
      ⟨hx0, hx1, hx2, hn64, hDstLen, strncpySrcOk_of_nulTerm s srcTail n, hDstNw, hSrcNw⟩)) ?_; sep_perm
  · dsimp only [strncpyBufPaddedSpec, strncpyPaddedSpec]
    rw [cStrncpyBufBytes_nulTerm_eq s srcTail n hNoNul]; exact Entails.refl _

theorem strncpy_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpyPaddedSpec dst src dq oldDst s srcTail n) :=
  strncpy_padded_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq oldDst s srcTail n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyPaddedSpec dst src dq oldDst s srcTail n) := by
  rw [hsym]; exact (strncpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s srcTail n hMatch).mono_ctx hcode

theorem strncpy_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s srcTail : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyPaddedSpec dst src dq oldDst s srcTail n) :=
  strncpy_padded_codeAtom_sym_ok hsym hcode dst src dq oldDst s srcTail n (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (oldDst s : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpySpec dst src dq oldDst s n) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ oldDst.length = n⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo dst .full oldDst ∗ ptsTo src dq (s ++ [0#8])))
    (by dsimp only [strncpySpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hNoNul, hLen⟩ => ?_
  have hDrop : oldDst.drop n = [] := List.drop_eq_nil_of_le (by omega)
  refine Reaches.conseq ?_ (fun pc' => ?_)
    (strncpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s [] n hMatch rb 16 hsp (Nat.le_refl 16))
  · dsimp only [strncpyPaddedSpec]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ oldDst.length)
      ⟨hx0, hx1, hx2, hNoNul, by omega⟩)) ?_; sep_perm
  · dsimp only [strncpyPaddedSpec, strncpySpec]; rw [hDrop, List.append_nil]; exact Entails.refl _

theorem strncpy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpySpec dst src dq oldDst s n) :=
  strncpy_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq oldDst s n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpySpec dst src dq oldDst s n) := by
  rw [hsym]; exact (strncpy_codeAtom_ok onExit atom pl dst src dq oldDst s n hMatch).mono_ctx hcode

theorem strncpy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (oldDst s : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpySpec dst src dq oldDst s n) :=
  strncpy_codeAtom_sym_ok hsym hcode dst src dq oldDst s n (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_uninit_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac)
    (dstLen : Nat) (s srcTail : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpyUninitPaddedSpec dst src dq dstLen s srcTail n) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  refine Reaches.conseq (P' :=
      ⌜rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ dstLen⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by dsimp only [strncpyUninitPaddedSpec]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨hx0, hx1, hx2, hNoNul, hDstLen⟩ => ?_
  refine Reaches.conseq (P' := ⌜n < 2 ^ 64 ∧ dst.toNat + dstLen ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsToUninit dst dstLen ∗ ptsTo src dq (s ++ 0#8 :: srcTail)))
    (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_left _ (ptsToUninit_n_lt_2_64 hDstLen))))) (by sep_perm))
    (fun _ => Entails.refl _) ?_
  refine Reaches.pure_left fun ⟨_, hDstNw⟩ => ?_
  have hSplit : ptsToUninit dst dstLen = (ptsToUninit dst n ∗
      ptsToUninit (dst + BitVec.ofNat 64 n) (dstLen - n)) := by
    rw [← ptsToUninit_add (by omega), Nat.add_sub_cancel' hDstLen]
  refine Reaches.conseq (P' := ptsToUninit dst n ∗
      (ptsToUninit (dst + BitVec.ofNat 64 n) (dstLen - n) ∗
        CodeAtomLoaded atom pl ∗ regsOwn rb ∗ StackBelow rb.sp 16 ∗
        ptsTo src dq (s ++ 0#8 :: srcTail)))
    (by rw [hSplit]; sep_perm) (fun _ => Entails.refl _) ?_
  refine Reaches.materialize_uninit dst n fun oldDst hOldLen => ?_
  have hDrop : oldDst.drop n = [] := List.drop_eq_nil_of_le (by omega)
  have hPad := (strncpy_padded_codeAtom_ok onExit atom pl dst src dq oldDst s srcTail n hMatch).frame
    (ptsToUninit (dst + BitVec.ofNat 64 n) (dstLen - n))
  refine Reaches.conseq ?_ (fun pc' => ?_) (hPad rb 16 hsp (Nat.le_refl 16))
  · dsimp only [AbiSpec.frame, strncpyPaddedSpec]
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_intro (φ :=
      rb.x0 = dst ∧ rb.x1 = src ∧ rb.x2 = BitVec.ofNat 64 n ∧ 0#8 ∉ s ∧ n ≤ oldDst.length)
      ⟨hx0, hx1, hx2, hNoNul, by omega⟩)) ?_; sep_perm
  · dsimp only [AbiSpec.frame, strncpyPaddedSpec, strncpyUninitPaddedSpec]
    rw [hDrop, List.append_nil]; refine sepConj_mono_right _ (sepExists_mono fun _ => by sep_perm)

theorem strncpy_uninit_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac)
    (dstLen : Nat) (s srcTail : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpyUninitPaddedSpec dst src dq dstLen s srcTail n) :=
  strncpy_uninit_padded_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq dstLen s srcTail n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_uninit_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (dstLen : Nat) (s srcTail : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyUninitPaddedSpec dst src dq dstLen s srcTail n) := by
  rw [hsym]; exact (strncpy_uninit_padded_codeAtom_ok onExit atom pl dst src dq dstLen s srcTail n hMatch).mono_ctx hcode

theorem strncpy_uninit_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (dstLen : Nat) (s srcTail : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyUninitPaddedSpec dst src dq dstLen s srcTail n) :=
  strncpy_uninit_padded_codeAtom_sym_ok hsym hcode dst src dq dstLen s srcTail n (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_uninit_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strncpyUninitSpec dst src dq s n) := by
  refine AbiCallOk.conseq (spec := strncpyUninitPaddedSpec dst src dq n s [] n)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => ?_)
    (strncpy_uninit_padded_codeAtom_ok onExit atom pl dst src dq n s [] n hMatch)
  · dsimp only [strncpyUninitSpec, strncpyUninitPaddedSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hNoNul⟩ => ?_
    refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
    rw [sepConj_comm]; exact sepConj_mono (pure_intro ⟨hx0, hx1, hx2, hNoNul, Nat.le_refl _⟩) (Entails.refl _)
  · dsimp only [strncpyUninitPaddedSpec, strncpyUninitSpec]; rw [Nat.sub_self, ptsToUninit_zero]; sep_perm

theorem strncpy_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id) (CodeAtomLoaded (strncpyAtomOf id) pl)
      (strncpyUninitSpec dst src dq s n) :=
  strncpy_uninit_codeAtom_ok onExit (strncpyAtomOf id) pl dst src dq s n
    (matchesNoRelocAtom_strncpyAtomOf id)

theorem strncpy_uninit_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr atom.id) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncpyCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyUninitSpec dst src dq s n) := by
  rw [hsym]; exact (strncpy_uninit_codeAtom_ok onExit atom pl dst src dq s n hMatch).mono_ctx hcode

theorem strncpy_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncpy" = pl.atomAddr id) (hcode : ctx ⊢ CodeAtomLoaded (strncpyAtomOf id) pl)
    (dst src : BitVec 64) (dq : Dfrac) (s : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncpy") ctx (strncpyUninitSpec dst src dq s n) :=
  strncpy_uninit_codeAtom_sym_ok hsym hcode dst src dq s n (matchesNoRelocAtom_strncpyAtomOf id)

end

end VerifiedLibraries.Musl
