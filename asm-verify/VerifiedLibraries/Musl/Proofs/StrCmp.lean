/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.StrCmp
public import VerifiedLibraries.Musl.Proofs.StrCmpAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.StrcmpV4
import VerifiedLibraries.Musl.Generated.StrncmpV4

/-!
# ProofLib V5 String-Comparison Proofs (`VerifiedLibraries.Musl.Proofs.StrCmp`)

Canonical zero-relocation ProofLib V5 (Tier 1 `BufReaches` + `Mem2RegPlan.empty`) proofs for stock
Zig 0.17.1 / musl `strcmp` and `strncmp` (`stackNeed = 16`, `0` relocations) backed by out-of-source
generated `NoTpidr` V4/V5 certificates (`Generated/{StrcmpV4,StrncmpV4}`):
1. `strcmp` (`strcmpPaddedSpec`, `strcmpSpec`, `strcmpSameBufSpec`, `strcmpSelfSpec`)
2. `strncmp` (`strncmpPaddedSpec`, `strncmpSpec`, `strncmpBufSpec`, `strncmpSameBufSpec`,
   `strncmpBufSameBufSpec`, `strncmpSelfSpec`)
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.StrcmpV4 VerifiedLibraries.Musl.Generated.StrncmpV4

/-! ## 1. Shared Bitvector, Agreement & Buffer-Read Helpers -/

private theorem matches_strcmpAtomOf (id : AtomId) :
    matchesNoRelocAtom strcmpCanonAtom (strcmpAtomOf id) = true := by
  simp [matchesNoRelocAtom, strcmpCanonAtom, strcmpAtomOf]

private theorem matches_strncmpAtomOf (id : AtomId) :
    matchesNoRelocAtom strncmpCanonAtom (strncmpAtomOf id) = true := by
  simp [matchesNoRelocAtom, strncmpCanonAtom, strncmpAtomOf]

private theorem ptsTo_agree_prefix_if_eq {p1 p2 : BitVec 64} {dq1 dq2 : Dfrac}
    {bs1 bs2 : List (BitVec 8)}
    (h1 : bs1.length ≤ 2 ^ 64) (h2 : bs2.length ≤ 2 ^ 64) :
    (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) ⊢
      ⌜p1 = p2 → bs1.take (min bs1.length bs2.length) = bs2.take (min bs1.length bs2.length)⌝ ∗
        (ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2) := by
  by_cases hp : p1 = p2
  · subst hp
    refine assert_pure_left ?_
    let k := min bs1.length bs2.length
    have hsp1 : ptsTo p1 dq1 bs1 =
        (ptsTo p1 dq1 (bs1.take k) ∗
         ptsTo (p1 + BitVec.ofNat 64 (bs1.take k).length) dq1 (bs1.drop k)) := by
      conv => lhs; rw [← List.take_append_drop k bs1]
      exact ptsTo_append (by simp; omega)
    have hsp2 : ptsTo p1 dq2 bs2 =
        (ptsTo p1 dq2 (bs2.take k) ∗
         ptsTo (p1 + BitVec.ofNat 64 (bs2.take k).length) dq2 (bs2.drop k)) := by
      conv => lhs; rw [← List.take_append_drop k bs2]
      exact ptsTo_append (by simp; omega)
    rw [hsp1, hsp2]
    have hlen : (bs1.take k).length = (bs2.take k).length := by simp [k]
    refine Entails.trans (Q := (ptsTo p1 dq1 (bs1.take k) ∗ ptsTo p1 dq2 (bs2.take k)) ∗
        (ptsTo (p1 + BitVec.ofNat 64 (bs1.take k).length) dq1 (bs1.drop k) ∗
         ptsTo (p1 + BitVec.ofNat 64 (bs2.take k).length) dq2 (bs2.drop k))) (by sep_perm) ?_
    refine Entails.trans (sepConj_elim_left _ _) ?_
    exact Entails.trans (ptsTo_agree hlen) (pure_elim fun h => pure_intro fun _ => h)
  · exact pure_sepConj_intro_left (fun h => absurd h hp) (Entails.refl _)

private theorem bufCell_read_extract_w8 {base : BitVec 64} {dq : Dfrac} {buf s : List (BitVec 8)}
    {off : Nat} (hbound : buf.length ≤ 2 ^ 64) (hlen : off + s.length ≤ buf.length)
    (hext : buf.extract off (off + s.length) = s) :
    ∀ i (hi : i < s.length),
      (BufCell.init base dq buf).read ((base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i) .w8 =
        some (.int .w8 (s[i]'hi)) := by
  intro i hi
  have haddr : (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 i =
      base + BitVec.ofNat 64 (off + i) := by
    rw [BitVec.add_assoc, ofNat64_add]
  rw [haddr, BufCell.read_init_w8 base dq buf (off + i) hbound (by omega)]
  congr 2
  have hget : (buf.extract off (off + s.length))[i]'(by rw [hext]; exact hi) = s[i]'hi := by
    simp [hext]
  rw [← hget]
  simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]

private theorem trunc32_zext64_bv8 (b : BitVec 8) :
    (b.zeroExtend 64).truncate 32 = b.zeroExtend 32 := by
  revert b; decide

private theorem ult_zext32_bv8 (a b : BitVec 8) :
    BitVec.ult (a.zeroExtend 32) (b.zeroExtend 32) = decide (a.toNat < b.toNat) := by
  have ha : a.toNat < 256 := a.isLt
  have hb : b.toNat < 256 := b.isLt
  simp [BitVec.ult, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]

private theorem v5_byteCmpSign32_ult (a b : BitVec 8) :
    ((if BitVec.ult (a.zeroExtend 32) (b.zeroExtend 32) then 4294967295#32 else 1#32).zeroExtend 64) =
      (byteCmpSign32 a b).zeroExtend 64 := by
  rw [ult_zext32_bv8]
  unfold byteCmpSign32
  by_cases h : a.toNat < b.toNat <;> simp [h]

private theorem bv64_ule_ofNat_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ule (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp [BitVec.ule, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

private theorem off_eq_of_base_add_eq {base : BitVec 64} {off1 off2 len : Nat}
    (h1 : off1 < len) (h2 : off2 < len) (hbnd : base.toNat + len ≤ 2 ^ 64)
    (heq : base + BitVec.ofNat 64 off1 = base + BitVec.ofNat 64 off2) :
    off1 = off2 := by
  have hbv : BitVec.ofNat 64 off1 = BitVec.ofNat 64 off2 := by bv_omega
  have htn := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off1 < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : off2 < 2 ^ 64)] at htn
  exact htn

private theorem take_extract_succ (buf : List (BitVec 8)) (off n : Nat) :
    (buf.extract off (off + (n + 1))).take n = buf.extract off (off + n) := by
  rw [extract_add_eq_readSlice, extract_add_eq_readSlice]
  unfold readSlice
  rw [List.take_take, Nat.min_eq_left (Nat.le_succ n)]

private theorem nulTerm_idx_lt_of_ne_zero {s : List (BitVec 8)} {k : Nat}
    (hlt : k < (s ++ [0#8]).length) (hnz : (s ++ [0#8])[k]'hlt ≠ 0#8) : k < s.length := by
  have hle : k ≤ s.length := by simp at hlt; omega
  rcases Nat.lt_or_eq_of_le hle with h | rfl
  · exact h
  · exfalso; apply hnz
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp

private theorem sameBuf_extract_eq_nulTerm {buf s1 s2 : List (BitVec 8)} {off : Nat}
    (hno1 : 0#8 ∉ s1) (hno2 : 0#8 ∉ s2)
    (hext1 : buf.extract off (off + s1.length + 1) = s1 ++ [0#8])
    (hext2 : buf.extract off (off + s2.length + 1) = s2 ++ [0#8]) :
    s1 = s2 := by
  refine eq_of_nulTerm_prefix_agree (t1 := []) (t2 := []) hno1 hno2 ?_
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi1' : i < (s1 ++ [0#8]).length := by rw [List.length_take] at hi1; omega
  have hi2' : i < (s2 ++ [0#8]).length := by rw [List.length_take] at hi1; omega
  simp only [List.getElem_take]
  have hg1 : (buf.extract off (off + s1.length + 1))[i]'(by rw [hext1]; exact hi1') =
      (s1 ++ [0#8])[i]'hi1' := by simp [hext1]
  have hg2 : (buf.extract off (off + s2.length + 1))[i]'(by rw [hext2]; exact hi2') =
      (s2 ++ [0#8])[i]'hi2' := by simp [hext2]
  rw [← hg1, ← hg2]
  simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]

/-! ## 2. `strcmp` (`stackNeed = 16`, `28` insns) -/

public section

/-- Disjoint/possibly-aliased `strcmp(p1, p2)` contract over NUL-terminated buffers with
    arbitrary trailing bytes `t1`, `t2` (`stackNeed := 16`, arbitrary fractions `dq1`, `dq2`). -/
@[expose] def strcmpPaddedSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ 0#8 :: t1).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ 0#8 :: t2).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal s1 s2).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)

#derive_abi_frames strcmpPaddedSpec

/-- Disjoint/possibly-aliased `strcmp(p1, p2)` contract over exact NUL-terminated C strings. -/
@[expose] def strcmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ [0#8]).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ [0#8]).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal s1 s2).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])

#derive_abi_frames strcmpSpec

/-- Same-buffer `strcmp(base + off1, base + off2)` over a single `ptsTo base dq buf`
    (permits overlapping or identical substrings for any `dq : Dfrac`, including `.full`). -/
@[expose] def strcmpSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧ rb.x1 = base + BitVec.ofNat 64 off2 ∧
      0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      off1 + s1.length + 1 ≤ buf.length ∧ off2 + s2.length + 1 ≤ buf.length ∧
      buf.extract off1 (off1 + s1.length + 1) = s1 ++ [0#8] ∧
      buf.extract off2 (off2 + s2.length + 1) = s2 ++ [0#8] ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal s1 s2).zeroExtend 64⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strcmpSameBufSpec

/-- Zero-memory self-alias fast path `strcmp(p, p) = 0`. -/
@[expose] def strcmpSelfSpec (p : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = p ∧ rb.x1 = p⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames strcmpSelfSpec

end

private theorem strcmp_self_bufReaches (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (p : BitVec 64) (m : BufMem) :
    BufReaches (promoteFn strcmp_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 0#64] nrs) ∧ m' = m)
      0 [.int .w64 p, .int .w64 p] (initRegs Mem2RegPlan.empty) m := by
  buf_enter
  buf_pure
  buf_branch
  · buf_enter; buf_pure
    exact ⟨⟨[], rfl⟩, rfl⟩
  · rename_i hF; simp at hF

private theorem strcmp_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (p1 p2 : BitVec 64) (s1 s2 : List (BitVec 8))
    (m : BufMem) (cell1 cell2 : Nat) (c1 c2 : BufCell)
    (hGet1 : m[cell1]? = some c1) (hGet2 : m[cell2]? = some c2)
    (hno1 : 0#8 ∉ s1) (hno2 : 0#8 ∉ s2)
    (hlen1 : s1.length + 1 ≤ 2 ^ 64) (hlen2 : s2.length + 1 ≤ 2 ^ 64)
    (hAlias : p1 = p2 → s1 = s2)
    (hRead1 : ∀ i (hi : i < (s1 ++ [0#8]).length),
      c1.read (p1 + BitVec.ofNat 64 i) .w8 = some (.int .w8 ((s1 ++ [0#8])[i]'hi)))
    (hRead2 : ∀ i (hi : i < (s2 ++ [0#8]).length),
      c2.read (p2 + BitVec.ofNat 64 i) .w8 = some (.int .w8 ((s2 ++ [0#8])[i]'hi))) :
    BufReaches (promoteFn strcmp_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 ((pureStrcmpVal s1 s2).zeroExtend 64)] nrs) ∧ m' = m)
      0 [.int .w64 p1, .int .w64 p2] (initRegs Mem2RegPlan.empty) m := by
  by_cases hEqPtr : p1 = p2
  · have hEqS : s1 = s2 := hAlias hEqPtr
    subst hEqPtr; subst hEqS
    simpa [pureStrcmpVal_self] using strcmp_self_bufReaches symAddr ab p1 m
  · let pfn := promoteFn strcmp_l2 Mem2RegPlan.empty
    let Stop : StepOutcome → BufMem → Prop :=
      fun out m' => (∃ nrs, out = .ret [.int .w64 ((pureStrcmpVal s1 s2).zeroExtend 64)] nrs) ∧ m' = m
    -- Loop block 3: `idx + rem = min s1.length s2.length + 2`, `1 ≤ idx`.
    have hLoop :
        ∀ (rem idx : Nat) (hidxPos : 1 ≤ idx)
          (hsum : idx + rem = min s1.length s2.length + 2) (_hpos : 0 < rem),
          (∀ j (_ : j < idx),
            (s1 ++ [0#8])[j]'(by simp; omega) = (s2 ++ [0#8])[j]'(by simp; omega)) →
          (∀ j (_ : j < idx - 1),
            (s1 ++ [0#8])[j]'(by simp; omega) ≠ 0#8) →
          BufReaches pfn symAddr ab 0#64 Stop 3
            [.int .w64 p1, .int .w64 p2,
             .int .w64 (((s1 ++ [0#8])[idx - 1]'(by simp; omega)).zeroExtend 64),
             .int .w64 (BitVec.ofNat 64 idx)]
            [] m := by
      intro rem
      induction rem with
      | zero => intro _ _ _ hpos; omega
      | succ rem' ih =>
        intro idx hidxPos hsum _ hpreEq hpreNz
        have hprev1 : idx - 1 < (s1 ++ [0#8]).length := by simp; omega
        have hprev2 : idx - 1 < (s2 ++ [0#8]).length := by simp; omega
        let bp := (s1 ++ [0#8])[idx - 1]'hprev1
        buf_enter
        buf_pure
        buf_branch
        · -- `bp = 0#8` → both reached NUL → return `0`
          rename_i hbpz32
          rw [trunc32_zext64_bv8, beq_iff_eq] at hbpz32
          have hbpz : bp = 0#8 := (zext32_eq_iff bp 0#8).mp hbpz32
          have hZero : pureStrcmpVal s1 s2 = 0#32 :=
            pureStrcmpVal_of_prefix_eq_nul s1 s2 [] [] (idx - 1) hprev1 hprev2 hno1 hno2
              (fun j hj => ⟨hpreEq j (by omega), hpreNz j hj⟩)
              hbpz (by rw [← hpreEq (idx - 1) (by omega)]; exact hbpz)
          buf_enter; buf_pure
          refine ⟨⟨[], ?_⟩, rfl⟩
          simp [hZero]
        · -- `bp ≠ 0#8` → block 4
          rename_i hbpnz32
          have hbpnz : bp ≠ 0#8 := fun h => by
            rw [trunc32_zext64_bv8] at hbpnz32
            dsimp only [bp] at h; simp [h] at hbpnz32
          have hlt1 : idx - 1 < s1.length := nulTerm_idx_lt_of_ne_zero hprev1 hbpnz
          have hbp2nz : (s2 ++ [0#8])[idx - 1]'hprev2 ≠ 0#8 := by
            rw [← hpreEq (idx - 1) (by omega)]; exact hbpnz
          have hlt2 : idx - 1 < s2.length := nulTerm_idx_lt_of_ne_zero hprev2 hbp2nz
          have hidx_lt64 : idx < 2 ^ 64 := by omega
          buf_enter
          buf_pure
          buf_branch
          · -- `idx == 0` (impossible since `1 ≤ idx < 2^64`)
            rename_i hZeroIdx
            have hEq0 : BitVec.ofNat 64 idx = 0#64 := by simpa using hZeroIdx
            have ht := congrArg BitVec.toNat hEq0
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx_lt64] at ht
            omega
          · -- `idx ≠ 0` → block 5: load `p1[idx]`, `p2[idx]`
            have h1 : idx < (s1 ++ [0#8]).length := by simp; omega
            have h2 : idx < (s2 ++ [0#8]).length := by simp; omega
            let b1 := (s1 ++ [0#8])[idx]'h1
            let b2 := (s2 ++ [0#8])[idx]'h2
            buf_enter
            buf_pure 1
            buf_load cell1
            · exact hGet1
            · exact hRead1 idx h1
            buf_pure 2
            buf_load cell2
            · exact hGet2
            · exact hRead2 idx h2
            buf_pure
            buf_branch
            · -- `b1 = b2` → continue loop at `idx + 1`
              rename_i hEqB32
              have hEqB : b1 = b2 := (zext32_eq_iff _ _).mp (by simpa using hEqB32)
              have hpreEq' : ∀ j (_ : j < idx + 1),
                  (s1 ++ [0#8])[j]'(by simp; omega) = (s2 ++ [0#8])[j]'(by simp; omega) := by
                intro j hj
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
                · exact hpreEq j hlt
                · exact hEqB
              have hpreNz' : ∀ j (_ : j < idx + 1 - 1),
                  (s1 ++ [0#8])[j]'(by simp; omega) ≠ 0#8 := by
                intro j hj
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < (idx - 1) + 1)) with hlt | rfl
                · exact hpreNz j hlt
                · exact hbpnz
              rw [ofNat64_add idx 1]
              exact ih (idx + 1) (by omega) (by omega) (by omega) hpreEq' hpreNz'
            · -- `b1 ≠ b2` → block 6
              rename_i hNeB32
              have hNeB : b1 ≠ b2 := fun h => by
                dsimp only [b1, b2] at h; simp [h] at hNeB32
              have hidx1_lt64 : idx + 1 < 2 ^ 64 := by
                by_cases hb1z : b1 = 0#8
                · have hb2nz : b2 ≠ 0#8 := fun h => hNeB (hb1z.trans h.symm)
                  have := nulTerm_idx_lt_of_ne_zero h2 hb2nz
                  omega
                · have := nulTerm_idx_lt_of_ne_zero h1 hb1z
                  omega
              buf_enter
              buf_pure
              buf_branch
              · rename_i hWrap
                have hEq0 : BitVec.ofNat 64 idx + 1#64 = 0#64 := by simpa using hWrap
                rw [ofNat64_add idx 1] at hEq0
                have ht := congrArg BitVec.toNat hEq0
                simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx1_lt64] at ht
              · have hVal : pureStrcmpVal s1 s2 = byteCmpSign32 b1 b2 :=
                  pureStrcmpVal_of_prefix_diff s1 s2 [] [] idx h1 h2 hno1 hno2
                    (fun j hj => ⟨hpreEq j hj, by
                      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : j < (idx - 1) + 1)) with hlt | rfl
                      · exact hpreNz j hlt
                      · exact hbpnz⟩)
                    hNeB
                buf_enter; buf_pure
                buf_enter; buf_pure
                refine ⟨⟨[], ?_⟩, rfl⟩
                congr 3
                rw [hVal, trunc32_zext64_bv8, trunc32_zext64_bv8]
                exact v5_byteCmpSign32_ult b1 b2
    -- Entry block 0 → block 1 → block 2 → block 3 (or early exit)
    buf_enter
    buf_pure
    buf_branch
    · rename_i hT
      exact absurd (by simpa using hT) hEqPtr
    · have h01 : 0 < (s1 ++ [0#8]).length := by simp
      have h02 : 0 < (s2 ++ [0#8]).length := by simp
      let b1 := (s1 ++ [0#8])[0]'h01
      let b2 := (s2 ++ [0#8])[0]'h02
      buf_enter
      buf_load cell1
      · exact hGet1
      · simpa [BitVec.add_zero] using hRead1 0 h01
      buf_pure
      buf_load cell2
      · exact hGet2
      · simpa [BitVec.add_zero] using hRead2 0 h02
      buf_pure
      buf_branch
      · -- `b1 ≠ b2` → immediate return
        rename_i hNe0
        have hNeB : b1 ≠ b2 := fun h => by dsimp only [b1, b2] at h; simp [h] at hNe0
        have hVal : pureStrcmpVal s1 s2 = byteCmpSign32 b1 b2 :=
          pureStrcmpVal_of_prefix_diff s1 s2 [] [] 0 h01 h02 hno1 hno2 (fun _ hj => by omega) hNeB
        buf_enter; buf_pure
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        congr 3
        rw [hVal, trunc32_zext64_bv8, trunc32_zext64_bv8]
        exact v5_byteCmpSign32_ult b1 b2
      · -- `b1 = b2` → block 2 → loop block 3 with `idx = 1`
        rename_i hEq0
        have hEqB : b1 = b2 := (zext32_eq_iff _ _).mp (by simpa using hEq0)
        buf_enter; buf_pure
        exact hLoop (min s1.length s2.length + 1) 1 (Nat.le_refl 1) (by omega) (by omega)
          (fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; exact hEqB)
          (fun _ hj => by omega)

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strcmp` over NUL-terminated buffers with trailing bytes
    (`0` relocations, `NoTpidr`; handles `p1 = p2` without requiring disjointness). -/
theorem strcmp_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcmp_ccTable
  have hLower := strcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let buf1 := s1 ++ 0#8 :: t1
  let buf2 := s2 ++ 0#8 :: t2
  let mem : SepProp := ptsTo p1 dq1 buf1 ∗ ptsTo p2 dq2 buf2
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
          p1.toNat + buf1.length ≤ 2 ^ 64 ∧ p2.toNat + buf2.length ≤ 2 ^ 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = (pureStrcmpVal s1 s2).zeroExtend 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hno1, hno2, hb1, hb2⟩ => ?_
    subst x0; subst x1
    refine Entails.trans (ptsTo_agree_prefix_if_eq (by omega) (by omega)) ?_
    refine pure_sepConj_elim_left fun hAgree => ?_
    let m : BufMem := [.init p1 dq1 buf1, .init p2 dq2 buf2]
    have hAlias : p1 = p2 → s1 = s2 := fun hp => eq_of_nulTerm_prefix_agree hno1 hno2 (hAgree hp)
    have hRead1 : ∀ i (hi : i < (s1 ++ [0#8]).length),
        (BufCell.init p1 dq1 buf1).read (p1 + BitVec.ofNat 64 i) .w8 =
          some (.int .w8 ((s1 ++ [0#8])[i]'hi)) := by
      intro i hi
      have hi' : i < buf1.length := by simp [buf1] at *; omega
      rw [BufCell.read_init_w8 p1 dq1 buf1 i (by omega) hi']
      congr 2
      by_cases hlt : i < s1.length
      · simp [buf1, List.getElem_append_left hlt]
      · have hEq : i = s1.length := by simp at hi; omega
        subst hEq; simp [buf1]
    have hRead2 : ∀ i (hi : i < (s2 ++ [0#8]).length),
        (BufCell.init p2 dq2 buf2).read (p2 + BitVec.ofNat 64 i) .w8 =
          some (.int .w8 ((s2 ++ [0#8])[i]'hi)) := by
      intro i hi
      have hi' : i < buf2.length := by simp [buf2] at *; omega
      rw [BufCell.read_init_w8 p2 dq2 buf2 i (by omega) hi']
      congr 2
      by_cases hlt : i < s2.length
      · simp [buf2, List.getElem_append_left hlt]
      · have hEq : i = s2.length := by simp at hi; omega
        subst hEq; simp [buf2]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((pureStrcmpVal s1 s2).zeroExtend 64)])
      (strcmp_bufReaches envCtx.symAddr ab p1 p2 s1 s2 m 0 1 _ _ rfl rfl
        hno1 hno2 (by simp [buf1] at hb1; omega) (by simp [buf2] at hb2; omega)
        hAlias hRead1 hRead2)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; dsimp only [mem]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for `strcmp` (padded) over `strcmpAtomOf id`. -/
theorem strcmp_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcmpAtomOf id) pl) (strcmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) :=
  strcmp_padded_codeAtom_ok onExit (strcmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 t1 t2
    (matches_strcmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strcmp` (padded) over any matching `CodeAtom`. -/
theorem strcmp_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcmp") ctx (strcmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strcmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 t1 t2 hMatch)

/-- Symbol-address ProofLib V5 proof for `strcmp` (padded) over `strcmpAtomOf id`. -/
theorem strcmp_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcmp") ctx (strcmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) :=
  strcmp_padded_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 t1 t2 (matches_strcmpAtomOf id)

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strcmp` over exact NUL-terminated C strings. -/
theorem strcmp_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcmpSpec p1 p2 dq1 dq2 s1 s2) :=
  strcmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 [] [] hMatch

/-- `AtomId`-parametric ProofLib V5 proof for `strcmp` over `strcmpAtomOf id`. -/
theorem strcmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcmpAtomOf id) pl) (strcmpSpec p1 p2 dq1 dq2 s1 s2) :=
  strcmp_codeAtom_ok onExit (strcmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 (matches_strcmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strcmp` over any matching `CodeAtom`. -/
theorem strcmp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcmp") ctx (strcmpSpec p1 p2 dq1 dq2 s1 s2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strcmp_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 hMatch)

/-- Symbol-address ProofLib V5 proof for `strcmp` over `strcmpAtomOf id`. -/
theorem strcmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcmp") ctx (strcmpSpec p1 p2 dq1 dq2 s1 s2) :=
  strcmp_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 (matches_strcmpAtomOf id)

/-- Same-buffer `strcmp` proof over any matching `CodeAtom`. -/
theorem strcmp_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcmpSameBufSpec base dq buf off1 off2 s1 s2) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcmp_ccTable
  have hLower := strcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let p1 := base + BitVec.ofNat 64 off1
  let p2 := base + BitVec.ofNat 64 off2
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
          off1 + s1.length + 1 ≤ buf.length ∧ off2 + s2.length + 1 ≤ buf.length ∧
          buf.extract off1 (off1 + s1.length + 1) = s1 ++ [0#8] ∧
          buf.extract off2 (off2 + s2.length + 1) = s2 ++ [0#8] ∧
          base.toNat + buf.length ≤ 2 ^ 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = (pureStrcmpVal s1 s2).zeroExtend 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left
      fun ⟨hx0, hx1, hno1, hno2, hb1, hb2, hext1, hext2, hnw⟩ => ?_
    subst x0; subst x1
    have hAlias : p1 = p2 → s1 = s2 := fun hp => by
      have hoff : off1 = off2 := off_eq_of_base_add_eq (by omega) (by omega) hnw hp
      subst hoff
      exact sameBuf_extract_eq_nulTerm hno1 hno2 hext1 hext2
    let m : BufMem := [.init base dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((pureStrcmpVal s1 s2).zeroExtend 64)])
      (strcmp_bufReaches envCtx.symAddr ab p1 p2 s1 s2 m 0 0 _ _ rfl rfl
        hno1 hno2 (by omega) (by omega) hAlias
        (bufCell_read_extract_w8 (by omega) (by simp; omega) (by simpa [Nat.add_assoc] using hext1))
        (bufCell_read_extract_w8 (by omega) (by simp; omega) (by simpa [Nat.add_assoc] using hext2)))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- Same-buffer `strcmp` proof over `strcmpAtomOf id`. -/
theorem strcmp_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcmpAtomOf id) pl) (strcmpSameBufSpec base dq buf off1 off2 s1 s2) :=
  strcmp_same_buf_codeAtom_ok onExit (strcmpAtomOf id) pl base dq buf off1 off2 s1 s2
    (matches_strcmpAtomOf id)

/-- Zero-memory self-alias fast path `strcmp(p, p) = 0` over any matching `CodeAtom`. -/
theorem strcmp_self_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p : BitVec 64)
    (hMatch : matchesNoRelocAtom strcmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcmpSelfSpec p) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcmp_ccTable
  have hLower := strcmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 2) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with | [x0, x1] => ⌜x0 = p ∧ x1 = p⌝ | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_elim fun ⟨hx0, hx1⟩ => ?_
    subst x0; subst x1
    refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp) (rets := [.int .w64 0#64])
      (strcmp_self_bufReaches envCtx.symAddr ab p [])
      (by rw [interpBufMem_arm64_nil]; sep_perm)
      (by rw [interpBufMem_arm64_nil]; exact pure_intro rfl)

/-- Zero-memory self-alias fast path `strcmp(p, p) = 0` over `strcmpAtomOf id`. -/
theorem strcmp_self_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcmpAtomOf id) pl) (strcmpSelfSpec p) :=
  strcmp_self_codeAtom_ok onExit (strcmpAtomOf id) pl p (matches_strcmpAtomOf id)

end

/-! ## 3. `strncmp` (`stackNeed = 16`, `33` insns) -/

public section

/-- Disjoint/possibly-aliased `strncmp(p1, p2, n)` contract over NUL-terminated buffers with
    arbitrary trailing bytes `t1`, `t2` (`stackNeed := 16`, arbitrary fractions `dq1`, `dq2`). -/
@[expose] def strncmpPaddedSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = n ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ 0#8 :: t1).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ 0#8 :: t2).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)

#derive_abi_frames strncmpPaddedSpec

/-- Disjoint/possibly-aliased `strncmp(p1, p2, n)` contract over exact NUL-terminated C strings. -/
@[expose] def strncmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = n ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ [0#8]).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ [0#8]).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])

#derive_abi_frames strncmpSpec

/-- Raw-buffer `strncmp(p1, p2, n)` contract without NUL termination (requires `n + 1` readable
    bytes in both buffers due to Zig 0.17.1 `strncmp`'s 1-byte read-ahead). -/
@[expose] def strncmpBufSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = n ∧
      n + 1 ≤ bs1.length ∧ n + 1 ≤ bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrncmpVal n bs1 bs2).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2

#derive_abi_frames strncmpBufSpec

/-- Same-buffer `strncmp(base + off1, base + off2, n)` for NUL-terminated substrings inside
    a single `ptsTo base dq buf`. -/
@[expose] def strncmpSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧ rb.x1 = base + BitVec.ofNat 64 off2 ∧
      rb.x2.toNat = n ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      off1 + s1.length + 1 ≤ buf.length ∧ off2 + s2.length + 1 ≤ buf.length ∧
      buf.extract off1 (off1 + s1.length + 1) = s1 ++ [0#8] ∧
      buf.extract off2 (off2 + s2.length + 1) = s2 ++ [0#8] ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strncmpSameBufSpec

/-- Same-buffer raw-slice `strncmp(base + off1, base + off2, n)` inside a single
    `ptsTo base dq buf` (requires `n + 1` readable bytes from each offset). -/
@[expose] def strncmpBufSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧ rb.x1 = base + BitVec.ofNat 64 off2 ∧
      rb.x2.toNat = n ∧
      off1 + n + 1 ≤ buf.length ∧ off2 + n + 1 ≤ buf.length ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = (pureStrncmpVal n (buf.extract off1 (off1 + n)) (buf.extract off2 (off2 + n))).zeroExtend 64⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strncmpBufSameBufSpec

/-- Zero-memory self-alias fast path `strncmp(p, p, n) = 0`. -/
@[expose] def strncmpSelfSpec (p : BitVec 64) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = p ∧ rb.x1 = p ∧ rb.x2.toNat = n⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames strncmpSelfSpec

end

private theorem strncmp_self_bufReaches (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (p n64 : BitVec 64) (m : BufMem) :
    BufReaches (promoteFn strncmp_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 0#64] nrs) ∧ m' = m)
      0 [.int .w64 p, .int .w64 p, .int .w64 n64] (initRegs Mem2RegPlan.empty) m := by
  buf_enter
  buf_pure
  buf_branch
  · buf_enter; buf_pure
    exact ⟨⟨[], rfl⟩, rfl⟩
  · rename_i hF; simp at hF

private theorem strncmp_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (p1 p2 n64 : BitVec 64) (sl1 sl2 : List (BitVec 8))
    (m : BufMem) (cell1 cell2 : Nat) (c1 c2 : BufCell)
    (hGet1 : m[cell1]? = some c1) (hGet2 : m[cell2]? = some c2)
    (hlen1 : 0 < sl1.length) (hlen2 : 0 < sl2.length)
    (hStep1 : ∀ k (hk : k < sl1.length), k < n64.toNat → sl1[k]'hk ≠ 0#8 → k + 1 < sl1.length)
    (hStep2 : ∀ k (hk : k < sl2.length), k < n64.toNat → sl2[k]'hk ≠ 0#8 → k + 1 < sl2.length)
    (hAlias : p1 = p2 → pureStrncmpVal n64.toNat sl1 sl2 = 0#32)
    (hRead1 : ∀ i (hi : i < sl1.length),
      c1.read (p1 + BitVec.ofNat 64 i) .w8 = some (.int .w8 (sl1[i]'hi)))
    (hRead2 : ∀ i (hi : i < sl2.length),
      c2.read (p2 + BitVec.ofNat 64 i) .w8 = some (.int .w8 (sl2[i]'hi))) :
    BufReaches (promoteFn strncmp_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 ((pureStrncmpVal n64.toNat sl1 sl2).zeroExtend 64)] nrs) ∧
        m' = m)
      0 [.int .w64 p1, .int .w64 p2, .int .w64 n64] (initRegs Mem2RegPlan.empty) m := by
  by_cases hEqPtr : p1 = p2
  · have h0 : pureStrncmpVal n64.toNat sl1 sl2 = 0#32 := hAlias hEqPtr
    subst hEqPtr
    simpa [h0] using strncmp_self_bufReaches symAddr ab p1 n64 m
  · let n := n64.toNat
    have hn_lt : n < 2 ^ 64 := n64.isLt
    have hn64 : BitVec.ofNat 64 n = n64 := by simp [n]
    let pfn := promoteFn strncmp_l2 Mem2RegPlan.empty
    let Stop : StepOutcome → BufMem → Prop :=
      fun out m' =>
        (∃ nrs, out = .ret [.int .w64 ((pureStrncmpVal n sl1 sl2).zeroExtend 64)] nrs) ∧ m' = m
    -- Loop block 3: `k + rem = n + 1`.
    have hLoop :
        ∀ (rem k : Nat) (hk1 : k < sl1.length) (hk2 : k < sl2.length)
          (hsum : k + rem = n + 1) (_hpos : 0 < rem),
          (∀ j (_ : j ≤ k), sl1[j]'(by omega) = sl2[j]'(by omega)) →
          (∀ j (_ : j < k), sl1[j]'(by omega) ≠ 0#8) →
          BufReaches pfn symAddr ab 0#64 Stop 3
            [.int .w64 (BitVec.ofNat 64 n),
             .int .w64 ((sl1[k]'hk1).zeroExtend 64),
             .int .w64 (p2 + 1#64),
             .int .w64 (p1 + 1#64),
             .int .w64 (BitVec.ofNat 64 k)]
            [] m := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ hpos; omega
      | succ rem' ih =>
        intro k hk1 hk2 hsum _ hpreEq hpreNz
        have hk_lt64 : k < 2 ^ 64 := by omega
        let bk := sl1[k]'hk1
        buf_enter
        buf_pure
        buf_branch
        · -- `bk = 0#8` → both reached NUL → return `0`
          rename_i hbkz32
          rw [trunc32_zext64_bv8, beq_iff_eq] at hbkz32
          have hbkz : bk = 0#8 := (zext32_eq_iff bk 0#8).mp hbkz32
          have hZero : pureStrncmpVal n sl1 sl2 = 0#32 :=
            pureStrncmpVal_of_prefix_eq_nul n sl1 sl2 k hk1 hk2
              (fun j hj => ⟨hpreEq j (by omega), hpreNz j hj⟩)
              hbkz (by rw [← hpreEq k (Nat.le_refl k)]; exact hbkz)
          buf_enter; buf_pure
          refine ⟨⟨[], ?_⟩, rfl⟩
          simp [hZero]
        · -- `bk ≠ 0#8` → block 4: check `n ≤ k`
          rename_i hbknz32
          have hbknz : bk ≠ 0#8 := fun h => by
            rw [trunc32_zext64_bv8] at hbknz32
            dsimp only [bk] at h; simp [h] at hbknz32
          buf_enter
          buf_pure
          buf_branch
          · -- `n ≤ k` → matched all `n` bytes → return `0`
            rename_i hgeBv
            rw [bv64_ule_ofNat_of_lt hn_lt hk_lt64] at hgeBv
            have hge : n ≤ k := of_decide_eq_true hgeBv
            have hZero : pureStrncmpVal n sl1 sl2 = 0#32 :=
              pureStrncmpVal_of_prefix_eq_bound n sl1 sl2 n (by omega) (by omega)
                (Nat.le_refl n) (fun j hj => hpreEq j (by omega))
            buf_enter; buf_pure
            refine ⟨⟨[], ?_⟩, rfl⟩
            simp [hZero]
          · -- `k < n` → block 5: load `p1[k + 1]` and `p2[k + 1]`
            rename_i hltBv
            rw [bv64_ule_ofNat_of_lt hn_lt hk_lt64] at hltBv
            have hkn : k < n := Classical.byContradiction fun h => by
              have : decide (n ≤ k) = true := decide_eq_true (by omega)
              rw [this] at hltBv; exact hltBv rfl
            have hk1' : k + 1 < sl1.length := hStep1 k hk1 hkn hbknz
            have hk2' : k + 1 < sl2.length :=
              hStep2 k hk2 hkn (by rw [← hpreEq k (Nat.le_refl k)]; exact hbknz)
            let b1 := sl1[k + 1]'hk1'
            let b2 := sl2[k + 1]'hk2'
            buf_enter
            buf_pure
            buf_load cell1
            · exact hGet1
            · have haddr : p1 + 1#64 + BitVec.ofNat 64 k = p1 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.add_assoc, BitVec.add_comm 1#64, ofNat64_add k 1]
              rw [haddr]; exact hRead1 (k + 1) hk1'
            buf_pure
            buf_load cell2
            · exact hGet2
            · have haddr : p2 + 1#64 + BitVec.ofNat 64 k = p2 + BitVec.ofNat 64 (k + 1) := by
                rw [BitVec.add_assoc, BitVec.add_comm 1#64, ofNat64_add k 1]
              rw [haddr]; exact hRead2 (k + 1) hk2'
            buf_pure
            buf_branch
            · -- `b1 = b2` → loop to block 3 with `k + 1`
              rename_i hEqB32
              have hEqB : b1 = b2 := (zext32_eq_iff _ _).mp (by simpa using hEqB32)
              have hpreEq' : ∀ j (_ : j ≤ k + 1), sl1[j]'(by omega) = sl2[j]'(by omega) := by
                intro j hj
                rcases Nat.lt_or_eq_of_le hj with hlt | rfl
                · exact hpreEq j (Nat.le_of_lt_succ hlt)
                · exact hEqB
              have hpreNz' : ∀ j (_ : j < k + 1), sl1[j]'(by omega) ≠ 0#8 := by
                intro j hj
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
                · exact hpreNz j hlt
                · exact hbknz
              rw [ofNat64_add k 1]
              exact ih (k + 1) hk1' hk2' (by omega) (by omega) hpreEq' hpreNz'
            · -- `b1 ≠ b2` → exit block: check `n ≤ k + 1`
              rename_i hNeB32
              have hNeB : b1 ≠ b2 := fun h => by dsimp only [b1, b2] at h; simp [h] at hNeB32
              rw [ofNat64_add k 1]
              buf_enter; buf_pure
              buf_enter; buf_pure
              buf_enter; buf_pure
              refine ⟨⟨[], ?_⟩, rfl⟩
              congr 3
              rw [bv64_ule_ofNat_of_lt hn_lt (by omega : k + 1 < 2 ^ 64)]
              by_cases hEnd : n ≤ k + 1
              · have hZero : pureStrncmpVal n sl1 sl2 = 0#32 :=
                  pureStrncmpVal_of_prefix_eq_bound n sl1 sl2 n (by omega) (by omega)
                    (Nat.le_refl n) (fun j hj => hpreEq j (by omega))
                simp [hEnd, hZero]
              · have hVal : pureStrncmpVal n sl1 sl2 = byteCmpSign32 b1 b2 :=
                  pureStrncmpVal_of_prefix_diff n sl1 sl2 (k + 1) hk1' hk2' (by omega)
                    (fun j hj => ⟨hpreEq j (Nat.le_of_lt_succ hj), by
                      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
                      · exact hpreNz j hlt
                      · exact hbknz⟩)
                    hNeB
                simp only [hEnd, decide_false, Bool.false_eq_true, ↓reduceIte]
                rw [hVal, trunc32_zext64_bv8, trunc32_zext64_bv8]
                exact v5_byteCmpSign32_ult b1 b2
    -- Entry block 0 → block 1 → block 2 → block 3 (or early exit)
    change BufReaches pfn symAddr ab 0#64 Stop 0
      [.int .w64 p1, .int .w64 p2, .int .w64 n64] [] m
    rw [← hn64]
    buf_enter
    buf_pure
    buf_branch
    · rename_i hT
      exact absurd (by simpa using hT) hEqPtr
    · let b1 := sl1[0]'hlen1
      let b2 := sl2[0]'hlen2
      buf_enter
      buf_load cell1
      · exact hGet1
      · simpa [BitVec.add_zero] using hRead1 0 hlen1
      buf_pure
      buf_load cell2
      · exact hGet2
      · simpa [BitVec.add_zero] using hRead2 0 hlen2
      buf_pure
      buf_branch
      · -- `b1 ≠ b2` → check `n ≤ 0`, else return `byteCmpSign32 b1 b2`
        rename_i hNe0
        have hNeB : b1 ≠ b2 := fun h => by dsimp only [b1, b2] at h; simp [h] at hNe0
        buf_enter; buf_pure
        buf_enter; buf_pure
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        congr 3
        rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl,
            bv64_ule_ofNat_of_lt hn_lt (by omega : 0 < 2 ^ 64)]
        by_cases hn0 : n ≤ 0
        · have h0 : n = 0 := by omega
          simp [h0, pureStrncmpVal_zero]
        · have hVal : pureStrncmpVal n sl1 sl2 = byteCmpSign32 b1 b2 :=
            pureStrncmpVal_of_prefix_diff n sl1 sl2 0 hlen1 hlen2 (by omega)
              (fun _ hj => by omega) hNeB
          simp only [hn0, decide_false, Bool.false_eq_true, ↓reduceIte]
          rw [hVal, trunc32_zext64_bv8, trunc32_zext64_bv8]
          exact v5_byteCmpSign32_ult b1 b2
      · -- `b1 = b2` → block 2 → loop block 3 with `k = 0`
        rename_i hEq0
        have hEqB : b1 = b2 := (zext32_eq_iff _ _).mp (by simpa using hEq0)
        buf_enter; buf_pure
        exact hLoop (n + 1) 0 hlen1 hlen2 (by omega) (by omega)
          (fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; exact hEqB)
          (fun _ hj => by omega)

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strncmp` over NUL-terminated buffers with trailing
    bytes (`0` relocations, `NoTpidr`; handles `p1 = p2` without requiring disjointness). -/
theorem strncmp_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncmp_ccTable
  have hLower := strncmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let buf1 := s1 ++ 0#8 :: t1
  let buf2 := s2 ++ 0#8 :: t2
  let mem : SepProp := ptsTo p1 dq1 buf1 ∗ ptsTo p2 dq2 buf2
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = n ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
          p1.toNat + buf1.length ≤ 2 ^ 64 ∧ p2.toNat + buf2.length ≤ 2 ^ 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = (pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hno1, hno2, hb1, hb2⟩ => ?_
    subst x0; subst x1
    refine Entails.trans (ptsTo_agree_prefix_if_eq (by omega) (by omega)) ?_
    refine pure_sepConj_elim_left fun hAgree => ?_
    have hEqVal : pureStrncmpVal x2.toNat (s1 ++ [0#8]) (s2 ++ [0#8]) =
        pureStrcmpVal (s1.take n) (s2.take n) := by
      rw [hn]; exact pureStrncmpVal_nulTerm_eq n s1 s2 [] [] hno1 hno2
    have hAlias : p1 = p2 → pureStrncmpVal x2.toNat (s1 ++ [0#8]) (s2 ++ [0#8]) = 0#32 := fun hp => by
      rw [hEqVal, eq_of_nulTerm_prefix_agree hno1 hno2 (hAgree hp), pureStrcmpVal_self]
    have hRead1 : ∀ i (hi : i < (s1 ++ [0#8]).length),
        (BufCell.init p1 dq1 buf1).read (p1 + BitVec.ofNat 64 i) .w8 =
          some (.int .w8 ((s1 ++ [0#8])[i]'hi)) := by
      intro i hi
      have hi' : i < buf1.length := by simp [buf1] at *; omega
      rw [BufCell.read_init_w8 p1 dq1 buf1 i (by omega) hi']
      congr 2
      by_cases hlt : i < s1.length
      · simp [buf1, List.getElem_append_left hlt]
      · have hEq : i = s1.length := by simp at hi; omega
        subst hEq; simp [buf1]
    have hRead2 : ∀ i (hi : i < (s2 ++ [0#8]).length),
        (BufCell.init p2 dq2 buf2).read (p2 + BitVec.ofNat 64 i) .w8 =
          some (.int .w8 ((s2 ++ [0#8])[i]'hi)) := by
      intro i hi
      have hi' : i < buf2.length := by simp [buf2] at *; omega
      rw [BufCell.read_init_w8 p2 dq2 buf2 i (by omega) hi']
      congr 2
      by_cases hlt : i < s2.length
      · simp [buf2, List.getElem_append_left hlt]
      · have hEq : i = s2.length := by simp at hi; omega
        subst hEq; simp [buf2]
    let m : BufMem := [.init p1 dq1 buf1, .init p2 dq2 buf2]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64)])
      (by
        rw [← hEqVal]
        exact strncmp_bufReaches envCtx.symAddr ab p1 p2 x2 (s1 ++ [0#8]) (s2 ++ [0#8])
          m 0 1 _ _ rfl rfl (by simp) (by simp)
          (fun k hk _ hnz => by have := nulTerm_idx_lt_of_ne_zero hk hnz; simp; omega)
          (fun k hk _ hnz => by have := nulTerm_idx_lt_of_ne_zero hk hnz; simp; omega)
          hAlias hRead1 hRead2)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; dsimp only [mem]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for `strncmp` (padded) over `strncmpAtomOf id`. -/
theorem strncmp_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) :=
  strncmp_padded_codeAtom_ok onExit (strncmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 t1 t2 n
    (matches_strncmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strncmp` (padded) over any matching `CodeAtom`. -/
theorem strncmp_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx
      (strncmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strncmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 t1 t2 n hMatch)

/-- Symbol-address ProofLib V5 proof for `strncmp` (padded) over `strncmpAtomOf id`. -/
theorem strncmp_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strncmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx
      (strncmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) :=
  strncmp_padded_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 t1 t2 n (matches_strncmpAtomOf id)

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strncmp` over exact NUL-terminated C strings. -/
theorem strncmp_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpSpec p1 p2 dq1 dq2 s1 s2 n) :=
  strncmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 [] [] n hMatch

/-- `AtomId`-parametric ProofLib V5 proof for `strncmp` over `strncmpAtomOf id`. -/
theorem strncmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpSpec p1 p2 dq1 dq2 s1 s2 n) :=
  strncmp_codeAtom_ok onExit (strncmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 n (matches_strncmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strncmp` over any matching `CodeAtom`. -/
theorem strncmp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx (strncmpSpec p1 p2 dq1 dq2 s1 s2 n) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strncmp_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 n hMatch)

/-- Symbol-address ProofLib V5 proof for `strncmp` over `strncmpAtomOf id`. -/
theorem strncmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strncmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx (strncmpSpec p1 p2 dq1 dq2 s1 s2 n) :=
  strncmp_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 n (matches_strncmpAtomOf id)

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for raw-buffer `strncmp` (`n + 1` readable bytes each). -/
theorem strncmp_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncmp_ccTable
  have hLower := strncmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let mem : SepProp := ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = n ∧ n + 1 ≤ bs1.length ∧ n + 1 ≤ bs2.length ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = (pureStrncmpVal n bs1 bs2).zeroExtend 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hlen1, hlen2, hb1, hb2⟩ => ?_
    subst x0; subst x1
    refine Entails.trans (ptsTo_agree_prefix_if_eq (by omega) (by omega)) ?_
    refine pure_sepConj_elim_left fun hAgree => ?_
    have hAlias : p1 = p2 → pureStrncmpVal x2.toNat bs1 bs2 = 0#32 := fun hp => by
      rw [hn]
      have htk := congrArg (List.take n) (hAgree hp)
      rw [List.take_take, List.take_take,
          Nat.min_eq_left (by omega : n ≤ min bs1.length bs2.length)] at htk
      exact pureStrncmpVal_of_prefix_eq n bs1 bs2 htk
    let m : BufMem := [.init p1 dq1 bs1, .init p2 dq2 bs2]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((pureStrncmpVal n bs1 bs2).zeroExtend 64)])
      (by
        rw [← hn]
        exact strncmp_bufReaches envCtx.symAddr ab p1 p2 x2 bs1 bs2 m 0 1 _ _ rfl rfl
          (by omega) (by omega) (fun _ _ hkn _ => by omega) (fun _ _ hkn _ => by omega)
          hAlias
          (fun i hi => BufCell.read_init_w8 p1 dq1 bs1 i (by omega) hi)
          (fun i hi => BufCell.read_init_w8 p2 dq2 bs2 i (by omega) hi))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; dsimp only [mem]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for raw-buffer `strncmp` over `strncmpAtomOf id`. -/
theorem strncmp_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) :=
  strncmp_buf_codeAtom_ok onExit (strncmpAtomOf id) pl p1 p2 dq1 dq2 bs1 bs2 n
    (matches_strncmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for raw-buffer `strncmp` over any matching `CodeAtom`. -/
theorem strncmp_buf_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx (strncmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strncmp_buf_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 bs1 bs2 n hMatch)

/-- Symbol-address ProofLib V5 proof for raw-buffer `strncmp` over `strncmpAtomOf id`. -/
theorem strncmp_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strncmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncmp") ctx (strncmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) :=
  strncmp_buf_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 bs1 bs2 n (matches_strncmpAtomOf id)

/-- Same-buffer NUL-terminated `strncmp` proof over any matching `CodeAtom`. -/
theorem strncmp_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpSameBufSpec base dq buf off1 off2 s1 s2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncmp_ccTable
  have hLower := strncmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let p1 := base + BitVec.ofNat 64 off1
  let p2 := base + BitVec.ofNat 64 off2
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = n ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
          off1 + s1.length + 1 ≤ buf.length ∧ off2 + s2.length + 1 ≤ buf.length ∧
          buf.extract off1 (off1 + s1.length + 1) = s1 ++ [0#8] ∧
          buf.extract off2 (off2 + s2.length + 1) = s2 ++ [0#8] ∧
          base.toNat + buf.length ≤ 2 ^ 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = (pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left
      fun ⟨hx0, hx1, hn, hno1, hno2, hb1, hb2, hext1, hext2, hnw⟩ => ?_
    subst x0; subst x1
    have hEqVal : pureStrncmpVal x2.toNat (s1 ++ [0#8]) (s2 ++ [0#8]) =
        pureStrcmpVal (s1.take n) (s2.take n) := by
      rw [hn]; exact pureStrncmpVal_nulTerm_eq n s1 s2 [] [] hno1 hno2
    have hAlias : p1 = p2 → pureStrncmpVal x2.toNat (s1 ++ [0#8]) (s2 ++ [0#8]) = 0#32 := fun hp => by
      rw [hEqVal]
      have hoff : off1 = off2 := off_eq_of_base_add_eq (by omega) (by omega) hnw hp
      subst hoff
      rw [sameBuf_extract_eq_nulTerm hno1 hno2 hext1 hext2, pureStrcmpVal_self]
    let m : BufMem := [.init base dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((pureStrcmpVal (s1.take n) (s2.take n)).zeroExtend 64)])
      (by
        rw [← hEqVal]
        exact strncmp_bufReaches envCtx.symAddr ab p1 p2 x2 (s1 ++ [0#8]) (s2 ++ [0#8])
          m 0 0 _ _ rfl rfl (by simp) (by simp)
          (fun k hk _ hnz => by have := nulTerm_idx_lt_of_ne_zero hk hnz; simp; omega)
          (fun k hk _ hnz => by have := nulTerm_idx_lt_of_ne_zero hk hnz; simp; omega)
          hAlias
          (bufCell_read_extract_w8 (by omega) (by simp; omega) (by simpa [Nat.add_assoc] using hext1))
          (bufCell_read_extract_w8 (by omega) (by simp; omega) (by simpa [Nat.add_assoc] using hext2)))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- Same-buffer NUL-terminated `strncmp` proof over `strncmpAtomOf id`. -/
theorem strncmp_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpSameBufSpec base dq buf off1 off2 s1 s2 n) :=
  strncmp_same_buf_codeAtom_ok onExit (strncmpAtomOf id) pl base dq buf off1 off2 s1 s2 n
    (matches_strncmpAtomOf id)

/-- Same-buffer raw-slice `strncmp` proof over any matching `CodeAtom`. -/
theorem strncmp_buf_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpBufSameBufSpec base dq buf off1 off2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncmp_ccTable
  have hLower := strncmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let p1 := base + BitVec.ofNat 64 off1
  let p2 := base + BitVec.ofNat 64 off2
  let sl1 := buf.extract off1 (off1 + (n + 1))
  let sl2 := buf.extract off2 (off2 + (n + 1))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = n ∧
          off1 + n + 1 ≤ buf.length ∧ off2 + n + 1 ≤ buf.length ∧
          base.toNat + buf.length ≤ 2 ^ 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] =>
        ⌜r0 = (pureStrncmpVal n (buf.extract off1 (off1 + n)) (buf.extract off2 (off2 + n))).zeroExtend 64⌝ ∗
          ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hn, hb1, hb2, hnw⟩ => ?_
    subst x0; subst x1
    have hsl1Len : sl1.length = n + 1 := by simp [sl1]; omega
    have hsl2Len : sl2.length = n + 1 := by simp [sl2]; omega
    have hEqVal : pureStrncmpVal x2.toNat sl1 sl2 =
        pureStrncmpVal n (buf.extract off1 (off1 + n)) (buf.extract off2 (off2 + n)) := by
      rw [hn, pureStrncmpVal_eq_take, take_extract_succ, take_extract_succ]
    have hAlias : p1 = p2 → pureStrncmpVal x2.toNat sl1 sl2 = 0#32 := fun hp => by
      have hoff : off1 = off2 := off_eq_of_base_add_eq (by omega) (by omega) hnw hp
      subst hoff; exact pureStrncmpVal_self _ _
    let m : BufMem := [.init base dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((pureStrncmpVal n (buf.extract off1 (off1 + n)) (buf.extract off2 (off2 + n))).zeroExtend 64)])
      (by
        rw [← hEqVal]
        exact strncmp_bufReaches envCtx.symAddr ab p1 p2 x2 sl1 sl2 m 0 0 _ _ rfl rfl
          (by omega) (by omega) (fun _ _ hkn _ => by omega) (fun _ _ hkn _ => by omega)
          hAlias
          (bufCell_read_extract_w8 (by omega) (by omega) (by simp only [sl1, hsl1Len]))
          (bufCell_read_extract_w8 (by omega) (by omega) (by simp only [sl2, hsl2Len])))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- Same-buffer raw-slice `strncmp` proof over `strncmpAtomOf id`. -/
theorem strncmp_buf_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpBufSameBufSpec base dq buf off1 off2 n) :=
  strncmp_buf_same_buf_codeAtom_ok onExit (strncmpAtomOf id) pl base dq buf off1 off2 n
    (matches_strncmpAtomOf id)

/-- Zero-memory self-alias fast path `strncmp(p, p, n) = 0` over any matching `CodeAtom`. -/
theorem strncmp_self_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p : BitVec 64) (n : Nat)
    (hMatch : matchesNoRelocAtom strncmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncmpSelfSpec p n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncmp_ccTable
  have hLower := strncmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with | [x0, x1, x2] => ⌜x0 = p ∧ x1 = p ∧ x2.toNat = n⌝ | _ => ⌜False⌝)
    (fun _ rs => match rs with | [r0] => ⌜r0 = 0#64⌝ | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_elim fun ⟨hx0, hx1, _⟩ => ?_
    subst x0; subst x1
    refine bufWitness_intro (m₀ := []) (m₁ := []) (F := emp) (rets := [.int .w64 0#64])
      (strncmp_self_bufReaches envCtx.symAddr ab p x2 [])
      (by rw [interpBufMem_arm64_nil]; sep_perm)
      (by rw [interpBufMem_arm64_nil]; exact pure_intro rfl)

/-- Zero-memory self-alias fast path `strncmp(p, p, n) = 0` over `strncmpAtomOf id`. -/
theorem strncmp_self_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p : BitVec 64) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncmpAtomOf id) pl) (strncmpSelfSpec p n) :=
  strncmp_self_codeAtom_ok onExit (strncmpAtomOf id) pl p n (matches_strncmpAtomOf id)

end

end VerifiedLibraries.Musl
