/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.ABI.V2
public import VerifiedLibraries.Musl.Proofs.Pure.StrCaseCmp
public import VerifiedLibraries.Musl.Proofs.StrCaseCmpAtoms
public import VerifiedLibraries.Musl.Proofs.NoRelocTemplate
import ProofLib.Arm64.ABI.FrameAuto
import ProofLib.Arm64.V5
import ProofLib.Arm64.Sep.Tactics
import VerifiedLibraries.Musl.Generated.StrcasecmpV4
import VerifiedLibraries.Musl.Generated.StrncasecmpV4

/-!
# ProofLib V5 Case-Insensitive String-Comparison Proofs (`VerifiedLibraries.Musl.Proofs.StrCaseCmp`)

Canonical zero-relocation ProofLib V5 (Tier 1 `BufReaches` + `Mem2RegPlan.empty`) proofs for stock
Zig 0.17.1 / musl `strcasecmp` (`32` insns) and `strncasecmp` (`32` insns, `stackNeed = 16`,
`0` relocations) backed by out-of-source generated `NoTpidr` V4/V5 certificates
(`Generated/{StrcasecmpV4,StrncasecmpV4}`):
1. `strcasecmp`: `strcasecmp{Padded,,SameBuf,Self}Spec` and `*_codeAtom_ok` / `*_atom_ok` /
   `*_codeAtom_sym_ok` / `*_sym_ok`
2. `strncasecmp`: `strncasecmp{Padded,,Buf,SameBuf,BufSameBuf,Self}Spec` and `*_codeAtom_ok` /
   `*_atom_ok` / `*_codeAtom_sym_ok` / `*_sym_ok` (unlike `strncmp`, Zig 0.17.1 `strncasecmp` checks
   `cbz x2` before loading any bytes, so `strncasecmpBufSpec` requires only `n ≤ bs1.length` and
   `n ≤ bs2.length`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Core.V5 ProofLib.Arm64.V5
open VerifiedLibraries.Musl.Pure
open VerifiedLibraries.Musl.Generated.StrcasecmpV4
open VerifiedLibraries.Musl.Generated.StrncasecmpV4

/-! ## 1. Shared Bitvector, Agreement & Buffer-Read Helpers -/

private theorem matches_strcasecmpAtomOf (id : AtomId) :
    matchesNoRelocAtom strcasecmpCanonAtom (strcasecmpAtomOf id) = true := by
  simp [matchesNoRelocAtom, strcasecmpAtomOf, strcasecmpCanonAtom]

private theorem matches_strncasecmpAtomOf (id : AtomId) :
    matchesNoRelocAtom strncasecmpCanonAtom (strncasecmpAtomOf id) = true := by
  simp [matchesNoRelocAtom, strncasecmpAtomOf, strncasecmpCanonAtom]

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

private theorem v5_lower_byte_eq (b : BitVec 8) :
    ((if (b.zeroExtend 32 - 65#32).ult 26#32 then 32#32 else 0#32) |||
      b.zeroExtend 32) = (asciiLower b).zeroExtend 32 := by
  revert b; decide

private theorem v5_cneg_sign_eq (a b : BitVec 8) (hne : a ≠ b) :
    (if !BitVec.ule (b.zeroExtend 32) (a.zeroExtend 32) then 4294967295#32 else -4294967295#32) =
      byteCmpSign32 a b := by
  unfold byteCmpSign32
  have ha : a.toNat < 256 := a.isLt
  have hb : b.toNat < 256 := b.isLt
  have hneNat : a.toNat ≠ b.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  have hule : BitVec.ule (b.zeroExtend 32) (a.zeroExtend 32) = decide (b.toNat ≤ a.toNat) := by
    simp [BitVec.ule, BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)]
  rw [hule]
  by_cases hlt : a.toNat < b.toNat
  · have hnot : ¬(b.toNat ≤ a.toNat) := by omega
    simp [hlt, hnot]
  · have hle : b.toNat ≤ a.toNat := by omega
    simp only [hlt, hle, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    decide

private theorem sameBuf_extract_eq_nulTerm {buf s1 s2 : List (BitVec 8)} {off : Nat}
    (hno1 : 0#8 ∉ s1) (hno2 : 0#8 ∉ s2)
    (hext1 : buf.extract off (off + s1.length + 1) = s1 ++ [0#8])
    (hext2 : buf.extract off (off + s2.length + 1) = s2 ++ [0#8]) :
    s1 = s2 := by
  refine eq_of_nulTerm_prefix_agree (t1 := []) (t2 := []) hno1 hno2 ?_
  apply List.ext_getElem (by simp)
  intro i hi1 _
  have hi1' : i < (s1 ++ [0#8]).length := by
    rw [List.length_take] at hi1; omega
  have hi2' : i < (s2 ++ [0#8]).length := by
    rw [List.length_take] at hi1; omega
  simp only [List.getElem_take]
  have hg1 : (buf.extract off (off + s1.length + 1))[i]'(by rw [hext1]; exact hi1') =
      (s1 ++ [0#8])[i]'hi1' := by simp [hext1]
  have hg2 : (buf.extract off (off + s2.length + 1))[i]'(by rw [hext2]; exact hi2') =
      (s2 ++ [0#8])[i]'hi2' := by simp [hext2]
  rw [← hg1, ← hg2]
  simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop]

private theorem off_eq_of_base_add_eq {base : BitVec 64} {off1 off2 : Nat}
    (h1 : off1 < 2 ^ 64) (h2 : off2 < 2 ^ 64)
    (hp : base + BitVec.ofNat 64 off1 = base + BitVec.ofNat 64 off2) :
    off1 = off2 := by
  have hbv : BitVec.ofNat 64 off1 = BitVec.ofNat 64 off2 := by bv_omega
  have ht := congrArg BitVec.toNat hbv
  simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] using ht

/-! ## 2. `strcasecmp` (`32` insns, `stackNeed = 16`, `0` relocs) -/

public section

/-- Disjoint/possibly-aliased `strcasecmp(p1, p2)` contract over NUL-terminated buffers with
    arbitrary trailing bytes `t1`, `t2` (`stackNeed := 16`, arbitrary fractions `dq1`, `dq2`). -/
@[expose] def strcasecmpPaddedSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ 0#8 :: t1).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ 0#8 :: t2).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)
  post := fun _ rb' =>
    ⌜rb'.x0 = (cStrcasecmp s1 s2).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)

#derive_abi_frames strcasecmpPaddedSpec

/-- Disjoint/possibly-aliased `strcasecmp(p1, p2)` contract over exact NUL-terminated C strings. -/
@[expose] def strcasecmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ [0#8]).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ [0#8]).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = (cStrcasecmp s1 s2).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])

#derive_abi_frames strcasecmpSpec

/-- Same-buffer `strcasecmp(base + off1, base + off2)` over a single `ptsTo base dq buf`
    (permits overlapping or identical substrings for any `dq : Dfrac`, including `.full`). -/
@[expose] def strcasecmpSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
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
    ⌜rb'.x0 = (cStrcasecmp s1 s2).zeroExtend 64⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strcasecmpSameBufSpec

/-- Zero-memory self-alias fast path `strcasecmp(p, p) = 0`. -/
@[expose] def strcasecmpSelfSpec (p : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = p ∧ rb.x1 = p⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames strcasecmpSelfSpec

end

private theorem strcasecmp_self_bufReaches (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (p : BitVec 64) (m : BufMem) :
    BufReaches (promoteFn strcasecmp_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 0#64] nrs) ∧ m' = m)
      0 [.int .w64 p, .int .w64 p] (initRegs Mem2RegPlan.empty) m := by
  buf_enter
  buf_pure
  buf_branch
  · buf_enter; buf_pure
    exact ⟨⟨[], rfl⟩, rfl⟩
  · rename_i hF; simp at hF

private theorem strcasecmp_bufReaches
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
    BufReaches (promoteFn strcasecmp_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 ((cStrcasecmp s1 s2).zeroExtend 64)] nrs) ∧ m' = m)
      0 [.int .w64 p1, .int .w64 p2] (initRegs Mem2RegPlan.empty) m := by
  by_cases hEqPtr : p1 = p2
  · have hEqS : s1 = s2 := hAlias hEqPtr
    subst hEqPtr; subst hEqS
    simpa [cStrcasecmp_self] using strcasecmp_self_bufReaches symAddr ab p1 m
  · let pfn := promoteFn strcasecmp_l2 Mem2RegPlan.empty
    let Stop : StepOutcome → BufMem → Prop :=
      fun out m' => (∃ nrs, out = .ret [.int .w64 ((cStrcasecmp s1 s2).zeroExtend 64)] nrs) ∧ m' = m
    -- Exit block 6: compare final lowered bytes `(b1, b2)`.
    have hBlk6 : ∀ (b1 b2 : BitVec 8) (idx : Nat)
        (h1 : idx < (s1 ++ [0#8]).length) (h2 : idx < (s2 ++ [0#8]).length),
        (∀ j (_ : j < idx),
          asciiLower ((s1 ++ [0#8])[j]'(by omega)) = asciiLower ((s2 ++ [0#8])[j]'(by omega)) ∧
          (s1 ++ [0#8])[j]'(by omega) ≠ 0#8) →
        b1 = (s1 ++ [0#8])[idx]'h1 → b2 = (s2 ++ [0#8])[idx]'h2 →
        (b1 = 0#8 ∨ asciiLower b1 ≠ asciiLower b2) →
        BufReaches pfn symAddr ab 0#64 Stop 6
          [.int .w64 ((asciiLower b1).zeroExtend 64), .int .w64 ((asciiLower b2).zeroExtend 64)]
          [] m := by
      intro b1 b2 idx h1 h2 hpre hb1 hb2 hstop
      buf_enter
      buf_pure
      buf_branch
      · -- `asciiLower b1 = asciiLower b2` → both are NUL → block 8 returns `0`
        rename_i hEq32
        rw [trunc32_zext64_bv8, trunc32_zext64_bv8, beq_iff_eq] at hEq32
        have hEqL : asciiLower b1 = asciiLower b2 := (zext32_eq_iff _ _).mp hEq32
        have hb1z : b1 = 0#8 := hstop.resolve_right (fun h => h hEqL)
        have hb2z : b2 = 0#8 := (asciiLower_eq_zero_iff b2).mp (by rw [← hEqL, hb1z, asciiLower_zero])
        have hres : cStrcasecmp s1 s2 = 0#32 :=
          cStrcasecmp_of_prefix_eq_nul s1 s2 [] [] idx h1 h2 hno1 hno2 hpre
            (hb1 ▸ hb1z) (hb2 ▸ hb2z)
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        simp [hres]
      · -- `asciiLower b1 ≠ asciiLower b2` → block 7 returns `-1` or `1`
        rename_i hNe32
        have hNeL : asciiLower b1 ≠ asciiLower b2 := fun heq => by
          rw [trunc32_zext64_bv8, trunc32_zext64_bv8, heq] at hNe32
          simp at hNe32
        have hres : cStrcasecmp s1 s2 = byteCmpSign32 (asciiLower b1) (asciiLower b2) := by
          rw [hb1, hb2]
          exact cStrcasecmp_of_prefix_diff s1 s2 [] [] idx h1 h2 hno1 hno2 hpre
            (by rw [← hb1, ← hb2]; exact hNeL)
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        congr 3
        rw [hres, trunc32_zext64_bv8, trunc32_zext64_bv8]
        have hc := v5_cneg_sign_eq (asciiLower b1) (asciiLower b2) hNeL
        simpa [BitVec.zeroExtend_eq_setWidth] using congrArg (BitVec.zeroExtend 64) hc
    -- Loop block 2: `idx + rem = min s1.length s2.length + 1`.
    have hLoop :
        ∀ (rem idx : Nat) (hsum : idx + rem = min s1.length s2.length + 1) (_hpos : 0 < rem),
          (∀ j (_ : j < idx),
            asciiLower ((s1 ++ [0#8])[j]'(by simp; omega)) =
              asciiLower ((s2 ++ [0#8])[j]'(by simp; omega)) ∧
            (s1 ++ [0#8])[j]'(by simp; omega) ≠ 0#8) →
          BufReaches pfn symAddr ab 0#64 Stop 2
            [.int .w64 p1, .int .w64 p2, .int .w64 (BitVec.ofNat 64 idx), .int .w64 32#64]
            [] m := by
      intro rem
      induction rem with
      | zero => intro _ _ hpos; omega
      | succ rem' ih =>
        intro idx hsum _ hpre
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
        buf_pure 20
        buf_pure
        simp only [v5_lower_byte_eq]
        buf_branch
        · -- `b1 = 0#8` → jump to block 6
          rename_i hb1z32
          have hb1z : b1 = 0#8 := (zext32_eq_iff b1 0#8).mp (by simpa using hb1z32)
          exact hBlk6 b1 b2 idx h1 h2 hpre rfl rfl (Or.inl hb1z)
        · -- `b1 ≠ 0#8` → block 3
          rename_i hb1nz32
          have hb1nz : b1 ≠ 0#8 := fun h => by dsimp only [b1] at h; simp [h] at hb1nz32
          buf_enter
          buf_pure
          buf_branch
          · -- `asciiLower b1 ≠ asciiLower b2` → jump to block 6
            rename_i hNe32
            have hNeL : asciiLower b1 ≠ asciiLower b2 := fun h => by
              dsimp only [b1, b2] at h; simp [h] at hNe32
            exact hBlk6 b1 b2 idx h1 h2 hpre rfl rfl (Or.inr hNeL)
          · -- `asciiLower b1 = asciiLower b2` and `b1 ≠ 0#8` → block 4
            rename_i hEq32
            have hEqL : asciiLower b1 = asciiLower b2 :=
              (zext32_eq_iff _ _).mp (by simpa using hEq32)
            have hb2nz : b2 ≠ 0#8 := fun h =>
              hb1nz ((asciiLower_eq_zero_iff b1).mp (by rw [hEqL, h, asciiLower_zero]))
            have hlt1 : idx < s1.length := Classical.byContradiction fun hge => by
              have hEqI : idx = s1.length := by simp at h1; omega
              have : b1 = 0#8 := by simp [b1, hEqI]
              exact hb1nz this
            have hlt2 : idx < s2.length := Classical.byContradiction fun hge => by
              have hEqI : idx = s2.length := by simp at h2; omega
              have : b2 = 0#8 := by simp [b2, hEqI]
              exact hb2nz this
            have hpre' : ∀ j (_ : j < idx + 1),
                asciiLower ((s1 ++ [0#8])[j]'(by simp; omega)) =
                  asciiLower ((s2 ++ [0#8])[j]'(by simp; omega)) ∧
                (s1 ++ [0#8])[j]'(by simp; omega) ≠ 0#8 := by
              intro j hj
              by_cases hlt : j < idx
              · exact hpre j hlt
              · have hjEq : j = idx := by omega
                subst hjEq; exact ⟨hEqL, hb1nz⟩
            buf_enter
            buf_pure
            buf_branch
            · -- `(idx + 1) + 1 ≠ 0` → next iteration
              rw [ofNat64_add idx 1]
              exact ih (idx + 1) (by omega) (by omega) hpre'
            · -- `(idx + 1) + 1 = 0` → wrap at `2^64 - 1`, so `s1.length = s2.length = 2^64 - 1`
              rename_i hWrap
              have hWrapNat : (idx + 2) % 2 ^ 64 = 0 := by
                have hEq0 : BitVec.ofNat 64 idx + 1#64 + 1#64 = 0#64 := by simpa using hWrap
                have ht := congrArg BitVec.toNat hEq0
                simpa [BitVec.toNat_add, BitVec.toNat_ofNat] using ht
              have hIdxMax : idx + 2 = 2 ^ 64 := by omega
              have hs1Len : s1.length = 2 ^ 64 - 1 := by omega
              have hs2Len : s2.length = 2 ^ 64 - 1 := by omega
              have hres : cStrcasecmp s1 s2 = 0#32 := by
                refine cStrcasecmp_of_prefix_eq_nul s1 s2 [] [] (2 ^ 64 - 1)
                  (by simp; omega) (by simp; omega) hno1 hno2
                  (fun j hj => hpre' j (by omega))
                  (by simp [hs1Len]) (by simp [hs2Len])
              buf_enter; buf_br
              buf_enter; buf_pure
              refine ⟨⟨[], ?_⟩, rfl⟩
              simp [hres]
    -- Entry block 0 → block 1 → block 2.
    buf_enter
    buf_pure
    buf_branch
    · rename_i hT
      exact absurd (by simpa using hT) hEqPtr
    · buf_enter; buf_pure
      exact hLoop (min s1.length s2.length + 1) 0 (by omega) (by omega) (fun _ hj => by omega)

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strcasecmp` over padded NUL-terminated buffers. -/
theorem strcasecmp_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcasecmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcasecmp_ccTable
  have hLower := strcasecmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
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
      | [r0] => ⌜r0 = (cStrcasecmp s1 s2).zeroExtend 64⌝ ∗ mem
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
      (rets := [.int .w64 ((cStrcasecmp s1 s2).zeroExtend 64)])
      (strcasecmp_bufReaches envCtx.symAddr ab p1 p2 s1 s2 m 0 1 _ _ rfl rfl
        hno1 hno2 (by simp [buf1] at hb1; omega) (by simp [buf2] at hb2; omega)
        hAlias hRead1 hRead2)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; dsimp only [mem]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for `strcasecmp` (padded) over `strcasecmpAtomOf id`. -/
theorem strcasecmp_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcasecmpAtomOf id) pl) (strcasecmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) :=
  strcasecmp_padded_codeAtom_ok onExit (strcasecmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 t1 t2
    (matches_strcasecmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strcasecmp` (padded) over any matching `CodeAtom`. -/
theorem strcasecmp_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcasecmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcasecmp") ctx (strcasecmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strcasecmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 t1 t2 hMatch)

/-- Symbol-address ProofLib V5 proof for `strcasecmp` (padded) over `strcasecmpAtomOf id`. -/
theorem strcasecmp_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcasecmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcasecmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcasecmp") ctx (strcasecmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2) :=
  strcasecmp_padded_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 t1 t2 (matches_strcasecmpAtomOf id)

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strcasecmp` over exact NUL-terminated C strings. -/
theorem strcasecmp_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcasecmpSpec p1 p2 dq1 dq2 s1 s2) :=
  strcasecmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 [] [] hMatch

/-- `AtomId`-parametric ProofLib V5 proof for `strcasecmp` over `strcasecmpAtomOf id`. -/
theorem strcasecmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcasecmpAtomOf id) pl) (strcasecmpSpec p1 p2 dq1 dq2 s1 s2) :=
  strcasecmp_codeAtom_ok onExit (strcasecmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2
    (matches_strcasecmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strcasecmp` over any matching `CodeAtom`. -/
theorem strcasecmp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strcasecmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strcasecmp") ctx (strcasecmpSpec p1 p2 dq1 dq2 s1 s2) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode (strcasecmp_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 hMatch)

/-- Symbol-address ProofLib V5 proof for `strcasecmp` over `strcasecmpAtomOf id`. -/
theorem strcasecmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strcasecmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strcasecmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.symAddr "strcasecmp") ctx (strcasecmpSpec p1 p2 dq1 dq2 s1 s2) :=
  strcasecmp_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 (matches_strcasecmpAtomOf id)

/-- Same-buffer ProofLib V5 proof for `strcasecmp` over any matching `CodeAtom`. -/
theorem strcasecmp_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8))
    (hMatch : matchesNoRelocAtom strcasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcasecmpSameBufSpec base dq buf off1 off2 s1 s2) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcasecmp_ccTable
  have hLower := strcasecmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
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
      | [r0] => ⌜r0 = (cStrcasecmp s1 s2).zeroExtend 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1], _ =>
    refine pure_sepConj_elim_left
      fun ⟨hx0, hx1, hno1, hno2, hlen1, hlen2, hext1, hext2, hbBuf⟩ => ?_
    subst x0; subst x1
    have hAlias : p1 = p2 → s1 = s2 := fun hp => by
      have hoff : off1 = off2 := off_eq_of_base_add_eq (by omega) (by omega) hp
      subst hoff
      exact sameBuf_extract_eq_nulTerm hno1 hno2 hext1 hext2
    let m : BufMem := [.init base dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((cStrcasecmp s1 s2).zeroExtend 64)])
      (strcasecmp_bufReaches envCtx.symAddr ab p1 p2 s1 s2 m 0 0 _ _ rfl rfl
        hno1 hno2 (by omega) (by omega) hAlias
        (bufCell_read_extract_w8 (by omega) (by simp; omega) (by simpa [Nat.add_assoc] using hext1))
        (bufCell_read_extract_w8 (by omega) (by simp; omega) (by simpa [Nat.add_assoc] using hext2)))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for same-buffer `strcasecmp`. -/
theorem strcasecmp_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcasecmpAtomOf id) pl) (strcasecmpSameBufSpec base dq buf off1 off2 s1 s2) :=
  strcasecmp_same_buf_codeAtom_ok onExit (strcasecmpAtomOf id) pl base dq buf off1 off2 s1 s2
    (matches_strcasecmpAtomOf id)

/-- Zero-memory self-alias ProofLib V5 proof `strcasecmp(p, p) = 0`. -/
theorem strcasecmp_self_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p : BitVec 64)
    (hMatch : matchesNoRelocAtom strcasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strcasecmpSelfSpec p) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strcasecmp_ccTable
  have hLower := strcasecmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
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
      (strcasecmp_self_bufReaches envCtx.symAddr ab p [])
      (by rw [interpBufMem_arm64_nil]; sep_perm)
      (by rw [interpBufMem_arm64_nil]; exact pure_intro rfl)

/-- `AtomId`-parametric ProofLib V5 proof for self-alias `strcasecmp(p, p) = 0`. -/
theorem strcasecmp_self_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (p : BitVec 64) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strcasecmpAtomOf id) pl) (strcasecmpSelfSpec p) :=
  strcasecmp_self_codeAtom_ok onExit (strcasecmpAtomOf id) pl p (matches_strcasecmpAtomOf id)

/-! ## 3. `strncasecmp` (`32` insns, `stackNeed = 16`, `0` relocs) -/

/-- Disjoint/possibly-aliased `strncasecmp(p1, p2, n)` contract over NUL-terminated buffers with
    arbitrary trailing bytes `t1`, `t2` (`stackNeed := 16`, arbitrary fractions `dq1`, `dq2`). -/
@[expose] def strncasecmpPaddedSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = n ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ 0#8 :: t1).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ 0#8 :: t2).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)
  post := fun _ rb' =>
    ⌜rb'.x0 = (cStrncasecmp s1 s2 n).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ 0#8 :: t1) ∗ ptsTo p2 dq2 (s2 ++ 0#8 :: t2)

#derive_abi_frames strncasecmpPaddedSpec

/-- Disjoint/possibly-aliased `strncasecmp(p1, p2, n)` contract over exact NUL-terminated C strings. -/
@[expose] def strncasecmpSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = n ∧ 0#8 ∉ s1 ∧ 0#8 ∉ s2 ∧
      p1.toNat + (s1 ++ [0#8]).length ≤ 2 ^ 64 ∧
      p2.toNat + (s2 ++ [0#8]).length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])
  post := fun _ rb' =>
    ⌜rb'.x0 = (cStrncasecmp s1 s2 n).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 (s1 ++ [0#8]) ∗ ptsTo p2 dq2 (s2 ++ [0#8])

#derive_abi_frames strncasecmpSpec

/-- Raw-buffer `strncasecmp(p1, p2, n)` contract without NUL termination (requires only `n`
    readable bytes in both buffers — Zig 0.17.1 `strncasecmp` checks `cbz x2` before loading). -/
@[expose] def strncasecmpBufSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = p1 ∧ rb.x1 = p2 ∧ rb.x2.toNat = n ∧
      n ≤ bs1.length ∧ n ≤ bs2.length ∧
      p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  post := fun _ rb' =>
    ⌜rb'.x0 = (cStrncasecmpBuf bs1 bs2 n).zeroExtend 64⌝ ∗
    ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2

#derive_abi_frames strncasecmpBufSpec

/-- Same-buffer `strncasecmp(base + off1, base + off2, n)` for NUL-terminated substrings inside
    a single `ptsTo base dq buf`. -/
@[expose] def strncasecmpSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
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
    ⌜rb'.x0 = (cStrncasecmp s1 s2 n).zeroExtend 64⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strncasecmpSameBufSpec

/-- Same-buffer raw-slice `strncasecmp(base + off1, base + off2, n)` inside a single
    `ptsTo base dq buf` (requires only `n` readable bytes from each offset). -/
@[expose] def strncasecmpBufSameBufSpec (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = base + BitVec.ofNat 64 off1 ∧ rb.x1 = base + BitVec.ofNat 64 off2 ∧
      rb.x2.toNat = n ∧
      off1 + n ≤ buf.length ∧ off2 + n ≤ buf.length ∧
      base.toNat + buf.length ≤ 2 ^ 64⌝ ∗
    ptsTo base dq buf
  post := fun _ rb' =>
    ⌜rb'.x0 = (cStrncasecmpBuf (buf.extract off1 (off1 + n)) (buf.extract off2 (off2 + n)) n).zeroExtend 64⌝ ∗
    ptsTo base dq buf

#derive_abi_frames strncasecmpBufSameBufSpec

/-- Zero-memory self-alias fast path `strncasecmp(p, p, n) = 0`. -/
@[expose] def strncasecmpSelfSpec (p : BitVec 64) (n : Nat) : AbiSpec where
  stackNeed := 16
  pre := fun rb => ⌜rb.x0 = p ∧ rb.x1 = p ∧ rb.x2.toNat = n⌝
  post := fun _ rb' => ⌜rb'.x0 = 0#64⌝

#derive_abi_frames strncasecmpSelfSpec

end

private theorem strncasecmp_self_bufReaches (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (p n64 : BitVec 64) (m : BufMem) :
    BufReaches (promoteFn strncasecmp_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' => (∃ nrs, out = .ret [.int .w64 0#64] nrs) ∧ m' = m)
      0 [.int .w64 p, .int .w64 p, .int .w64 n64] (initRegs Mem2RegPlan.empty) m := by
  buf_enter
  buf_pure
  buf_branch
  · buf_enter; buf_pure
    exact ⟨⟨[], rfl⟩, rfl⟩
  · rename_i hF; simp at hF

private theorem strncasecmp_bufReaches
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (p1 p2 n64 : BitVec 64) (bs1 bs2 : List (BitVec 8))
    (m : BufMem) (cell1 cell2 : Nat) (c1 c2 : BufCell)
    (hGet1 : m[cell1]? = some c1) (hGet2 : m[cell2]? = some c2)
    (hAlias : p1 = p2 → cStrncasecmpBuf bs1 bs2 n64.toNat = 0#32)
    (hStop : n64.toNat ≤ min bs1.length bs2.length ∨
      (0#8 ∈ bs1 ∧ 0#8 ∈ bs2))
    (hRead1 : ∀ i (hi : i < bs1.length),
      c1.read (p1 + BitVec.ofNat 64 i) .w8 = some (.int .w8 (bs1[i]'hi)))
    (hRead2 : ∀ i (hi : i < bs2.length),
      c2.read (p2 + BitVec.ofNat 64 i) .w8 = some (.int .w8 (bs2[i]'hi))) :
    BufReaches (promoteFn strncasecmp_l2 Mem2RegPlan.empty) symAddr ab 0#64
      (fun out m' =>
        (∃ nrs, out = .ret [.int .w64 ((cStrncasecmpBuf bs1 bs2 n64.toNat).zeroExtend 64)] nrs) ∧
        m' = m)
      0 [.int .w64 p1, .int .w64 p2, .int .w64 n64] (initRegs Mem2RegPlan.empty) m := by
  by_cases hEqPtr : p1 = p2
  · have h0 : cStrncasecmpBuf bs1 bs2 n64.toNat = 0#32 := hAlias hEqPtr
    subst hEqPtr
    simpa [h0] using strncasecmp_self_bufReaches symAddr ab p1 n64 m
  · let n := n64.toNat
    have hn64 : BitVec.ofNat 64 n = n64 := by simp [n]
    let pfn := promoteFn strncasecmp_l2 Mem2RegPlan.empty
    let Stop : StepOutcome → BufMem → Prop :=
      fun out m' =>
        (∃ nrs, out = .ret [.int .w64 ((cStrncasecmpBuf bs1 bs2 n).zeroExtend 64)] nrs) ∧ m' = m
    -- Exit block 7: compare final lowered bytes `(b1, b2)` → block 9 (eq → 0) or block 8 (ne → ±1).
    have hBlk7 : ∀ (b1 b2 : BitVec 8) (idx : Nat)
        (h1 : idx < bs1.length) (h2 : idx < bs2.length),
        idx < n →
        (∀ j (_ : j < idx),
          asciiLower (bs1[j]'(by omega)) = asciiLower (bs2[j]'(by omega)) ∧
          bs1[j]'(by omega) ≠ 0#8) →
        b1 = bs1[idx]'h1 → b2 = bs2[idx]'h2 →
        (b1 = 0#8 ∨ asciiLower b1 ≠ asciiLower b2) →
        BufReaches pfn symAddr ab 0#64 Stop 7
          [.int .w64 ((asciiLower b1).zeroExtend 64), .int .w64 ((asciiLower b2).zeroExtend 64)]
          [] m := by
      intro b1 b2 idx h1 h2 hltN hpre hb1 hb2 hstop
      buf_enter
      buf_pure
      buf_branch
      · rename_i hEq32
        rw [trunc32_zext64_bv8, trunc32_zext64_bv8, beq_iff_eq] at hEq32
        have hEqL : asciiLower b1 = asciiLower b2 := (zext32_eq_iff _ _).mp hEq32
        have hb1z : b1 = 0#8 := hstop.resolve_right (fun h => h hEqL)
        have hb2z : b2 = 0#8 := (asciiLower_eq_zero_iff b2).mp (by rw [← hEqL, hb1z, asciiLower_zero])
        have hres : cStrncasecmpBuf bs1 bs2 n = 0#32 :=
          cStrncasecmpBuf_of_prefix_eq_nul bs1 bs2 n idx h1 h2 hpre (hb1 ▸ hb1z) (hb2 ▸ hb2z)
        buf_enter; buf_pure
        buf_enter; buf_br
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        simp [hres]
      · rename_i hNe32
        have hNeL : asciiLower b1 ≠ asciiLower b2 := fun h => by
          rw [trunc32_zext64_bv8, trunc32_zext64_bv8, h] at hNe32
          simp at hNe32
        have hres : cStrncasecmpBuf bs1 bs2 n = byteCmpSign32 (asciiLower b1) (asciiLower b2) := by
          rw [hb1, hb2]
          exact cStrncasecmpBuf_of_prefix_diff bs1 bs2 n idx h1 h2 hltN hpre
            (by rw [← hb1, ← hb2]; exact hNeL)
        buf_enter; buf_pure
        buf_enter; buf_br
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        congr 3
        rw [hres, trunc32_zext64_bv8, trunc32_zext64_bv8]
        have hc := v5_cneg_sign_eq (asciiLower b1) (asciiLower b2) hNeL
        simpa [BitVec.zeroExtend_eq_setWidth] using congrArg (BitVec.zeroExtend 64) hc
    -- Loop block 3: induction on `steps` bounded by `min n (min bs1.length bs2.length)`.
    have hLoop :
        ∀ (steps idx rem : Nat)
          (hsum : idx + rem = n) (_hrem : 0 < rem)
          (hlim : idx + steps = min n (min bs1.length bs2.length)),
          (∀ j (_ : j < idx),
            asciiLower (bs1[j]'(by omega)) = asciiLower (bs2[j]'(by omega)) ∧
            bs1[j]'(by omega) ≠ 0#8) →
          BufReaches pfn symAddr ab 0#64 Stop 3
            [.int .w64 (p1 + BitVec.ofNat 64 idx), .int .w64 (p2 + BitVec.ofNat 64 idx),
             .int .w64 (BitVec.ofNat 64 rem), .int .w64 32#64]
            [] m := by
      intro steps
      induction steps with
      | zero =>
        intro idx rem hsum hrem hlim hpre
        exfalso
        rcases hStop with hle | ⟨hz1, hz2⟩
        · omega
        · rcases List.getElem_of_mem hz1 with ⟨i1, hi1, hEq1⟩
          rcases List.getElem_of_mem hz2 with ⟨i2, hi2, hEq2⟩
          by_cases h1lt : i1 < idx
          · exact (hpre i1 h1lt).2 hEq1
          · by_cases h2lt : i2 < idx
            · have hp := hpre i2 h2lt
              have hb1z : bs1[i2]'(by omega) = 0#8 :=
                (asciiLower_eq_zero_iff _).mp (by rw [hp.1, hEq2, asciiLower_zero])
              exact hp.2 hb1z
            · omega
      | succ steps' ih =>
        intro idx rem hsum hrem hlim hpre
        have h1 : idx < bs1.length := by omega
        have h2 : idx < bs2.length := by omega
        have hltN : idx < n := by omega
        let b1 := bs1[idx]'h1
        let b2 := bs2[idx]'h2
        buf_enter
        buf_pure 2
        buf_load cell1
        · exact hGet1
        · exact hRead1 idx h1
        buf_pure 3
        buf_load cell2
        · exact hGet2
        · exact hRead2 idx h2
        buf_pure 20
        buf_pure
        simp only [v5_lower_byte_eq]
        buf_branch
        · -- `b1 = 0#8` → block 7
          rename_i hb1z32
          have hb1z : b1 = 0#8 := (zext32_eq_iff b1 0#8).mp (by simpa using hb1z32)
          exact hBlk7 b1 b2 idx h1 h2 hltN hpre rfl rfl (Or.inl hb1z)
        · -- `b1 ≠ 0#8` → block 4
          rename_i hb1nz32
          have hb1nz : b1 ≠ 0#8 := fun h => by dsimp only [b1] at h; simp [h] at hb1nz32
          buf_enter
          buf_pure
          buf_branch
          · -- `asciiLower b1 ≠ asciiLower b2` → block 7
            rename_i hNe32
            have hNeL : asciiLower b1 ≠ asciiLower b2 := fun h => by
              dsimp only [b1, b2] at h; simp [h] at hNe32
            exact hBlk7 b1 b2 idx h1 h2 hltN hpre rfl rfl (Or.inr hNeL)
          · -- `asciiLower b1 = asciiLower b2` → block 5 (`subs x2, x2, #1`)
            rename_i hEq32
            have hEqL : asciiLower b1 = asciiLower b2 :=
              (zext32_eq_iff _ _).mp (by simpa using hEq32)
            have hpre' : ∀ j (_ : j < idx + 1),
                asciiLower (bs1[j]'(by omega)) = asciiLower (bs2[j]'(by omega)) ∧
                bs1[j]'(by omega) ≠ 0#8 := by
              intro j hj
              by_cases hlt : j < idx
              · exact hpre j hlt
              · have hjEq : j = idx := by omega
                subst hjEq; exact ⟨hEqL, hb1nz⟩
            buf_enter
            buf_pure
            have hRemLt : rem < 2 ^ 64 := by have := n64.isLt; omega
            have hSubEq : BitVec.ofNat 64 rem - 1#64 = BitVec.ofNat 64 (rem - 1) := by
              rw [show rem = (rem - 1) + 1 by omega, ← ofNat64_add (rem - 1) 1]
              bv_omega
            buf_branch
            · -- `rem - 1 ≠ 0` → next iteration
              rename_i hRemNe
              have hRemPos' : 0 < rem - 1 := Classical.byContradiction fun h0 => by
                have hRem1 : rem = 1 := by omega
                simp [hRem1] at hRemNe
              rw [hSubEq,
                show p1 + BitVec.ofNat 64 idx + 1#64 = p1 + BitVec.ofNat 64 (idx + 1) by
                  rw [BitVec.add_assoc, ofNat64_add],
                show p2 + BitVec.ofNat 64 idx + 1#64 = p2 + BitVec.ofNat 64 (idx + 1) by
                  rw [BitVec.add_assoc, ofNat64_add]]
              exact ih (idx + 1) (rem - 1) (by omega) hRemPos' (by omega) hpre'
            · -- `rem - 1 = 0` → reached `n` equal bytes → block 6 → block 9 → 10 → 11 returns `0`
              rename_i hRem0
              have hRem1 : rem = 1 := by
                have hEq1 : BitVec.ofNat 64 rem = 1#64 := by simpa using hRem0
                have ht := congrArg BitVec.toNat hEq1
                simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] using ht
              have hres : cStrncasecmpBuf bs1 bs2 n = 0#32 :=
                cStrncasecmpBuf_of_prefix_eq_bound bs1 bs2 n (idx + 1) (by omega) (by omega) (by omega)
                  (fun j hj => (hpre' j hj).1)
              buf_enter; buf_br
              buf_enter; buf_pure
              buf_enter; buf_br
              buf_enter; buf_pure
              refine ⟨⟨[], ?_⟩, rfl⟩
              simp [hres]
    -- Entry block 0 → block 1 (`cbz x2`) → block 2 → block 3.
    buf_enter
    buf_pure
    buf_branch
    · rename_i hT
      exact absurd (by simpa using hT) hEqPtr
    · buf_enter
      buf_pure
      buf_branch
      · -- `n64 = 0` → block 11 returns `0`
        rename_i hn0
        have hEq0 : n64 = 0#64 := by simpa using hn0
        buf_enter; buf_pure
        refine ⟨⟨[], ?_⟩, rfl⟩
        simp [hEq0, cStrncasecmpBuf_zero]
      · -- `n64 ≠ 0` → block 2 → block 3
        rename_i hnnz
        have hnpos : 0 < n := Classical.byContradiction fun h0 => by
          have : n64 = 0#64 := BitVec.eq_of_toNat_eq (by simp [n] at h0; exact h0)
          simp [this] at hnnz
        buf_enter; buf_pure
        simpa [BitVec.add_zero, hn64] using
          hLoop (min n (min bs1.length bs2.length)) 0 n (by omega) hnpos (by omega) (fun _ hj => by omega)

public section

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strncasecmp` over padded NUL-terminated buffers. -/
theorem strncasecmp_padded_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncasecmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncasecmp_ccTable
  have hLower := strncasecmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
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
      | [r0] => ⌜r0 = (cStrncasecmp s1 s2 n).zeroExtend 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hno1, hno2, hb1, hb2⟩ => ?_
    subst x0; subst x1
    refine Entails.trans (ptsTo_agree_prefix_if_eq (by omega) (by omega)) ?_
    refine pure_sepConj_elim_left fun hAgree => ?_
    let m : BufMem := [.init p1 dq1 buf1, .init p2 dq2 buf2]
    have hEqBuf : cStrncasecmpBuf buf1 buf2 x2.toNat = cStrncasecmp s1 s2 n := by
      rw [hx2]; exact cStrncasecmpBuf_nulTerm_eq s1 s2 t1 t2 n hno1 hno2
    have hAlias : p1 = p2 → cStrncasecmpBuf buf1 buf2 x2.toNat = 0#32 := fun hp => by
      rw [hEqBuf, eq_of_nulTerm_prefix_agree hno1 hno2 (hAgree hp), cStrncasecmp_self]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((cStrncasecmp s1 s2 n).zeroExtend 64)])
      (by rw [← hEqBuf]
          exact strncasecmp_bufReaches envCtx.symAddr ab p1 p2 x2 buf1 buf2 m 0 1 _ _ rfl rfl
            hAlias (Or.inr ⟨by simp [buf1], by simp [buf2]⟩)
            (fun i hi => BufCell.read_init_w8 p1 dq1 buf1 i (by omega) hi)
            (fun i hi => BufCell.read_init_w8 p2 dq2 buf2 i (by omega) hi))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; dsimp only [mem]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for `strncasecmp` (padded). -/
theorem strncasecmp_padded_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncasecmpAtomOf id) pl) (strncasecmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) :=
  strncasecmp_padded_codeAtom_ok onExit (strncasecmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 t1 t2 n
    (matches_strncasecmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strncasecmp` (padded) over any matching `CodeAtom`. -/
theorem strncasecmp_padded_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncasecmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncasecmp") ctx
      (strncasecmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strncasecmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 t1 t2 n hMatch)

/-- Symbol-address ProofLib V5 proof for `strncasecmp` (padded) over `strncasecmpAtomOf id`. -/
theorem strncasecmp_padded_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncasecmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strncasecmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 t1 t2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncasecmp") ctx
      (strncasecmpPaddedSpec p1 p2 dq1 dq2 s1 s2 t1 t2 n) :=
  strncasecmp_padded_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 t1 t2 n
    (matches_strncasecmpAtomOf id)

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strncasecmp` over exact NUL-terminated C strings. -/
theorem strncasecmp_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (s1 s2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncasecmpSpec p1 p2 dq1 dq2 s1 s2 n) :=
  strncasecmp_padded_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 [] [] n hMatch

/-- `AtomId`-parametric ProofLib V5 proof for `strncasecmp`. -/
theorem strncasecmp_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) (id : AtomId)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncasecmpAtomOf id) pl) (strncasecmpSpec p1 p2 dq1 dq2 s1 s2 n) :=
  strncasecmp_codeAtom_ok onExit (strncasecmpAtomOf id) pl p1 p2 dq1 dq2 s1 s2 n
    (matches_strncasecmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for `strncasecmp` over any matching `CodeAtom`. -/
theorem strncasecmp_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncasecmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncasecmp") ctx (strncasecmpSpec p1 p2 dq1 dq2 s1 s2 n) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strncasecmp_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 s1 s2 n hMatch)

/-- Symbol-address ProofLib V5 proof for `strncasecmp` over `strncasecmpAtomOf id`. -/
theorem strncasecmp_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncasecmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strncasecmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (s1 s2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncasecmp") ctx (strncasecmpSpec p1 p2 dq1 dq2 s1 s2 n) :=
  strncasecmp_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 s1 s2 n (matches_strncasecmpAtomOf id)

/-- Arbitrary-`CodeAtom` ProofLib V5 proof for `strncasecmp` over raw `n`-byte buffers. -/
theorem strncasecmp_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncasecmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncasecmp_ccTable
  have hLower := strncasecmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let mem : SepProp := ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = n ∧ n ≤ bs1.length ∧ n ≤ bs2.length ∧
          p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = (cStrncasecmpBuf bs1 bs2 n).zeroExtend 64⌝ ∗ mem
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hn1, hn2, hb1, hb2⟩ => ?_
    subst x0; subst x1
    refine Entails.trans (ptsTo_agree_prefix_if_eq (by omega) (by omega)) ?_
    refine pure_sepConj_elim_left fun hAgree => ?_
    let m : BufMem := [.init p1 dq1 bs1, .init p2 dq2 bs2]
    have hAlias : p1 = p2 → cStrncasecmpBuf bs1 bs2 x2.toNat = 0#32 := fun hp => by
      have htake : bs1.take n = bs2.take n := by
        have hEq := congrArg (List.take n) (hAgree hp)
        simpa [List.take_take, Nat.min_eq_left (Nat.le_min.mpr ⟨hn1, hn2⟩)] using hEq
      rw [hx2]
      exact cStrncasecmpBuf_of_prefix_eq bs1 bs2 n (congrArg (List.map asciiLower) htake)
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((cStrncasecmpBuf bs1 bs2 n).zeroExtend 64)])
      (by rw [← hx2]
          exact strncasecmp_bufReaches envCtx.symAddr ab p1 p2 x2 bs1 bs2 m 0 1 _ _ rfl rfl
            hAlias (Or.inl (by omega))
            (fun i hi => BufCell.read_init_w8 p1 dq1 bs1 i (by omega) hi)
            (fun i hi => BufCell.read_init_w8 p2 dq2 bs2 i (by omega) hi))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; dsimp only [mem]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for raw-buffer `strncasecmp`. -/
theorem strncasecmp_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncasecmpAtomOf id) pl) (strncasecmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) :=
  strncasecmp_buf_codeAtom_ok onExit (strncasecmpAtomOf id) pl p1 p2 dq1 dq2 bs1 bs2 n
    (matches_strncasecmpAtomOf id)

/-- Symbol-address ProofLib V5 proof for raw-buffer `strncasecmp` over any matching `CodeAtom`. -/
theorem strncasecmp_buf_codeAtom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {atom : CodeAtom}
    (hsym : pl.symAddr "strncasecmp" = pl.atomAddr atom.id)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.symAddr "strncasecmp") ctx (strncasecmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) := by
  rw [hsym]
  exact AbiCallOk.mono_ctx hcode
    (strncasecmp_buf_codeAtom_ok onExit atom pl p1 p2 dq1 dq2 bs1 bs2 n hMatch)

/-- Symbol-address ProofLib V5 proof for raw-buffer `strncasecmp` over `strncasecmpAtomOf id`. -/
theorem strncasecmp_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId}
    (hsym : pl.symAddr "strncasecmp" = pl.atomAddr id)
    (hcode : ctx ⊢ CodeAtomLoaded (strncasecmpAtomOf id) pl)
    (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.symAddr "strncasecmp") ctx (strncasecmpBufSpec p1 p2 dq1 dq2 bs1 bs2 n) :=
  strncasecmp_buf_codeAtom_sym_ok hsym hcode p1 p2 dq1 dq2 bs1 bs2 n (matches_strncasecmpAtomOf id)

/-- Same-buffer ProofLib V5 proof for NUL-terminated `strncasecmp`. -/
theorem strncasecmp_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) (n : Nat)
    (hMatch : matchesNoRelocAtom strncasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncasecmpSameBufSpec base dq buf off1 off2 s1 s2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncasecmp_ccTable
  have hLower := strncasecmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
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
      | [r0] => ⌜r0 = (cStrncasecmp s1 s2 n).zeroExtend 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left
      fun ⟨hx0, hx1, hx2, hno1, hno2, hlen1, hlen2, hext1, hext2, hbBuf⟩ => ?_
    subst x0; subst x1
    have hEqBuf : cStrncasecmpBuf (s1 ++ [0#8]) (s2 ++ [0#8]) x2.toNat = cStrncasecmp s1 s2 n := by
      rw [hx2]; exact cStrncasecmpBuf_nulTerm_eq s1 s2 [] [] n hno1 hno2
    have hAlias : p1 = p2 → cStrncasecmpBuf (s1 ++ [0#8]) (s2 ++ [0#8]) x2.toNat = 0#32 := fun hp => by
      have hoff : off1 = off2 := off_eq_of_base_add_eq (by omega) (by omega) hp
      subst hoff
      have hEqS : s1 = s2 := sameBuf_extract_eq_nulTerm hno1 hno2 hext1 hext2
      rw [hEqBuf, hEqS, cStrncasecmp_self]
    let m : BufMem := [.init base dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((cStrncasecmp s1 s2 n).zeroExtend 64)])
      (by rw [← hEqBuf]
          exact strncasecmp_bufReaches envCtx.symAddr ab p1 p2 x2 (s1 ++ [0#8]) (s2 ++ [0#8])
            m 0 0 _ _ rfl rfl hAlias (Or.inr ⟨by simp, by simp⟩)
            (bufCell_read_extract_w8 (by omega) (by simp; omega) (by simpa [Nat.add_assoc] using hext1))
            (bufCell_read_extract_w8 (by omega) (by simp; omega) (by simpa [Nat.add_assoc] using hext2)))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for same-buffer `strncasecmp`. -/
theorem strncasecmp_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 : Nat) (s1 s2 : List (BitVec 8)) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncasecmpAtomOf id) pl)
      (strncasecmpSameBufSpec base dq buf off1 off2 s1 s2 n) :=
  strncasecmp_same_buf_codeAtom_ok onExit (strncasecmpAtomOf id) pl base dq buf off1 off2 s1 s2 n
    (matches_strncasecmpAtomOf id)

/-- Same-buffer raw-slice ProofLib V5 proof for `strncasecmp`. -/
theorem strncasecmp_buf_same_buf_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 n : Nat)
    (hMatch : matchesNoRelocAtom strncasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncasecmpBufSameBufSpec base dq buf off1 off2 n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncasecmp_ccTable
  have hLower := strncasecmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
    (CodeAtomLoaded atom pl) envCtx
    (codeAtomLoaded_of_matchesNoRelocAtom rfl rfl hMatch)
    (Entails.trans (by sep_cancel) (atomVeneersLoaded_of_noRelocs rfl))
  let p1 := base + BitVec.ofNat 64 off1
  let p2 := base + BitVec.ofNat 64 off2
  let sl1 := buf.extract off1 (off1 + n)
  let sl2 := buf.extract off2 (off2 + n)
  refine abiCallOk_of_funcIR_buf_noTpidr_gpr (plan := Mem2RegPlan.empty) (nArgs := 3) (nRets := 1)
    (checkMem2Reg_empty _) rfl (Nat.le_refl _) hLower
    (fun xs => match xs with
      | [x0, x1, x2] =>
        ⌜x0 = p1 ∧ x1 = p2 ∧ x2.toNat = n ∧
          off1 + n ≤ buf.length ∧ off2 + n ≤ buf.length ∧
          base.toNat + buf.length ≤ 2 ^ 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ rs => match rs with
      | [r0] => ⌜r0 = (cStrncasecmpBuf sl1 sl2 n).zeroExtend 64⌝ ∗ ptsTo base dq buf
      | _ => ⌜False⌝)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) ?_
  intro xs ab hLen
  match xs, hLen with
  | [x0, x1, x2], _ =>
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hlen1, hlen2, hbBuf⟩ => ?_
    subst x0; subst x1
    have hsl1Len : sl1.length = n := by simp [sl1]; omega
    have hsl2Len : sl2.length = n := by simp [sl2]; omega
    have hAlias : p1 = p2 → cStrncasecmpBuf sl1 sl2 x2.toNat = 0#32 := fun hp => by
      by_cases hn0 : n = 0
      · rw [hx2, hn0]; exact cStrncasecmpBuf_zero sl1 sl2
      · have hoff : off1 = off2 := off_eq_of_base_add_eq (by omega) (by omega) hp
        subst hoff; exact cStrncasecmpBuf_self sl1 x2.toNat
    let m : BufMem := [.init base dq buf]
    refine bufWitness_intro (m₀ := m) (m₁ := m) (F := emp)
      (rets := [.int .w64 ((cStrncasecmpBuf sl1 sl2 n).zeroExtend 64)])
      (by rw [← hx2]
          exact strncasecmp_bufReaches envCtx.symAddr ab p1 p2 x2 sl1 sl2 m 0 0 _ _ rfl rfl
            hAlias (Or.inl (by omega))
            (bufCell_read_extract_w8 (by omega) (by omega) (by rw [hsl1Len]))
            (bufCell_read_extract_w8 (by omega) (by omega) (by rw [hsl2Len])))
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]; sep_perm)
      (by simp only [m, interpBufMem_arm64_init, interpBufMem_arm64_nil]
          exact Entails.trans (by sep_perm) (pure_sepConj_intro_left rfl (Entails.refl _)))

/-- `AtomId`-parametric ProofLib V5 proof for same-buffer raw-slice `strncasecmp`. -/
theorem strncasecmp_buf_same_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (base : BitVec 64) (dq : Dfrac) (buf : List (BitVec 8))
    (off1 off2 n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncasecmpAtomOf id) pl) (strncasecmpBufSameBufSpec base dq buf off1 off2 n) :=
  strncasecmp_buf_same_buf_codeAtom_ok onExit (strncasecmpAtomOf id) pl base dq buf off1 off2 n
    (matches_strncasecmpAtomOf id)

/-- Zero-memory self-alias ProofLib V5 proof `strncasecmp(p, p, n) = 0`. -/
theorem strncasecmp_self_codeAtom_ok (onExit : ProcessOutcome → Prop) (atom : CodeAtom)
    (pl : LinkPlacement) (p : BitVec 64) (n : Nat)
    (hMatch : matchesNoRelocAtom strncasecmpCanonAtom atom = true := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id)
      (CodeAtomLoaded atom pl) (strncasecmpSelfSpec p n) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) strncasecmp_ccTable
  have hLower := strncasecmp_lowerSound onExit (constAtomAddrPlacement atom.id pl)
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
      (strncasecmp_self_bufReaches envCtx.symAddr ab p x2 [])
      (by rw [interpBufMem_arm64_nil]; sep_perm)
      (by rw [interpBufMem_arm64_nil]; exact pure_intro rfl)

/-- `AtomId`-parametric ProofLib V5 proof for self-alias `strncasecmp(p, p, n) = 0`. -/
theorem strncasecmp_self_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (id : AtomId) (p : BitVec 64) (n : Nat) :
    AbiCallOk onExit (pl.atomAddr id)
      (CodeAtomLoaded (strncasecmpAtomOf id) pl) (strncasecmpSelfSpec p n) :=
  strncasecmp_self_codeAtom_ok onExit (strncasecmpAtomOf id) pl p n (matches_strncasecmpAtomOf id)

end

end VerifiedLibraries.Musl
