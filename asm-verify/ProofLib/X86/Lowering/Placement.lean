/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Object.Atoms
public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Logic.SepProp
public import X86.Trusted.ISA.Decode
import ProofLib.X86.Core.Decode

/-!
# Placement-Generic x86-64 Code-Atom Decode & Relocation Soundness (`ProofLib.X86.Lowering.Placement`)

- **Layer / Role**: Untrusted x86-64 lowering infrastructure (`prooflib-x86`, `Role::Proof`).
- **Purpose**: Extracts machine-checkable byte, decode, and displacement-resolution facts from
  `X86.ObjLink.codeAtomRealizesBytes` / `codeAtomRealizesSlice` for arbitrary `LinkPlacement`:
  1. Non-relocated byte & slice preservation (`codeAtomRealizesSlice_slice_eq`,
     `decode_linked_slice_eq_atom`, `decode_linked_drop_of_atom_slice`, `codeAt_atom_slice_of_noReloc`);
  2. Exact signed 32-bit `disp32` resolution for `R_X86_64_PC32` and `R_X86_64_PLT32`
     (`codeAtomRealizesSlice_pc32_plt32`, `codeAtomRealizesSlice_pc32_plt32_targetBase`);
  3. Complete unrelaxed vs. linker-relaxed (`mov -> lea`, `mov -> imm32`, `call`/`jmp` relaxations)
     resolution for `R_X86_64_GOTPCREL`, `R_X86_64_GOTPCRELX`, and `R_X86_64_REX_GOTPCRELX`
     (`GotSiteResolution`, `codeAtomRealizesSlice_got_reloc`).
-/

set_option autoImplicit false

public section

namespace ProofLib.X86.Lowering

open X86.ObjLink
open scoped X86.SepNotation

/-! ## 1. Relocation Patch Spans & Sorting Membership -/

/-- Conservative start byte offset of the window that `codeAtomRealizesBytes` may alter for `r`. -/
@[expose] def relocSpanStart (r : RelocSite) : Nat :=
  if r.kind.isGotPcRel then r.offset - 3
  else if r.kind == .tlsgd then r.offset - 4
  else if r.kind == .tlsld then r.offset - 3
  else r.offset

/-- Conservative exclusive end byte offset of the window that `codeAtomRealizesBytes` may alter for `r`. -/
@[expose] def relocSpanEnd (r : RelocSite) : Nat :=
  if r.kind.isGotPcRel then r.offset + 4
  else if r.kind == .tlsgd then r.offset + 12
  else if r.kind == .tlsld then r.offset + 10
  else r.offset + relocWidth r.kind

/-- Byte index `i` lies strictly outside every relocation window in `relocs`. -/
@[expose] def byteOutsideRelocs (relocs : List RelocSite) (i : Nat) : Prop :=
  ∀ r ∈ relocs, i < relocSpanStart r ∨ relocSpanEnd r ≤ i

/-- Half-open slice `[off, off + len)` lies outside every relocation window in `relocs`. -/
@[expose] def sliceOutsideRelocs (relocs : List RelocSite) (off len : Nat) : Prop :=
  ∀ i, off ≤ i → i < off + len → byteOutsideRelocs relocs i

/-- Computable check that `[off, off + len)` is disjoint from every relocation window in `relocs`. -/
@[expose] def sliceHasNoReloc (relocs : List RelocSite) (off len : Nat) : Bool :=
  relocs.all fun r => decide (off + len ≤ relocSpanStart r ∨ relocSpanEnd r ≤ off)

theorem sliceHasNoReloc_sound {relocs : List RelocSite} {off len : Nat}
    (h : sliceHasNoReloc relocs off len = true) :
    sliceOutsideRelocs relocs off len := by
  intro i hlo hhi r hr
  have hall := List.all_eq_true.mp h r hr
  simp only [decide_eq_true_eq] at hall
  omega

/-- Predicate ensuring `r` is not consumed as the trailing `__tls_get_addr` relocation of a
    preceding `TLSGD`/`TLSLD` static relaxation pair. -/
@[expose] def notTlsPaired (relocs : List RelocSite) (r : RelocSite) : Prop :=
  ∀ r1 ∈ relocs,
    (r1.kind = .tlsgd → r.offset ≠ r1.offset + 8) ∧
    (r1.kind = .tlsld → r.offset ≠ r1.offset + 5 ∧ r.offset ≠ r1.offset + 6)

private theorem mem_mergeRelocsRight_iff (x : RelocSite) (xs : List RelocSite)
    (mergeXs : List RelocSite → List RelocSite) (r : RelocSite)
    (hMerge : ∀ ys, r ∈ mergeXs ys ↔ r ∈ xs ∨ r ∈ ys)
    (ys : List RelocSite) :
    r ∈ mergeRelocsRight x xs mergeXs ys ↔ r = x ∨ r ∈ xs ∨ r ∈ ys := by
  induction ys with
  | nil => simp [mergeRelocsRight]
  | cons y ys ih =>
    unfold mergeRelocsRight
    by_cases hle : x.offset ≤ y.offset
    · simp only [hle, decide_true, ↓reduceIte, List.mem_cons, hMerge]
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, List.mem_cons, ih]
      exact ⟨fun h => by rcases h with rfl | rfl | h1 | h2 <;> simp [*],
             fun h => by rcases h with rfl | h1 | rfl | h2 <;> simp [*]⟩

private theorem mem_mergeRelocs_iff (xs ys : List RelocSite) (r : RelocSite) :
    r ∈ mergeRelocs xs ys ↔ r ∈ xs ∨ r ∈ ys := by
  induction xs generalizing ys with
  | nil => simp [mergeRelocs]
  | cons x xs ih =>
    rw [mergeRelocs, mem_mergeRelocsRight_iff x xs (mergeRelocs xs) r ih ys]
    simp only [List.mem_cons, or_assoc]

private theorem mem_flatten_mergeAdjacentRelocRuns_iff (runs : List (List RelocSite))
    (r : RelocSite) :
    (∃ l ∈ mergeAdjacentRelocRuns runs, r ∈ l) ↔ (∃ l ∈ runs, r ∈ l) := by
  match runs with
  | [] => simp [mergeAdjacentRelocRuns]
  | [a] => simp [mergeAdjacentRelocRuns]
  | a :: b :: rest =>
    have ih := mem_flatten_mergeAdjacentRelocRuns_iff rest r
    simp only [mergeAdjacentRelocRuns, List.mem_cons, exists_eq_or_imp, mem_mergeRelocs_iff, ih, or_assoc]

private theorem mem_mergeAllRelocRuns_iff (fuel : Nat) (runs : List (List RelocSite))
    (r : RelocSite) :
    r ∈ mergeAllRelocRuns fuel runs ↔ ∃ l ∈ runs, r ∈ l := by
  induction fuel generalizing runs with
  | zero =>
    cases runs with
    | nil => simp [mergeAllRelocRuns]
    | cons a rest =>
      cases rest with
      | nil => simp [mergeAllRelocRuns]
      | cons b rest' => simp [mergeAllRelocRuns, List.mem_flatten]
  | succ f ih =>
    cases runs with
    | nil => simp [mergeAllRelocRuns]
    | cons a rest =>
      cases rest with
      | nil => simp [mergeAllRelocRuns]
      | cons b rest' =>
        simp only [mergeAllRelocRuns, ih, mem_flatten_mergeAdjacentRelocRuns_iff]

/-- `sortRelocsByOffset` preserves exact relocation membership. -/
theorem mem_sortRelocsByOffset_iff (rs : List RelocSite) (r : RelocSite) :
    r ∈ sortRelocsByOffset rs ↔ r ∈ rs := by
  unfold sortRelocsByOffset
  by_cases hs : relocsSortedByOffset rs = true
  · rw [ite_eq_left hs]
  · rw [ite_eq_right hs, mem_mergeAllRelocRuns_iff]
    simp only [List.mem_map]
    constructor
    · rintro ⟨l, ⟨x, hx, rfl⟩, hrx⟩; simp only [List.mem_singleton] at hrx; rwa [hrx]
    · intro hr; exact ⟨[r], ⟨r, hr, rfl⟩, List.mem_singleton_self r⟩

/-! ## 2. Structural Step Decomposition of `codeAtomRealizesBytes` -/

private theorem matchVerbatimGap_spec {n : Nat} {a s a' s' : List (BitVec 8)}
    (h : matchVerbatimGap n a s = some (a', s')) :
    n ≤ a.length ∧ n ≤ s.length ∧
    a.take n = s.take n ∧ a' = a.drop n ∧ s' = s.drop n := by
  induction n generalizing a s with
  | zero =>
    simp only [matchVerbatimGap, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; simp
  | succ k ih =>
    cases a with
    | nil => simp [matchVerbatimGap] at h
    | cons a0 as =>
      cases s with
      | nil => simp [matchVerbatimGap] at h
      | cons s0 ss =>
        simp only [matchVerbatimGap] at h
        by_cases h0 : (a0 == s0) = true
        · rw [ite_eq_left h0] at h
          rcases ih h with ⟨ha, hs, htake, ha', hs'⟩
          refine ⟨by simp; omega, by simp; omega, ?_, ha', hs'⟩
          simp [beq_iff_eq.mp h0, htake]
        · rw [ite_eq_right h0] at h; cases h

private theorem getD_eq_of_take_eq {a s : List (BitVec 8)} {n k : Nat}
    (htake : a.take n = s.take n) (hk : k < n) :
    s.getD k 0#8 = a.getD k 0#8 := by
  have h1 : (s.take n).getD k 0#8 = (a.take n).getD k 0#8 := by rw [htake]
  simpa [List.getD, List.getElem?_take, hk] using h1

private theorem getD_drop_eq {xs : List (BitVec 8)} {n k : Nat} :
    (xs.drop n).getD k 0#8 = xs.getD (n + k) 0#8 := by
  simp [List.getD, List.getElem?_drop]

private theorem drop_add_eq_drop {xs : List (BitVec 8)} {m n : Nat} :
    (xs.drop m).drop n = xs.drop (m + n) := by
  simp [List.drop_drop]

private theorem drop_cons7_eq {xs rest : List (BitVec 8)} {b0 b1 b2 b3 b4 b5 b6 : BitVec 8}
    {m : Nat} (h : b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: rest = xs.drop m) :
    rest = xs.drop (m + 7) := by
  have := congrArg (List.drop 7) h; simpa [List.drop_drop] using this

private theorem drop_cons4_eq {xs rest : List (BitVec 8)} {b0 b1 b2 b3 : BitVec 8}
    {m : Nat} (h : b0 :: b1 :: b2 :: b3 :: rest = xs.drop m) :
    rest = xs.drop (m + 4) := by
  have := congrArg (List.drop 4) h; simpa [List.drop_drop] using this

/-- Single-step inversion of `codeAtomRealizesBytes` for `r :: rest`, cleanly separating the
    verbatim gap, the relocation window, and the recursive tail without exponential `split` trees. -/
private inductive RealizesStep (pl : LinkPlacement) (base : BitVec 64)
    (pos : Nat) (a s : List (BitVec 8)) (r : RelocSite) (rest : List RelocSite) : Prop where
  | got7 (hGot : r.kind.isGotPcRel = true) (hge3 : r.offset ≥ 3 ∧ pos ≤ r.offset - 3)
      (htake : a.take ((r.offset - 3) - pos) = s.take ((r.offset - 3) - pos))
      (a0 a1 a2 a3 a4 a5 a6 : BitVec 8) (aNext : List (BitVec 8))
      (s0 s1 s2 s3 s4 s5 s6 : BitVec 8) (sNext : List (BitVec 8))
      (ha : a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: aNext = a.drop ((r.offset - 3) - pos))
      (hs : s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext = s.drop ((r.offset - 3) - pos))
      (hchk : checkGotWindow7 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 = true)
      (htail : codeAtomRealizesBytes pl base (r.offset + 4) aNext sNext rest = true)
  | got6 (hGot : r.kind.isGotPcRel = true) (hge2 : r.offset ≥ 2 ∧ pos = r.offset - 2)
      (a1 a2 a3 a4 a5 a6 : BitVec 8) (aNext : List (BitVec 8))
      (s1 s2 s3 s4 s5 s6 : BitVec 8) (sNext : List (BitVec 8))
      (ha : a = a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: aNext)
      (hs : s = s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext)
      (hchk : checkGotWindow6 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (pl.gotSlot r.target) r.addend
        a1 a2 s1 s2 s3 s4 s5 s6 = true)
      (htail : codeAtomRealizesBytes pl base (r.offset + 4) aNext sNext rest = true)
  | got4 (hGot : r.kind.isGotPcRel = true) (hle : pos ≤ r.offset)
      (htake : a.take (r.offset - pos) = s.take (r.offset - pos))
      (a3 a4 a5 a6 : BitVec 8) (aNext : List (BitVec 8))
      (s3 s4 s5 s6 : BitVec 8) (sNext : List (BitVec 8))
      (ha : a3 :: a4 :: a5 :: a6 :: aNext = a.drop (r.offset - pos))
      (hs : s3 :: s4 :: s5 :: s6 :: sNext = s.drop (r.offset - pos))
      (hchk : checkGotWindow4 r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.gotSlot r.target) r.addend s3 s4 s5 s6 = true)
      (htail : codeAtomRealizesBytes pl base (r.offset + 4) aNext sNext rest = true)
  | tlsgd (hGd : r.kind = .tlsgd) (r2 : RelocSite) (rs' : List RelocSite)
      (hrest : rest = r2 :: rs') (hr2Call : isTlsGetAddrCallReloc r2 = true)
      (hr2Off : r2.offset = r.offset + 8)
      (hge4 : r.offset ≥ 4 ∧ pos ≤ r.offset - 4)
      (htake : a.take ((r.offset - 4) - pos) = s.take ((r.offset - 4) - pos))
      (h16 : 16 ≤ (a.drop ((r.offset - 4) - pos)).length ∧ 16 ≤ (s.drop ((r.offset - 4) - pos)).length)
      (hchk : checkTlsGdWindow16 r r2 (pl.codeTargetBase r.target)
        (a.drop ((r.offset - 4) - pos)) (s.drop ((r.offset - 4) - pos)) = true)
      (htail : codeAtomRealizesBytes pl base (r.offset + 12)
        ((a.drop ((r.offset - 4) - pos)).drop 16) ((s.drop ((r.offset - 4) - pos)).drop 16) rs' = true)
  | tlsld12 (hLd : r.kind = .tlsld) (r2 : RelocSite) (rs' : List RelocSite)
      (hrest : rest = r2 :: rs') (hr2Call : isTlsGetAddrCallReloc r2 = true)
      (hr2Off : r2.offset = r.offset + 5)
      (hge3 : r.offset ≥ 3 ∧ pos ≤ r.offset - 3)
      (htake : a.take ((r.offset - 3) - pos) = s.take ((r.offset - 3) - pos))
      (h12 : 12 ≤ (a.drop ((r.offset - 3) - pos)).length ∧ 12 ≤ (s.drop ((r.offset - 3) - pos)).length)
      (htail : codeAtomRealizesBytes pl base (r.offset + 9)
        ((a.drop ((r.offset - 3) - pos)).drop 12) ((s.drop ((r.offset - 3) - pos)).drop 12) rs' = true)
  | tlsld13 (hLd : r.kind = .tlsld) (r2 : RelocSite) (rs' : List RelocSite)
      (hrest : rest = r2 :: rs') (hr2Call : isTlsGetAddrCallReloc r2 = true)
      (hr2Off : r2.offset = r.offset + 6)
      (hge3 : r.offset ≥ 3 ∧ pos ≤ r.offset - 3)
      (htake : a.take ((r.offset - 3) - pos) = s.take ((r.offset - 3) - pos))
      (h13 : 13 ≤ (a.drop ((r.offset - 3) - pos)).length ∧ 13 ≤ (s.drop ((r.offset - 3) - pos)).length)
      (htail : codeAtomRealizesBytes pl base (r.offset + 10)
        ((a.drop ((r.offset - 3) - pos)).drop 13) ((s.drop ((r.offset - 3) - pos)).drop 13) rs' = true)
  | direct (hNotGot : r.kind.isGotPcRel = false) (hNotGd : r.kind ≠ .tlsgd) (hNotLd : r.kind ≠ .tlsld)
      (hle : pos ≤ r.offset)
      (htake : a.take (r.offset - pos) = s.take (r.offset - pos))
      (hw : relocWidth r.kind ≤ (a.drop (r.offset - pos)).length ∧
            relocWidth r.kind ≤ (s.drop (r.offset - pos)).length)
      (hrng : X86.Obj.relocInRange r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend = true)
      (hbytes : (s.drop (r.offset - pos)).take (relocWidth r.kind) =
        patchCodeRelocBytes r.kind (base + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) r.addend)
      (htail : codeAtomRealizesBytes pl base (r.offset + relocWidth r.kind)
        ((a.drop (r.offset - pos)).drop (relocWidth r.kind))
        ((s.drop (r.offset - pos)).drop (relocWidth r.kind)) rest = true)

private theorem realizesStep_of_cons {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {r : RelocSite} {rest : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s (r :: rest) = true) :
    RealizesStep pl base pos a s r rest := by
  unfold codeAtomRealizesBytes at h
  dsimp only at h
  by_cases hGot : r.kind.isGotPcRel = true
  · rw [ite_eq_left hGot] at h
    by_cases hge3 : r.offset ≥ 3 ∧ pos ≤ r.offset - 3
    · rw [ite_eq_left (decide_eq_true hge3)] at h
      cases hgap : matchVerbatimGap ((r.offset - 3) - pos) a s with
      | none => rw [hgap] at h; cases h
      | some p =>
        rcases p with ⟨aG, sG⟩; rw [hgap] at h
        rcases aG with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩⟩ <;>
          try cases h
        rcases sG with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩⟩ <;>
          try cases h
        simp only [Bool.and_eq_true] at h
        rcases matchVerbatimGap_spec hgap with ⟨_, _, htake, ha', hs'⟩
        exact .got7 hGot hge3 htake a0 a1 a2 a3 a4 a5 a6 aNext s0 s1 s2 s3 s4 s5 s6 sNext
          ha' hs' h.1 h.2
    · rw [ite_eq_right (by simp [hge3])] at h
      by_cases hge2 : r.offset ≥ 2 ∧ pos = r.offset - 2
      · rw [ite_eq_left (decide_eq_true hge2)] at h
        rcases a with _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩⟩⟩ <;>
          try cases h
        rcases s with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩ <;>
          try cases h
        simp only [Bool.and_eq_true] at h
        exact .got6 hGot hge2 a1 a2 a3 a4 a5 a6 aNext s1 s2 s3 s4 s5 s6 sNext rfl rfl h.1 h.2
      · rw [ite_eq_right (by simp [hge2])] at h
        by_cases hle : pos ≤ r.offset
        · rw [ite_eq_left (decide_eq_true hle)] at h
          cases hgap : matchVerbatimGap (r.offset - pos) a s with
          | none => rw [hgap] at h; cases h
          | some p =>
            rcases p with ⟨aG, sG⟩; rw [hgap] at h
            rcases aG with _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, aNext⟩⟩⟩⟩ <;> try cases h
            rcases sG with _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩ <;> try cases h
            simp only [Bool.and_eq_true] at h
            rcases matchVerbatimGap_spec hgap with ⟨_, _, htake, ha', hs'⟩
            exact .got4 hGot hle htake a3 a4 a5 a6 aNext s3 s4 s5 s6 sNext ha' hs' h.1 h.2
        · rw [ite_eq_right (by simp [hle])] at h; cases h
  · rw [ite_eq_right hGot] at h
    have hNotGot : r.kind.isGotPcRel = false := Bool.eq_false_iff.mpr hGot
    by_cases hGd : r.kind = .tlsgd
    · rw [ite_eq_left (beq_iff_eq.mpr hGd)] at h
      cases rest with
      | nil => cases h
      | cons r2 rs' =>
        dsimp only at h
        by_cases hpair : (isTlsGetAddrCallReloc r2 && (r2.offset == r.offset + 8) &&
            decide (r.offset ≥ 4 ∧ pos ≤ r.offset - 4)) = true
        · rw [ite_eq_left hpair] at h
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpair
          cases hgap : matchVerbatimGap ((r.offset - 4) - pos) a s with
          | none => rw [hgap] at h; cases h
          | some p =>
            rcases p with ⟨aWin, sWin⟩; rw [hgap] at h; dsimp only at h
            by_cases h16 : 16 ≤ aWin.length ∧ 16 ≤ sWin.length
            · rw [ite_eq_left (decide_eq_true h16)] at h
              simp only [Bool.and_eq_true] at h
              rcases matchVerbatimGap_spec hgap with ⟨_, _, htake, ha', hs'⟩
              rw [ha', hs'] at h16 h
              exact .tlsgd hGd r2 rs' rfl hpair.1.1 hpair.1.2 hpair.2 htake h16 h.1 h.2
            · rw [ite_eq_right (by simp [h16])] at h; cases h
        · rw [ite_eq_right hpair] at h; cases h
    · rw [ite_eq_right (by simp [hGd])] at h
      by_cases hLd : r.kind = .tlsld
      · rw [ite_eq_left (beq_iff_eq.mpr hLd)] at h
        cases rest with
        | nil => cases h
        | cons r2 rs' =>
          dsimp only at h
          by_cases hpair : (isTlsGetAddrCallReloc r2 && decide (r.offset ≥ 3 ∧ pos ≤ r.offset - 3)) = true
          · rw [ite_eq_left hpair] at h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
            cases hgap : matchVerbatimGap ((r.offset - 3) - pos) a s with
            | none => rw [hgap] at h; cases h
            | some p =>
              rcases p with ⟨aWin, sWin⟩; rw [hgap] at h; dsimp only at h
              by_cases h12 : ((r2.offset == r.offset + 5) && (r2.kind == .plt32) &&
                  decide (12 ≤ aWin.length ∧ 12 ≤ sWin.length)) = true
              · rw [ite_eq_left h12] at h
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h12 h
                rcases matchVerbatimGap_spec hgap with ⟨_, _, htake, ha', hs'⟩
                rw [ha', hs'] at h12 h
                exact .tlsld12 hLd r2 rs' rfl hpair.1 h12.1.1 hpair.2 htake h12.2 h.2
              · rw [ite_eq_right h12] at h
                by_cases h13 : ((r2.offset == r.offset + 6) &&
                    decide (13 ≤ aWin.length ∧ 13 ≤ sWin.length)) = true
                · rw [ite_eq_left h13] at h
                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h13 h
                  rcases matchVerbatimGap_spec hgap with ⟨_, _, htake, ha', hs'⟩
                  rw [ha', hs'] at h13 h
                  exact .tlsld13 hLd r2 rs' rfl hpair.1 h13.1 hpair.2 htake h13.2 h.2
                · rw [ite_eq_right h13] at h; cases h
          · rw [ite_eq_right hpair] at h; cases h
      · rw [ite_eq_right (by simp [hLd])] at h
        by_cases hle : pos ≤ r.offset
        · rw [ite_eq_left (decide_eq_true hle)] at h
          cases hgap : matchVerbatimGap (r.offset - pos) a s with
          | none => rw [hgap] at h; cases h
          | some p =>
            rcases p with ⟨aAt, sAt⟩; rw [hgap] at h; dsimp only at h
            by_cases hw : relocWidth r.kind ≤ aAt.length ∧ relocWidth r.kind ≤ sAt.length
            · rw [ite_eq_left (decide_eq_true hw)] at h
              simp only [Bool.and_eq_true, beq_iff_eq] at h
              rcases matchVerbatimGap_spec hgap with ⟨_, _, htake, ha', hs'⟩
              rw [ha', hs'] at hw h
              exact .direct hNotGot hGd hLd hle htake hw h.1.1 h.1.2 h.2
            · rw [ite_eq_right (by simp [hw])] at h; cases h
        · rw [ite_eq_right (by simp [hle])] at h; cases h

/-- Every byte index `i ≥ pos` lying outside all relocation windows in `rs` is preserved verbatim
    between `atomRest` and `sliceRest`. -/
theorem codeAtomRealizesBytes_byte_outside {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s rs = true)
    {i : Nat} (hpos : pos ≤ i) (hout : byteOutsideRelocs rs i) :
    s.getD (i - pos) 0#8 = a.getD (i - pos) 0#8 := by
  match rs with
  | [] =>
    simp only [codeAtomRealizesBytes, beq_iff_eq] at h; rw [h]
  | r :: rest =>
    have houtR := hout r (List.Mem.head rest)
    have houtRest : byteOutsideRelocs rest i := fun r' hr' => hout r' (List.Mem.tail r hr')
    cases realizesStep_of_cons h with
    | got7 hGot hge3 htake _ _ _ _ _ _ _ aNext _ _ _ _ _ _ _ sNext ha hs _ htail =>
      simp only [relocSpanStart, relocSpanEnd, hGot, ↓reduceIte] at houtR
      rcases houtR with hlt | hge
      · exact getD_eq_of_take_eq htake (by omega)
      · have ih := codeAtomRealizesBytes_byte_outside htail hge houtRest
        rw [drop_cons7_eq ha, drop_cons7_eq hs, getD_drop_eq, getD_drop_eq] at ih
        have hidx : r.offset - 3 - pos + 7 + (i - (r.offset + 4)) = i - pos := by omega
        simpa only [hidx] using ih
    | got6 hGot hge2 _ _ _ _ _ _ aNext _ _ _ _ _ _ sNext ha hs _ htail =>
      simp only [relocSpanStart, relocSpanEnd, hGot, ↓reduceIte] at houtR
      rcases houtR with hlt | hge
      · omega
      · have ih := codeAtomRealizesBytes_byte_outside htail hge houtRest
        rw [ha, hs, show i - pos = (i - (r.offset + 4)) + 6 by omega]
        simpa [List.getD] using ih
    | got4 hGot hle htake _ _ _ _ aNext _ _ _ _ sNext ha hs _ htail =>
      simp only [relocSpanStart, relocSpanEnd, hGot, ↓reduceIte] at houtR
      rcases houtR with hlt | hge
      · exact getD_eq_of_take_eq htake (by omega)
      · have ih := codeAtomRealizesBytes_byte_outside htail hge houtRest
        rw [drop_cons4_eq ha, drop_cons4_eq hs, getD_drop_eq, getD_drop_eq] at ih
        have hidx : r.offset - pos + 4 + (i - (r.offset + 4)) = i - pos := by omega
        simpa only [hidx] using ih
    | tlsgd hGd r2 rs' hrest _ _ hge4 htake _ _ htail =>
      subst hrest
      have houtRs' : byteOutsideRelocs rs' i := fun r' hr' => houtRest r' (List.Mem.tail r2 hr')
      simp only [relocSpanStart, relocSpanEnd, hGd, X86.Obj.RelocKind.isGotPcRel,
        Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at houtR
      rcases houtR with hlt | hge
      · exact getD_eq_of_take_eq htake (by omega)
      · have ih := codeAtomRealizesBytes_byte_outside htail hge houtRs'
        rw [drop_add_eq_drop, drop_add_eq_drop, getD_drop_eq, getD_drop_eq] at ih
        have hidx : r.offset - 4 - pos + 16 + (i - (r.offset + 12)) = i - pos := by omega
        simpa only [hidx] using ih
    | tlsld12 hLd r2 rs' hrest _ _ hge3 htake _ htail =>
      subst hrest
      have houtRs' : byteOutsideRelocs rs' i := fun r' hr' => houtRest r' (List.Mem.tail r2 hr')
      have hspan : relocSpanStart r = r.offset - 3 ∧ relocSpanEnd r = r.offset + 10 := by
        simp [relocSpanStart, relocSpanEnd, hLd, X86.Obj.RelocKind.isGotPcRel]
      rw [hspan.1, hspan.2] at houtR
      rcases houtR with hlt | hge
      · exact getD_eq_of_take_eq htake (by omega)
      · have ih := codeAtomRealizesBytes_byte_outside htail (by omega) houtRs'
        rw [drop_add_eq_drop, drop_add_eq_drop, getD_drop_eq, getD_drop_eq] at ih
        have hidx : r.offset - 3 - pos + 12 + (i - (r.offset + 9)) = i - pos := by omega
        simpa only [hidx] using ih
    | tlsld13 hLd r2 rs' hrest _ _ hge3 htake _ htail =>
      subst hrest
      have houtRs' : byteOutsideRelocs rs' i := fun r' hr' => houtRest r' (List.Mem.tail r2 hr')
      have hspan : relocSpanStart r = r.offset - 3 ∧ relocSpanEnd r = r.offset + 10 := by
        simp [relocSpanStart, relocSpanEnd, hLd, X86.Obj.RelocKind.isGotPcRel]
      rw [hspan.1, hspan.2] at houtR
      rcases houtR with hlt | hge
      · exact getD_eq_of_take_eq htake (by omega)
      · have ih := codeAtomRealizesBytes_byte_outside htail hge houtRs'
        rw [drop_add_eq_drop, drop_add_eq_drop, getD_drop_eq, getD_drop_eq] at ih
        have hidx : r.offset - 3 - pos + 13 + (i - (r.offset + 10)) = i - pos := by omega
        simpa only [hidx] using ih
    | direct hNotGot hNotGd hNotLd hle htake _ _ _ htail =>
      simp only [relocSpanStart, relocSpanEnd, hNotGot, beq_iff_eq, hNotGd, hNotLd,
        Bool.false_eq_true, ↓reduceIte] at houtR
      rcases houtR with hlt | hge
      · exact getD_eq_of_take_eq htake (by omega)
      · have ih := codeAtomRealizesBytes_byte_outside htail hge houtRest
        rw [drop_add_eq_drop, drop_add_eq_drop, getD_drop_eq, getD_drop_eq] at ih
        have hidx : r.offset - pos + relocWidth r.kind + (i - (r.offset + relocWidth r.kind)) = i - pos := by
          omega
        simpa only [hidx] using ih

private theorem codeAtomRealizesSlice_bytes {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true) :
    codeAtomRealizesBytes pl (pl.atomAddr atom.id) 0 atom.bytes linkedBytes
      (sortRelocsByOffset atom.relocs) = true := by
  unfold codeAtomRealizesSlice at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- Any byte index `i` outside all relocation windows of `atom` matches `atom.bytes` verbatim. -/
theorem codeAtomRealizesSlice_byte_outside {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {i : Nat} (hout : byteOutsideRelocs atom.relocs i) :
    linkedBytes.getD i 0#8 = atom.bytes.getD i 0#8 := by
  have houtSorted : byteOutsideRelocs (sortRelocsByOffset atom.relocs) i := fun r hr =>
    hout r ((mem_sortRelocsByOffset_iff atom.relocs r).mp hr)
  simpa using codeAtomRealizesBytes_byte_outside (codeAtomRealizesSlice_bytes h) (Nat.zero_le i) houtSorted

/-- Any non-relocated instruction slice `[off, off + len)` in `linkedBytes` equals the
    corresponding slice of `atom.bytes`. -/
theorem codeAtomRealizesSlice_slice_eq {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {off len : Nat} (hout : sliceOutsideRelocs atom.relocs off len) :
    (linkedBytes.drop off).take len = (atom.bytes.drop off).take len := by
  have hlen : linkedBytes.length = atom.bytes.length := (codeAtomRealizesSlice_bounds h).1
  apply List.ext_getElem
  · simp [hlen]
  · intro j hj1 hj2
    have hjLen : j < len := by simp at hj1; omega
    have hjBound : off + j < atom.bytes.length := by simp at hj2; omega
    have hbyte := codeAtomRealizesSlice_byte_outside h (hout (off + j) (by omega) (by omega))
    have hjBoundL : off + j < linkedBytes.length := by omega
    simp only [List.getD, List.getElem?_eq_getElem hjBoundL, List.getElem?_eq_getElem hjBound,
      Option.getD_some] at hbyte
    simpa [List.getElem_take, List.getElem_drop] using hbyte

/-- Computable-predicate corollary of `codeAtomRealizesSlice_slice_eq`. -/
theorem codeAtomRealizesSlice_slice_eq_of_bool {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {off len : Nat} (hno : sliceHasNoReloc atom.relocs off len = true) :
    (linkedBytes.drop off).take len = (atom.bytes.drop off).take len :=
  codeAtomRealizesSlice_slice_eq h (sliceHasNoReloc_sound hno)

/-! ## 3. Non-Relocated Instruction Decode & `X86.codeAt` Soundness -/

/-- Decoding a non-relocated slice `[off, off + len)` in `linkedBytes` yields the exact same
    result as decoding `atom.bytes` at `[off, off + len)`. -/
theorem decode_linked_slice_eq_atom {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {off len : Nat} (hout : sliceOutsideRelocs atom.relocs off len) :
    X86.decode ((linkedBytes.drop off).take len) = X86.decode ((atom.bytes.drop off).take len) := by
  rw [codeAtomRealizesSlice_slice_eq h hout]

/-- If the non-relocated slice `[off, off + len)` of `atom.bytes` decodes to `(inst, len)`,
    then decoding `linkedBytes.drop off` (and `atom.bytes.drop off`) yields `some (inst, len)`. -/
theorem decode_linked_drop_of_atom_slice {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {off len : Nat} {inst : X86.Instr}
    (hout : sliceOutsideRelocs atom.relocs off len)
    (hdec : X86.decode ((atom.bytes.drop off).take len) = some (inst, len)) :
    X86.decode (linkedBytes.drop off) = some (inst, len) ∧
    X86.decode (linkedBytes.drop off) = X86.decode (atom.bytes.drop off) := by
  have hL : X86.decode (linkedBytes.drop off) = some (inst, len) := by
    rw [← List.take_append_drop len (linkedBytes.drop off), codeAtomRealizesSlice_slice_eq h hout]
    exact X86.decode_append hdec
  have hA : X86.decode (atom.bytes.drop off) = some (inst, len) := by
    rw [← List.take_append_drop len (atom.bytes.drop off)]
    exact X86.decode_append hdec
  exact ⟨hL, hL.trans hA.symm⟩

/-- Extract a persistent `X86.codeAt` subslice `[off, off + len)` from a larger `X86.codeAt`
    region. -/
theorem codeAt_subslice {base : BitVec 64} {bs : List (BitVec 8)} {off len : Nat}
    (hsub : off + len ≤ bs.length) (hbound : bs.length ≤ 2 ^ 64) :
    X86.codeAt base bs ⊢ X86.codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have htakeLen : (bs.take off).length = off := List.length_take_of_le (by omega)
  have hlen1 : (bs.take off).length + (bs.drop off).length ≤ 2 ^ 64 := by simp; omega
  have hsplit1 : X86.codeAt base bs =
      (X86.codeAt base (bs.take off) ∗ X86.codeAt (base + BitVec.ofNat 64 off) (bs.drop off)) := by
    have hEq := (congrArg (X86.codeAt base) h1).trans (X86.codeAt_append hlen1)
    rwa [htakeLen] at hEq
  have h2 : bs.drop off = (bs.drop off).take len ++ (bs.drop off).drop len :=
    (List.take_append_drop len (bs.drop off)).symm
  have hlen2 : ((bs.drop off).take len).length + ((bs.drop off).drop len).length ≤ 2 ^ 64 := by
    simp; omega
  have hsplit2 : X86.codeAt (base + BitVec.ofNat 64 off) (bs.drop off) =
      (X86.codeAt (base + BitVec.ofNat 64 off) ((bs.drop off).take len) ∗
        X86.codeAt (base + BitVec.ofNat 64 off + BitVec.ofNat 64 ((bs.drop off).take len).length)
          ((bs.drop off).drop len)) :=
    (congrArg (X86.codeAt (base + BitVec.ofNat 64 off)) h2).trans (X86.codeAt_append hlen2)
  rw [hsplit1, hsplit2]
  exact X86.Entails.trans (X86.sepConj_elim_right _ _) (X86.sepConj_elim_left _ _)

/-- Extract the exact unrelocated atom instruction slice from a realized `X86.codeAt` region. -/
theorem codeAt_atom_slice_of_noReloc {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {off len : Nat} (hno : sliceHasNoReloc atom.relocs off len = true)
    (hoff : off + len ≤ atom.bytes.length) :
    X86.codeAt (pl.atomAddr atom.id) linkedBytes ⊢
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) ((atom.bytes.drop off).take len) := by
  have ⟨hlen, _, hva⟩ := codeAtomRealizesSlice_bounds h
  rw [← codeAtomRealizesSlice_slice_eq_of_bool h hno]
  exact codeAt_subslice (by omega) (by have := (pl.atomAddr atom.id).isLt; omega)

/-! ## 4. Signed 32-Bit Little-Endian & Relocation Displacement Arithmetic -/

/-- Decoding `X86.Obj.leBytes32 v` recovers `v`. -/
theorem word32OfBytesLE_leBytes32 (v : BitVec 32) :
    X86.Obj.word32OfBytesLE (X86.Obj.leBytes32 v) 0 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [X86.Obj.word32OfBytesLE, X86.Obj.leBytes32, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8
  · simp [h1]
  · rw [ite_eq_right h1]
    by_cases h2 : i - 8 < 8
    · rw [ite_eq_left h2]; simp [h2, show 8 + (i - 8) = i by omega]
    · rw [ite_eq_right h2]
      by_cases h3 : i - 8 - 8 < 8
      · rw [ite_eq_left h3]; simp [h3, show 16 + (i - 8 - 8) = i by omega]
      · rw [ite_eq_right h3]; simp [show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

/-- If the 4 bytes of `xs` at `off` equal `X86.Obj.leBytes32 v`, then `word32OfBytesLE xs off = v`. -/
theorem word32OfBytesLE_of_take4 {xs : List (BitVec 8)} {off : Nat} {v : BitVec 32}
    (h : (xs.drop off).take 4 = X86.Obj.leBytes32 v) :
    X86.Obj.word32OfBytesLE xs off = v := by
  have hbyte : ∀ k, k < 4 → xs.getD (off + k) 0#8 = (X86.Obj.leBytes32 v).getD k 0#8 := by
    intro k hk
    have hk' := congrArg (fun l => l.getD k 0#8) h
    simpa [List.getD, List.getElem?_take, List.getElem?_drop, hk] using hk'
  have h0 : xs.getD off 0#8 = (X86.Obj.leBytes32 v).getD 0 0#8 := by simpa using hbyte 0 (by decide)
  have h1 := hbyte 1 (by decide)
  have h2 := hbyte 2 (by decide)
  have h3 := hbyte 3 (by decide)
  unfold X86.Obj.word32OfBytesLE
  rw [h0, h1, h2, h3]
  exact word32OfBytesLE_leBytes32 v

private theorem signExtend64_ofInt_inSigned32 (d : Int)
    (hlo : -(2 ^ 31 : Int) ≤ d) (hhi : d < (2 ^ 31 : Int)) :
    ((BitVec.ofInt 64 d).setWidth 32).signExtend 64 = BitVec.ofInt 64 d := by
  have h32 : (BitVec.ofInt 64 d).setWidth 32 = BitVec.ofInt 32 d := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_setWidth, BitVec.toInt_ofInt]
    have h1 : ((BitVec.ofInt 64 d).toNat : Int) = d % ((2 ^ 64 : Nat) : Int) := by
      rw [BitVec.toNat_ofInt]
      exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))
    rw [Int.bmod_def, Int.bmod_def, h1]
    have hmod : (d % ((2 ^ 64 : Nat) : Int)) % ((2 ^ 32 : Nat) : Int) = d % ((2 ^ 32 : Nat) : Int) := by
      omega
    rw [hmod]
  rw [h32]
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]

private theorem bv64_sub_add_comm (a b c : BitVec 64) : a - b + c = a + c - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm (-b) c,
    ← BitVec.add_assoc]

private theorem bv64_pcRel_reassoc (base nextOff relocOff target add64 : BitVec 64) :
    (base + nextOff) + (target + add64 - (base + relocOff)) =
      target + (add64 + (nextOff - relocOff)) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  have h1 : (base + nextOff) + (target + add64 + (-base + -relocOff)) =
      (base + -base) + (target + (add64 + (nextOff + -relocOff))) := by
    ac_rfl
  rw [h1, ← BitVec.sub_eq_add_neg, BitVec.sub_self, BitVec.zero_add]

/-- Exact sign-extension identity for all signed 32-bit PC-relative x86-64 relocations. -/
theorem signExtend64_relocWord32_pcRel {k : X86.Obj.RelocKind}
    (hk : k = .pc32 ∨ k = .plt32 ∨ k.isGotPcRel = true)
    {pc target : BitVec 64} {addend : Int}
    (hrange : X86.Obj.relocInRange k pc target addend = true) :
    (X86.Obj.relocWord32 k pc target addend).signExtend 64 =
      target + BitVec.ofInt 64 addend - pc := by
  have hEq :
      (X86.Obj.relocWord32 k pc target addend) = (target + BitVec.ofInt 64 addend - pc).setWidth 32 ∧
      (-(2 ^ 31 : Int) ≤ (target - pc).toInt + addend ∧
        (target - pc).toInt + addend < (2 ^ 31 : Int)) := by
    cases k <;> simp only [X86.Obj.RelocKind.isGotPcRel, reduceCtorEq, Bool.false_eq_true, or_self] at hk
    all_goals
      simp only [X86.Obj.relocInRange, X86.Obj.inSigned32Range, Bool.and_eq_true,
        decide_eq_true_eq] at hrange
      exact ⟨rfl, hrange⟩
  rcases hEq with ⟨hWord, hlo, hhi⟩
  have hOfInt : BitVec.ofInt 64 ((target - pc).toInt + addend) =
      target + BitVec.ofInt 64 addend - pc := by
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt, bv64_sub_add_comm]
  rw [hWord, ← hOfInt]
  exact signExtend64_ofInt_inSigned32 _ hlo hhi

/-- Exact RIP-relative target address computed by adding `disp32.signExtend 64` to
    `base + nextOff` for any in-range `PC32` / `PLT32` / `GOTPCREL*` relocation at `relocOff`. -/
theorem pcRel_target_eq {k : X86.Obj.RelocKind}
    (hk : k = .pc32 ∨ k = .plt32 ∨ k.isGotPcRel = true)
    {base target : BitVec 64} {relocOff nextOff : Nat} {addend : Int}
    (hrange : X86.Obj.relocInRange k (base + BitVec.ofNat 64 relocOff) target addend = true) :
    (base + BitVec.ofNat 64 nextOff) +
      (X86.Obj.relocWord32 k (base + BitVec.ofNat 64 relocOff) target addend).signExtend 64 =
      target + BitVec.ofInt 64 (addend + ((nextOff : Int) - (relocOff : Int))) := by
  rw [signExtend64_relocWord32_pcRel hk hrange]
  have hDiff : BitVec.ofInt 64 ((nextOff : Int) - (relocOff : Int)) =
      BitVec.ofNat 64 nextOff - BitVec.ofNat 64 relocOff := by
    rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_natCast,
      BitVec.ofInt_natCast, ← BitVec.sub_eq_add_neg]
  rw [BitVec.ofInt_add, hDiff]
  exact bv64_pcRel_reassoc base (BitVec.ofNat 64 nextOff) (BitVec.ofNat 64 relocOff) target
    (BitVec.ofInt 64 addend)

/-- Exact sign-extension identity for `R_X86_64_32S` (used by relaxed `mov -> imm32` GOT sites). -/
theorem signExtend64_relocWord32_abs32s {pc target : BitVec 64} {addend : Int}
    (hrange : X86.Obj.relocInRange .abs32s pc target addend = true) :
    (X86.Obj.relocWord32 .abs32s pc target addend).signExtend 64 =
      target + BitVec.ofInt 64 addend := by
  simp only [X86.Obj.relocInRange, X86.Obj.inSigned32Range, Bool.and_eq_true,
    decide_eq_true_eq] at hrange
  have hOfInt : BitVec.ofInt 64 (target.toInt + addend) = target + BitVec.ofInt 64 addend := by
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
  change ((target + BitVec.ofInt 64 addend).setWidth 32).signExtend 64 = _
  rw [← hOfInt]
  exact signExtend64_ofInt_inSigned32 _ hrange.1 hrange.2

/-! ## 5. Relocation Extraction (`PC32` / `PLT32` & `GOTPCREL*`) -/

private theorem codeAtomRealizesBytes_pc32_plt32_aux {pl : LinkPlacement} {base : BitVec 64}
    {pos : Nat} {a s : List (BitVec 8)} {rs : List RelocSite} {r : RelocSite}
    (h : codeAtomRealizesBytes pl base pos a s rs = true)
    (hr : r ∈ rs) (hkind : r.kind = .pc32 ∨ r.kind = .plt32)
    (hnotTls : notTlsPaired rs r) :
    pos ≤ r.offset ∧ r.offset + 4 ≤ pos + s.length ∧
    X86.Obj.relocInRange r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) r.addend = true ∧
    (s.drop (r.offset - pos)).take 4 =
      patchCodeRelocBytes r.kind (base + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend := by
  match rs with
  | [] => cases hr
  | r0 :: rest =>
    have hnotTlsRest : notTlsPaired rest r := fun r1 hr1 => hnotTls r1 (List.Mem.tail r0 hr1)
    cases realizesStep_of_cons h with
    | got7 hGot0 hge3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sNext _ hs _ htail =>
      have hne : r ≠ r0 := by
        intro heq; subst heq; rcases hkind with h1 | h1 <;> simp [h1, X86.Obj.RelocKind.isGotPcRel] at hGot0
      have hrRest : r ∈ rest := (List.mem_cons.mp hr).resolve_left hne
      rcases codeAtomRealizesBytes_pc32_plt32_aux htail hrRest hkind hnotTlsRest with ⟨hpo, hlen, hrng, htk⟩
      rw [drop_cons7_eq hs, List.length_drop] at hlen
      rw [drop_cons7_eq hs, drop_add_eq_drop] at htk
      have hidx : r0.offset - 3 - pos + 7 + (r.offset - (r0.offset + 4)) = r.offset - pos := by omega
      rw [hidx] at htk
      exact ⟨by omega, by omega, hrng, htk⟩
    | got6 hGot0 hge2 _ _ _ _ _ _ _ _ _ _ _ _ _ sNext _ hs _ htail =>
      have hne : r ≠ r0 := by
        intro heq; subst heq; rcases hkind with h1 | h1 <;> simp [h1, X86.Obj.RelocKind.isGotPcRel] at hGot0
      have hrRest : r ∈ rest := (List.mem_cons.mp hr).resolve_left hne
      rcases codeAtomRealizesBytes_pc32_plt32_aux htail hrRest hkind hnotTlsRest with ⟨hpo, hlen, hrng, htk⟩
      rw [hs, show r.offset - pos = (r.offset - (r0.offset + 4)) + 6 by omega]
      exact ⟨by omega, by simp at hlen ⊢; omega, hrng, by simpa [List.drop_succ_cons] using htk⟩
    | got4 hGot0 hle _ _ _ _ _ _ _ _ _ _ sNext _ hs _ htail =>
      have hne : r ≠ r0 := by
        intro heq; subst heq; rcases hkind with h1 | h1 <;> simp [h1, X86.Obj.RelocKind.isGotPcRel] at hGot0
      have hrRest : r ∈ rest := (List.mem_cons.mp hr).resolve_left hne
      rcases codeAtomRealizesBytes_pc32_plt32_aux htail hrRest hkind hnotTlsRest with ⟨hpo, hlen, hrng, htk⟩
      rw [drop_cons4_eq hs, List.length_drop] at hlen
      rw [drop_cons4_eq hs, drop_add_eq_drop] at htk
      have hidx : r0.offset - pos + 4 + (r.offset - (r0.offset + 4)) = r.offset - pos := by omega
      rw [hidx] at htk
      exact ⟨by omega, by omega, hrng, htk⟩
    | tlsgd hGd0 r2 rs' hrest _ hr2Off hge4 _ _ _ htail =>
      subst hrest
      have hne0 : r ≠ r0 := by intro heq; subst heq; rcases hkind with h1 | h1 <;> simp [h1] at hGd0
      have hne2 : r ≠ r2 := by intro heq; subst heq; exact (hnotTls r0 (List.Mem.head _)).1 hGd0 hr2Off
      have hr' : r ∈ rs' := (List.mem_cons.mp ((List.mem_cons.mp hr).resolve_left hne0)).resolve_left hne2
      have hnotTls' : notTlsPaired rs' r := fun r1 hr1 => hnotTlsRest r1 (List.Mem.tail r2 hr1)
      rcases codeAtomRealizesBytes_pc32_plt32_aux htail hr' hkind hnotTls' with ⟨hpo, hlen, hrng, htk⟩
      rw [List.length_drop, List.length_drop] at hlen
      rw [drop_add_eq_drop, drop_add_eq_drop] at htk
      have hidx : r0.offset - 4 - pos + (16 + (r.offset - (r0.offset + 12))) = r.offset - pos := by omega
      rw [hidx] at htk
      exact ⟨by omega, by omega, hrng, htk⟩
    | tlsld12 hLd0 r2 rs' hrest _ hr2Off hge3 _ _ htail =>
      subst hrest
      have hne0 : r ≠ r0 := by intro heq; subst heq; rcases hkind with h1 | h1 <;> simp [h1] at hLd0
      have hne2 : r ≠ r2 := by intro heq; subst heq; exact ((hnotTls r0 (List.Mem.head _)).2 hLd0).1 hr2Off
      have hr' : r ∈ rs' := (List.mem_cons.mp ((List.mem_cons.mp hr).resolve_left hne0)).resolve_left hne2
      have hnotTls' : notTlsPaired rs' r := fun r1 hr1 => hnotTlsRest r1 (List.Mem.tail r2 hr1)
      rcases codeAtomRealizesBytes_pc32_plt32_aux htail hr' hkind hnotTls' with ⟨hpo, hlen, hrng, htk⟩
      rw [List.length_drop, List.length_drop] at hlen
      rw [drop_add_eq_drop, drop_add_eq_drop] at htk
      have hidx : r0.offset - 3 - pos + (12 + (r.offset - (r0.offset + 9))) = r.offset - pos := by omega
      rw [hidx] at htk
      exact ⟨by omega, by omega, hrng, htk⟩
    | tlsld13 hLd0 r2 rs' hrest _ hr2Off hge3 _ _ htail =>
      subst hrest
      have hne0 : r ≠ r0 := by intro heq; subst heq; rcases hkind with h1 | h1 <;> simp [h1] at hLd0
      have hne2 : r ≠ r2 := by intro heq; subst heq; exact ((hnotTls r0 (List.Mem.head _)).2 hLd0).2 hr2Off
      have hr' : r ∈ rs' := (List.mem_cons.mp ((List.mem_cons.mp hr).resolve_left hne0)).resolve_left hne2
      have hnotTls' : notTlsPaired rs' r := fun r1 hr1 => hnotTlsRest r1 (List.Mem.tail r2 hr1)
      rcases codeAtomRealizesBytes_pc32_plt32_aux htail hr' hkind hnotTls' with ⟨hpo, hlen, hrng, htk⟩
      rw [List.length_drop, List.length_drop] at hlen
      rw [drop_add_eq_drop, drop_add_eq_drop] at htk
      have hidx : r0.offset - 3 - pos + (13 + (r.offset - (r0.offset + 10))) = r.offset - pos := by omega
      rw [hidx] at htk
      exact ⟨by omega, by omega, hrng, htk⟩
    | direct _ _ _ hle _ hw hrng hbytes htail =>
      rcases List.mem_cons.mp hr with rfl | hrRest
      · have hw4 : relocWidth r.kind = 4 := by
          rcases hkind with h1 | h1 <;> simp [h1, relocWidth, X86.Obj.RelocKind.patchBytes]
        rw [hw4] at hw hbytes
        have hlenS : 4 ≤ s.length - (r.offset - pos) := by simpa [List.length_drop] using hw.2
        exact ⟨hle, by omega, hrng, hbytes⟩
      · rcases codeAtomRealizesBytes_pc32_plt32_aux htail hrRest hkind hnotTlsRest with ⟨hpo, hlen, hrng', htk⟩
        rw [List.length_drop, List.length_drop] at hlen
        rw [drop_add_eq_drop, drop_add_eq_drop] at htk
        have hidx : r0.offset - pos + (relocWidth r0.kind + (r.offset - (r0.offset + relocWidth r0.kind))) =
            r.offset - pos := by omega
        rw [hidx] at htk
        exact ⟨by omega, by omega, hrng', htk⟩

/-- Exact `disp32` resolution for `R_X86_64_PC32` and `R_X86_64_PLT32` code relocations under
    `codeAtomRealizesSlice`. -/
theorem codeAtomRealizesSlice_pc32_plt32 {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {r : RelocSite} (hr : r ∈ atom.relocs) (hkind : r.kind = .pc32 ∨ r.kind = .plt32)
    (hnotTls : notTlsPaired atom.relocs r) :
    let base := pl.atomAddr atom.id
    let disp32 := X86.Obj.word32OfBytesLE linkedBytes r.offset
    r.offset + 4 ≤ linkedBytes.length ∧
    X86.Obj.relocInRange r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) r.addend = true ∧
    disp32 = X86.Obj.relocWord32 r.kind (base + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) r.addend ∧
    ∀ nextOff : Nat,
      (base + BitVec.ofNat 64 nextOff) + disp32.signExtend 64 =
        pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + ((nextOff : Int) - (r.offset : Int))) := by
  have hrS : r ∈ sortRelocsByOffset atom.relocs := (mem_sortRelocsByOffset_iff atom.relocs r).mpr hr
  have hnotTlsS : notTlsPaired (sortRelocsByOffset atom.relocs) r := fun r1 hr1 =>
    hnotTls r1 ((mem_sortRelocsByOffset_iff atom.relocs r1).mp hr1)
  rcases codeAtomRealizesBytes_pc32_plt32_aux (codeAtomRealizesSlice_bytes h) hrS hkind hnotTlsS with
    ⟨_, hlen, hrng, htk⟩
  simp only [Nat.zero_add, Nat.sub_zero] at hlen htk
  have hpatch : patchCodeRelocBytes r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
      (pl.codeTargetBase r.target) r.addend =
      X86.Obj.leBytes32 (X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend) := by
    rcases hkind with h1 | h1 <;> simp [h1, patchCodeRelocBytes, X86.Obj.relocPatchBytes]
  rw [hpatch] at htk
  have hdisp : X86.Obj.word32OfBytesLE linkedBytes r.offset =
      X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend :=
    word32OfBytesLE_of_take4 htk
  refine ⟨hlen, hrng, hdisp, fun nextOff => ?_⟩
  rw [hdisp]
  exact pcRel_target_eq (by rcases hkind with h1 | h1 <;> simp [h1]) hrng

/-- Defined-symbol corollary of `codeAtomRealizesSlice_pc32_plt32` resolving directly to
    `pl.targetBase r.target`. -/
theorem codeAtomRealizesSlice_pc32_plt32_targetBase {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {r : RelocSite} (hr : r ∈ atom.relocs) (hkind : r.kind = .pc32 ∨ r.kind = .plt32)
    (hnotTls : notTlsPaired atom.relocs r)
    (hdef : pl.isUndefWeakTarget r.target = false) (nextOff : Nat) :
    (pl.atomAddr atom.id + BitVec.ofNat 64 nextOff) +
      (X86.Obj.word32OfBytesLE linkedBytes r.offset).signExtend 64 =
      pl.targetBase r.target + BitVec.ofInt 64 (r.addend + ((nextOff : Int) - (r.offset : Int))) := by
  have hres := (codeAtomRealizesSlice_pc32_plt32 h hr hkind hnotTls).2.2.2 nextOff
  simpa [LinkPlacement.codeTargetBase, hdef] using hres

/-! ## 6. GOT Relocation Resolution (`GOTPCREL` / `GOTPCRELX` / `REX_GOTPCRELX`) -/

/-- Exact resolution outcome of a `GOTPCREL*` relocation site in `linkedBytes`: either unrelaxed
    (PC-relative displacement to `pl.gotSlot r.target`) or one of the static-linker relaxations
    targeting `pl.codeTargetBase r.target` directly. -/
inductive GotSiteResolution (atom : CodeAtom) (pl : LinkPlacement)
    (linkedBytes : List (BitVec 8)) (r : RelocSite) : Prop where
  /-- Unrelaxed GOT slot access: `disp32` at `r.offset` resolves to `pl.gotSlot r.target`. -/
  | unrelaxed
      (hlen : r.offset + 4 ≤ linkedBytes.length)
      (hrange : X86.Obj.relocInRange r.kind
        (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.gotSlot r.target) r.addend = true)
      (hdisp : X86.Obj.word32OfBytesLE linkedBytes r.offset =
        X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.gotSlot r.target) r.addend)
  /-- Relaxed `mov sym@GOTPCREL(%rip), %reg` (`8b`) → `lea sym(%rip), %reg` (`8d`). -/
  | movToLea
      (hoff : 2 ≤ r.offset)
      (hlen : r.offset + 4 ≤ linkedBytes.length)
      (hopOrig : atom.bytes.getD (r.offset - 2) 0#8 = 0x8b#8)
      (hopLinked : linkedBytes.getD (r.offset - 2) 0#8 = 0x8d#8)
      (hmodrm : linkedBytes.getD (r.offset - 1) 0#8 = atom.bytes.getD (r.offset - 1) 0#8)
      (hrange : X86.Obj.relocInRange .pc32
        (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = true)
      (hdisp : X86.Obj.word32OfBytesLE linkedBytes r.offset =
        X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) r.addend)
  /-- Relaxed `mov sym@GOTPCREL(%rip), %reg` (`8b`) → `mov $sym, %reg` (`c7`), sign-extended `imm32`. -/
  | movToImm32 (hasRex : Bool)
      (hoff : 2 ≤ r.offset)
      (hlen : r.offset + 4 ≤ linkedBytes.length)
      (hopOrig : atom.bytes.getD (r.offset - 2) 0#8 = 0x8b#8)
      (hopLinked : linkedBytes.getD (r.offset - 2) 0#8 = 0xc7#8)
      (hrange : X86.Obj.relocInRange .abs32s
        (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (r.addend + 4) = true)
      (himm : X86.Obj.word32OfBytesLE linkedBytes r.offset =
        X86.Obj.relocWord32 .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) (r.addend + 4))
  /-- Relaxed `call/jmp *sym@GOTPCREL(%rip)` → `addr32 call/jmp rel32` (`67 e8/e9 disp32`). -/
  | branchAddr32 (isCall : Bool)
      (hoff : 2 ≤ r.offset)
      (hlen : r.offset + 4 ≤ linkedBytes.length)
      (hrange : X86.Obj.relocInRange .pc32
        (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = true)
      (hdisp : X86.Obj.word32OfBytesLE linkedBytes r.offset =
        X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) r.addend)
  /-- Relaxed `call/jmp *sym@GOTPCREL(%rip)` → `call/jmp rel32; nop` (`e8/e9 disp32 90/66`). -/
  | branchNop (isCall : Bool)
      (hoff : 2 ≤ r.offset)
      (hlen : r.offset + 4 ≤ linkedBytes.length)
      (hrange : X86.Obj.relocInRange .pc32
        (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (r.addend + 1) = true)
      (hdisp : X86.Obj.word32OfBytesLE linkedBytes (r.offset - 1) =
        X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
          (pl.codeTargetBase r.target) (r.addend + 1))

private theorem detectGotRelaxBytes_movToLea {a1 a2 s1 s2 s6 : BitVec 8}
    {ro re : Option (BitVec 8)} (h : detectGotRelaxBytes a1 a2 s1 s2 s6 ro re = some .movToLea) :
    a1 = 0x8b#8 ∧ s1 = 0x8d#8 ∧ s2 = a2 := by
  unfold detectGotRelaxBytes at h
  by_cases h1 : (a1 == 0x8b#8 && (a2 &&& 0xc7#8) == 0x05#8) = true
  · rw [ite_eq_left h1] at h
    by_cases h2 : (s1 == 0x8d#8 && s2 == a2) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1 h2; exact ⟨h1.1, h2.1, h2.2⟩
    · rw [ite_eq_right h2] at h
      by_cases h3 : (s1 == 0xc7#8) = true
      · rw [ite_eq_left h3] at h; dsimp only at h
        by_cases h4 : (s2 == (0xc0#8 ||| ((a2 >>> 3) &&& 0x07#8))) = true
        · rw [ite_eq_left h4] at h
          cases ro <;> cases re <;> simp at h
          split at h <;> try split at h
          all_goals cases h
        · rw [ite_eq_right h4] at h; cases h
      · rw [ite_eq_right h3] at h; cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : (a1 == 0xff#8 && a2 == 0x15#8) = true
    · rw [ite_eq_left h2] at h
      by_cases h3 : (s1 == 0x67#8 && s2 == 0xe8#8) = true
      · rw [ite_eq_left h3] at h; cases h
      · rw [ite_eq_right h3] at h
        by_cases h4 : (s1 == 0xe8#8 && s6 == 0x90#8) = true
        · rw [ite_eq_left h4] at h; cases h
        · rw [ite_eq_right h4] at h; cases h
    · rw [ite_eq_right h2] at h
      by_cases h3 : (a1 == 0xff#8 && a2 == 0x25#8) = true
      · rw [ite_eq_left h3] at h
        by_cases h4 : (s1 == 0x67#8 && s2 == 0xe9#8) = true
        · rw [ite_eq_left h4] at h; cases h
        · rw [ite_eq_right h4] at h
          by_cases h5 : (s1 == 0xe9#8 && (s6 == 0x90#8 || s6 == 0x66#8)) = true
          · rw [ite_eq_left h5] at h; cases h
          · rw [ite_eq_right h5] at h; cases h
      · rw [ite_eq_right h3] at h; cases h

private theorem detectGotRelaxBytes_movToImm32 {a1 a2 s1 s2 s6 : BitVec 8}
    {ro re : Option (BitVec 8)} {hr : Bool}
    (h : detectGotRelaxBytes a1 a2 s1 s2 s6 ro re = some (.movToImm32 hr)) :
    a1 = 0x8b#8 ∧ s1 = 0xc7#8 := by
  unfold detectGotRelaxBytes at h
  by_cases h1 : (a1 == 0x8b#8 && (a2 &&& 0xc7#8) == 0x05#8) = true
  · rw [ite_eq_left h1] at h
    by_cases h2 : (s1 == 0x8d#8 && s2 == a2) = true
    · rw [ite_eq_left h2] at h; cases h
    · rw [ite_eq_right h2] at h
      by_cases h3 : (s1 == 0xc7#8) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at h1 h3; exact ⟨h1.1, h3⟩
      · rw [ite_eq_right h3] at h; cases h
  · rw [ite_eq_right h1] at h
    by_cases h2 : (a1 == 0xff#8 && a2 == 0x15#8) = true
    · rw [ite_eq_left h2] at h
      by_cases h3 : (s1 == 0x67#8 && s2 == 0xe8#8) = true
      · rw [ite_eq_left h3] at h; cases h
      · rw [ite_eq_right h3] at h
        by_cases h4 : (s1 == 0xe8#8 && s6 == 0x90#8) = true
        · rw [ite_eq_left h4] at h; cases h
        · rw [ite_eq_right h4] at h; cases h
    · rw [ite_eq_right h2] at h
      by_cases h3 : (a1 == 0xff#8 && a2 == 0x25#8) = true
      · rw [ite_eq_left h3] at h
        by_cases h4 : (s1 == 0x67#8 && s2 == 0xe9#8) = true
        · rw [ite_eq_left h4] at h; cases h
        · rw [ite_eq_right h4] at h
          by_cases h5 : (s1 == 0xe9#8 && (s6 == 0x90#8 || s6 == 0x66#8)) = true
          · rw [ite_eq_left h5] at h; cases h
          · rw [ite_eq_right h5] at h; cases h
      · rw [ite_eq_right h3] at h; cases h

private theorem gotRelaxBytes_outcome {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r : RelocSite}
    {a1 a2 s1 s2 s3 s4 s5 s6 : BitVec 8} {rexOrig? rexElf? : Option (BitVec 8)}
    (hgot : r.kind.isGotPcRel = true)
    (hoff : 2 ≤ r.offset) (hlen : r.offset + 4 ≤ linkedBytes.length)
    (ha1 : atom.bytes.getD (r.offset - 2) 0#8 = a1)
    (ha2 : atom.bytes.getD (r.offset - 1) 0#8 = a2)
    (hs1 : linkedBytes.getD (r.offset - 2) 0#8 = s1)
    (hs2 : linkedBytes.getD (r.offset - 1) 0#8 = s2)
    (hdrop0 : (linkedBytes.drop r.offset).take 4 = [s3, s4, s5, s6])
    (hdropM1 : (linkedBytes.drop (r.offset - 1)).take 4 = [s2, s3, s4, s5])
    (hchk :
      (match detectGotRelaxBytes a1 a2 s1 s2 s6 rexOrig? rexElf? with
       | some rk =>
         gotRelaxDispOk rk (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
           (pl.codeTargetBase r.target) r.addend [s3, s4, s5, s6] [s2, s3, s4, s5]
       | none =>
         X86.Obj.relocInRange r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
           (pl.gotSlot r.target) r.addend &&
         [s3, s4, s5, s6] == patchCodeRelocBytes r.kind
           (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.gotSlot r.target) r.addend) = true) :
    GotSiteResolution atom pl linkedBytes r := by
  have hpatchGot : ∀ tgt, patchCodeRelocBytes r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
      tgt r.addend = X86.Obj.leBytes32 (X86.Obj.relocWord32 r.kind
        (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) tgt r.addend) := by
    intro tgt; cases hk : r.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hgot
    all_goals rfl
  cases hdet : detectGotRelaxBytes a1 a2 s1 s2 s6 rexOrig? rexElf? with
  | none =>
    rw [hdet] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    rw [← hdrop0, hpatchGot] at hchk
    exact .unrelaxed hlen hchk.1 (word32OfBytesLE_of_take4 hchk.2)
  | some rk =>
    rw [hdet] at hchk
    cases rk with
    | movToLea =>
      have ⟨ho, hl, hm⟩ := detectGotRelaxBytes_movToLea hdet
      simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq, patchCodeRelocBytes,
        X86.Obj.relocPatchBytes] at hchk
      rw [← hdrop0] at hchk
      exact .movToLea hoff hlen (ha1.trans ho) (hs1.trans hl) (hs2.trans (hm.trans ha2.symm))
        hchk.1 (word32OfBytesLE_of_take4 hchk.2)
    | movToImm32 hasRex =>
      have ⟨ho, hl⟩ := detectGotRelaxBytes_movToImm32 hdet
      simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq, patchCodeRelocBytes,
        X86.Obj.relocPatchBytes] at hchk
      rw [← hdrop0] at hchk
      exact .movToImm32 hasRex hoff hlen (ha1.trans ho) (hs1.trans hl)
        hchk.1 (word32OfBytesLE_of_take4 hchk.2)
    | callAddr32 =>
      simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq, patchCodeRelocBytes,
        X86.Obj.relocPatchBytes] at hchk
      rw [← hdrop0] at hchk
      exact .branchAddr32 true hoff hlen hchk.1 (word32OfBytesLE_of_take4 hchk.2)
    | jmpAddr32 =>
      simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq, patchCodeRelocBytes,
        X86.Obj.relocPatchBytes] at hchk
      rw [← hdrop0] at hchk
      exact .branchAddr32 false hoff hlen hchk.1 (word32OfBytesLE_of_take4 hchk.2)
    | callNop =>
      simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq, patchCodeRelocBytes,
        X86.Obj.relocPatchBytes] at hchk
      rw [← hdropM1] at hchk
      exact .branchNop true hoff hlen hchk.1 (word32OfBytesLE_of_take4 hchk.2)
    | jmpNop =>
      simp only [gotRelaxDispOk, Bool.and_eq_true, beq_iff_eq, patchCodeRelocBytes,
        X86.Obj.relocPatchBytes] at hchk
      rw [← hdropM1] at hchk
      exact .branchNop false hoff hlen hchk.1 (word32OfBytesLE_of_take4 hchk.2)

private theorem codeAtomRealizesBytes_got_aux {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {pos : Nat} {rs : List RelocSite} {r : RelocSite}
    (h : codeAtomRealizesBytes pl (pl.atomAddr atom.id) pos
      (atom.bytes.drop pos) (linkedBytes.drop pos) rs = true)
    (hr : r ∈ rs) (hgot : r.kind.isGotPcRel = true)
    (hnotTls : notTlsPaired rs r) :
    GotSiteResolution atom pl linkedBytes r := by
  match rs with
  | [] => cases hr
  | r0 :: rest =>
    have hnotTlsRest : notTlsPaired rest r := fun r1 hr1 => hnotTls r1 (List.Mem.tail r0 hr1)
    cases realizesStep_of_cons h with
    | got7 _ hge3 _ a0 a1 a2 a3 a4 a5 a6 aNext s0 s1 s2 s3 s4 s5 s6 sNext ha hs hchk htail =>
      rw [drop_add_eq_drop, show pos + (r0.offset - 3 - pos) = r0.offset - 3 by omega] at ha hs
      rcases List.mem_cons.mp hr with rfl | hrRest
      · have hlen : r.offset + 4 ≤ linkedBytes.length := by
          have hlenDrop : (linkedBytes.drop (r.offset - 3)).length = sNext.length + 7 := by
            rw [← hs]; simp
          simp only [List.length_drop] at hlenDrop; omega
        have ha1 : atom.bytes.getD (r.offset - 2) 0#8 = a1 := by
          have := congrArg (fun l => l.getD 1 0#8) ha
          rw [getD_drop_eq, show r.offset - 3 + 1 = r.offset - 2 by omega] at this; exact this.symm
        have ha2 : atom.bytes.getD (r.offset - 1) 0#8 = a2 := by
          have := congrArg (fun l => l.getD 2 0#8) ha
          rw [getD_drop_eq, show r.offset - 3 + 2 = r.offset - 1 by omega] at this; exact this.symm
        have hs1 : linkedBytes.getD (r.offset - 2) 0#8 = s1 := by
          have := congrArg (fun l => l.getD 1 0#8) hs
          rw [getD_drop_eq, show r.offset - 3 + 1 = r.offset - 2 by omega] at this; exact this.symm
        have hs2 : linkedBytes.getD (r.offset - 1) 0#8 = s2 := by
          have := congrArg (fun l => l.getD 2 0#8) hs
          rw [getD_drop_eq, show r.offset - 3 + 2 = r.offset - 1 by omega] at this; exact this.symm
        have hdrop0 : (linkedBytes.drop r.offset).take 4 = [s3, s4, s5, s6] := by
          have := congrArg (fun l => (l.drop 3).take 4) hs
          rw [drop_add_eq_drop, show r.offset - 3 + 3 = r.offset by omega] at this; exact this.symm
        have hdropM1 : (linkedBytes.drop (r.offset - 1)).take 4 = [s2, s3, s4, s5] := by
          have := congrArg (fun l => (l.drop 2).take 4) hs
          rw [drop_add_eq_drop, show r.offset - 3 + 2 = r.offset - 1 by omega] at this; exact this.symm
        unfold checkGotWindow7 at hchk
        refine gotRelaxBytes_outcome (rexOrig? := some a0) (rexElf? := some s0)
          hgot (by omega) hlen ha1 ha2 hs1 hs2 hdrop0 hdropM1 ?_
        cases hdet : detectGotRelaxBytes a1 a2 s1 s2 s6 (some a0) (some s0) with
        | none =>
          rw [hdet] at hchk; simp only [Bool.and_eq_true] at hchk
          exact Bool.and_eq_true _ _ |>.mpr ⟨hchk.1.2, hchk.2⟩
        | some rk =>
          rw [hdet] at hchk
          cases rk with
          | movToImm32 b =>
            cases b
            · exact (Bool.and_eq_true _ _ |>.mp hchk).2
            · exact hchk
          | _ => exact (Bool.and_eq_true _ _ |>.mp hchk).2
      · have haNext : aNext = atom.bytes.drop (r0.offset + 4) := by
          simpa [show r0.offset - 3 + 7 = r0.offset + 4 by omega] using drop_cons7_eq ha
        have hsNext : sNext = linkedBytes.drop (r0.offset + 4) := by
          simpa [show r0.offset - 3 + 7 = r0.offset + 4 by omega] using drop_cons7_eq hs
        rw [haNext, hsNext] at htail
        exact codeAtomRealizesBytes_got_aux htail hrRest hgot hnotTlsRest
    | got6 _ hge2 a1 a2 a3 a4 a5 a6 aNext s1 s2 s3 s4 s5 s6 sNext ha hs hchk htail =>
      rcases List.mem_cons.mp hr with rfl | hrRest
      · have hlen : r.offset + 4 ≤ linkedBytes.length := by
          have hlenDrop : (linkedBytes.drop pos).length = sNext.length + 6 := by rw [hs]; simp
          simp only [List.length_drop] at hlenDrop; omega
        have ha1 : atom.bytes.getD (r.offset - 2) 0#8 = a1 := by
          have := congrArg (fun l => l.getD 0 0#8) ha
          rw [getD_drop_eq, hge2.2, Nat.add_zero] at this; exact this
        have ha2 : atom.bytes.getD (r.offset - 1) 0#8 = a2 := by
          have := congrArg (fun l => l.getD 1 0#8) ha
          rw [getD_drop_eq, show pos + 1 = r.offset - 1 by omega] at this; exact this
        have hs1 : linkedBytes.getD (r.offset - 2) 0#8 = s1 := by
          have := congrArg (fun l => l.getD 0 0#8) hs
          rw [getD_drop_eq, hge2.2, Nat.add_zero] at this; exact this
        have hs2 : linkedBytes.getD (r.offset - 1) 0#8 = s2 := by
          have := congrArg (fun l => l.getD 1 0#8) hs
          rw [getD_drop_eq, show pos + 1 = r.offset - 1 by omega] at this; exact this
        have hdrop0 : (linkedBytes.drop r.offset).take 4 = [s3, s4, s5, s6] := by
          have := congrArg (fun l => (l.drop 2).take 4) hs
          rw [drop_add_eq_drop, show pos + 2 = r.offset by omega] at this; exact this
        have hdropM1 : (linkedBytes.drop (r.offset - 1)).take 4 = [s2, s3, s4, s5] := by
          have := congrArg (fun l => (l.drop 1).take 4) hs
          rw [drop_add_eq_drop, show pos + 1 = r.offset - 1 by omega] at this; exact this
        unfold checkGotWindow6 at hchk
        refine gotRelaxBytes_outcome (rexOrig? := none) (rexElf? := none)
          hgot hge2.1 hlen ha1 ha2 hs1 hs2 hdrop0 hdropM1 ?_
        cases hdet : detectGotRelaxBytes a1 a2 s1 s2 s6 none none with
        | none =>
          rw [hdet] at hchk; simp only [Bool.and_eq_true] at hchk
          exact Bool.and_eq_true _ _ |>.mpr ⟨hchk.1.2, hchk.2⟩
        | some rk => rw [hdet] at hchk; exact hchk
      · have haNext : aNext = atom.bytes.drop (r0.offset + 4) := by
          have := congrArg (List.drop 6) ha
          rw [drop_add_eq_drop, show pos + 6 = r0.offset + 4 by omega] at this; exact this.symm
        have hsNext : sNext = linkedBytes.drop (r0.offset + 4) := by
          have := congrArg (List.drop 6) hs
          rw [drop_add_eq_drop, show pos + 6 = r0.offset + 4 by omega] at this; exact this.symm
        rw [haNext, hsNext] at htail
        exact codeAtomRealizesBytes_got_aux htail hrRest hgot hnotTlsRest
    | got4 _ hle _ _ _ _ _ aNext s3 s4 s5 s6 sNext ha hs hchk htail =>
      rw [drop_add_eq_drop, show pos + (r0.offset - pos) = r0.offset by omega] at ha hs
      rcases List.mem_cons.mp hr with rfl | hrRest
      · have hlen : r.offset + 4 ≤ linkedBytes.length := by
          have hlenDrop : (linkedBytes.drop r.offset).length = sNext.length + 4 := by rw [← hs]; simp
          simp only [List.length_drop] at hlenDrop; omega
        have hdrop0 : (linkedBytes.drop r.offset).take 4 = [s3, s4, s5, s6] := by
          exact (congrArg (List.take 4) hs).symm
        simp only [checkGotWindow4, Bool.and_eq_true, beq_iff_eq] at hchk
        have hpatchGot : patchCodeRelocBytes r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
            (pl.gotSlot r.target) r.addend = X86.Obj.leBytes32 (X86.Obj.relocWord32 r.kind
              (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.gotSlot r.target) r.addend) := by
          cases hk : r.kind <;> simp [hk, X86.Obj.RelocKind.isGotPcRel] at hgot
          all_goals rfl
        rw [← hdrop0, hpatchGot] at hchk
        exact .unrelaxed hlen hchk.1 (word32OfBytesLE_of_take4 hchk.2)
      · rw [drop_cons4_eq ha, drop_cons4_eq hs] at htail
        exact codeAtomRealizesBytes_got_aux htail hrRest hgot hnotTlsRest
    | tlsgd hGd0 r2 rs' hrest _ hr2Off hge4 _ _ _ htail =>
      subst hrest
      have hne0 : r ≠ r0 := by intro heq; subst heq; simp [hGd0, X86.Obj.RelocKind.isGotPcRel] at hgot
      have hne2 : r ≠ r2 := by intro heq; subst heq; exact (hnotTls r0 (List.Mem.head _)).1 hGd0 hr2Off
      have hr' : r ∈ rs' := (List.mem_cons.mp ((List.mem_cons.mp hr).resolve_left hne0)).resolve_left hne2
      have hnotTls' : notTlsPaired rs' r := fun r1 hr1 => hnotTlsRest r1 (List.Mem.tail r2 hr1)
      rw [drop_add_eq_drop, drop_add_eq_drop, drop_add_eq_drop, drop_add_eq_drop,
        show pos + (r0.offset - 4 - pos + 16) = r0.offset + 12 by omega] at htail
      exact codeAtomRealizesBytes_got_aux htail hr' hgot hnotTls'
    | tlsld12 hLd0 r2 rs' hrest _ hr2Off hge3 _ _ htail =>
      subst hrest
      have hne0 : r ≠ r0 := by intro heq; subst heq; simp [hLd0, X86.Obj.RelocKind.isGotPcRel] at hgot
      have hne2 : r ≠ r2 := by intro heq; subst heq; exact ((hnotTls r0 (List.Mem.head _)).2 hLd0).1 hr2Off
      have hr' : r ∈ rs' := (List.mem_cons.mp ((List.mem_cons.mp hr).resolve_left hne0)).resolve_left hne2
      have hnotTls' : notTlsPaired rs' r := fun r1 hr1 => hnotTlsRest r1 (List.Mem.tail r2 hr1)
      rw [drop_add_eq_drop, drop_add_eq_drop, drop_add_eq_drop, drop_add_eq_drop,
        show pos + (r0.offset - 3 - pos + 12) = r0.offset + 9 by omega] at htail
      exact codeAtomRealizesBytes_got_aux htail hr' hgot hnotTls'
    | tlsld13 hLd0 r2 rs' hrest _ hr2Off hge3 _ _ htail =>
      subst hrest
      have hne0 : r ≠ r0 := by intro heq; subst heq; simp [hLd0, X86.Obj.RelocKind.isGotPcRel] at hgot
      have hne2 : r ≠ r2 := by intro heq; subst heq; exact ((hnotTls r0 (List.Mem.head _)).2 hLd0).2 hr2Off
      have hr' : r ∈ rs' := (List.mem_cons.mp ((List.mem_cons.mp hr).resolve_left hne0)).resolve_left hne2
      have hnotTls' : notTlsPaired rs' r := fun r1 hr1 => hnotTlsRest r1 (List.Mem.tail r2 hr1)
      rw [drop_add_eq_drop, drop_add_eq_drop, drop_add_eq_drop, drop_add_eq_drop,
        show pos + (r0.offset - 3 - pos + 13) = r0.offset + 10 by omega] at htail
      exact codeAtomRealizesBytes_got_aux htail hr' hgot hnotTls'
    | direct hNotGot0 _ _ hle _ _ _ _ htail =>
      have hne0 : r ≠ r0 := by intro heq; subst heq; rw [hNotGot0] at hgot; cases hgot
      have hrRest : r ∈ rest := (List.mem_cons.mp hr).resolve_left hne0
      rw [drop_add_eq_drop, drop_add_eq_drop, drop_add_eq_drop, drop_add_eq_drop,
        show pos + (r0.offset - pos + relocWidth r0.kind) = r0.offset + relocWidth r0.kind by omega] at htail
      exact codeAtomRealizesBytes_got_aux htail hrRest hgot hnotTlsRest

/-- Complete classification and exact displacement/immediate resolution for any
    `R_X86_64_GOTPCREL` / `R_X86_64_GOTPCRELX` / `R_X86_64_REX_GOTPCRELX` relocation site. -/
theorem codeAtomRealizesSlice_got_reloc {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {r : RelocSite} (hr : r ∈ atom.relocs) (hgot : r.kind.isGotPcRel = true)
    (hnotTls : notTlsPaired atom.relocs r) :
    GotSiteResolution atom pl linkedBytes r := by
  have hrS : r ∈ sortRelocsByOffset atom.relocs := (mem_sortRelocsByOffset_iff atom.relocs r).mpr hr
  have hnotTlsS : notTlsPaired (sortRelocsByOffset atom.relocs) r := fun r1 hr1 =>
    hnotTls r1 ((mem_sortRelocsByOffset_iff atom.relocs r1).mp hr1)
  have hbytes := codeAtomRealizesSlice_bytes h
  simpa using codeAtomRealizesBytes_got_aux (pos := 0) (by simpa using hbytes) hrS hgot hnotTlsS

/-- Exact effective address of an unrelaxed `GOTPCREL*` memory operand: resolves directly to
    `pl.gotSlot r.target + (addend + (nextOff - r.offset))`. -/
theorem GotSiteResolution.unrelaxed_addr_eq {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r : RelocSite}
    (hgot : r.kind.isGotPcRel = true)
    (hrange : X86.Obj.relocInRange r.kind
      (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.gotSlot r.target) r.addend = true)
    (hdisp : X86.Obj.word32OfBytesLE linkedBytes r.offset =
      X86.Obj.relocWord32 r.kind (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.gotSlot r.target) r.addend)
    (nextOff : Nat) :
    (pl.atomAddr atom.id + BitVec.ofNat 64 nextOff) +
      (X86.Obj.word32OfBytesLE linkedBytes r.offset).signExtend 64 =
      pl.gotSlot r.target + BitVec.ofInt 64 (r.addend + ((nextOff : Int) - (r.offset : Int))) := by
  rw [hdisp]
  exact pcRel_target_eq (Or.inr (Or.inr hgot)) hrange

/-- Exact effective address of a linker-relaxed `mov sym@GOTPCREL(%rip) -> lea sym(%rip)` site:
    resolves directly to `pl.codeTargetBase r.target + (addend + (nextOff - r.offset))`. -/
theorem GotSiteResolution.movToLea_addr_eq {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r : RelocSite}
    (hrange : X86.Obj.relocInRange .pc32
      (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) r.addend = true)
    (hdisp : X86.Obj.word32OfBytesLE linkedBytes r.offset =
      X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) r.addend)
    (nextOff : Nat) :
    (pl.atomAddr atom.id + BitVec.ofNat 64 nextOff) +
      (X86.Obj.word32OfBytesLE linkedBytes r.offset).signExtend 64 =
      pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + ((nextOff : Int) - (r.offset : Int))) := by
  rw [hdisp]
  exact pcRel_target_eq (Or.inl rfl) hrange

/-- Exact sign-extended 64-bit immediate of a linker-relaxed `mov sym@GOTPCREL(%rip) -> mov $sym`
    site: equals `pl.codeTargetBase r.target + (r.addend + 4)` (which is `pl.codeTargetBase r.target`
    for the standard `r.addend = -4`). -/
theorem GotSiteResolution.movToImm32_val_eq {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r : RelocSite}
    (hrange : X86.Obj.relocInRange .abs32s
      (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (r.addend + 4) = true)
    (himm : X86.Obj.word32OfBytesLE linkedBytes r.offset =
      X86.Obj.relocWord32 .abs32s (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (r.addend + 4)) :
    (X86.Obj.word32OfBytesLE linkedBytes r.offset).signExtend 64 =
      pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + 4) := by
  rw [himm]
  exact signExtend64_relocWord32_abs32s hrange

/-- Exact branch target of a linker-relaxed `call/jmp rel32; nop` (`branchNop`) GOT site
    (`nextOff = r.offset + 3`): equals `pl.codeTargetBase r.target + (r.addend + 4)`. -/
theorem GotSiteResolution.branchNop_target_eq {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} {r : RelocSite}
    (hrange : X86.Obj.relocInRange .pc32
      (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset) (pl.codeTargetBase r.target) (r.addend + 1) = true)
    (hdisp : X86.Obj.word32OfBytesLE linkedBytes (r.offset - 1) =
      X86.Obj.relocWord32 .pc32 (pl.atomAddr atom.id + BitVec.ofNat 64 r.offset)
        (pl.codeTargetBase r.target) (r.addend + 1)) :
    (pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset + 3)) +
      (X86.Obj.word32OfBytesLE linkedBytes (r.offset - 1)).signExtend 64 =
      pl.codeTargetBase r.target + BitVec.ofInt 64 (r.addend + 4) := by
  rw [hdisp]
  have h := pcRel_target_eq (k := .pc32) (Or.inl rfl) (nextOff := r.offset + 3) hrange
  have hInt : r.addend + 1 + ((↑(r.offset + 3) : Int) - (r.offset : Int)) = r.addend + 4 := by omega
  simpa only [hInt] using h

/-! ## 7. Static `R_X86_64_TLSGD` → Local-Exec 16-Byte Realization -/

/-- Exact sign-extension identity for an in-range `R_X86_64_TLSGD` relocation:
    `(relocWord32 .tlsgd 0#64 target addend).signExtend 64 = target + BitVec.ofInt 64 (addend + 4)`
    (equal to `target` for the standard `addend = -4`). -/
theorem signExtend64_relocWord32_tlsgd {target : BitVec 64} {addend : Int}
    (hrange : X86.Obj.relocInRange .tlsgd 0#64 target addend = true) :
    (X86.Obj.relocWord32 .tlsgd 0#64 target addend).signExtend 64 =
      target + BitVec.ofInt 64 (addend + 4) := by
  simp only [X86.Obj.relocInRange, X86.Obj.inSigned32Range, Bool.and_eq_true,
    decide_eq_true_eq] at hrange
  have hOfInt : BitVec.ofInt 64 (target.toInt + (addend + 4)) =
      target + BitVec.ofInt 64 (addend + 4) := by
    rw [BitVec.ofInt_add, BitVec.ofInt_toInt]
  change ((target + BitVec.ofInt 64 (addend + 4)).setWidth 32).signExtend 64 = _
  rw [← hOfInt]
  exact signExtend64_ofInt_inSigned32 _ hrange.1 hrange.2

private theorem isTlsGetAddrCallReloc_ne_tlsgd {r : RelocSite}
    (h : isTlsGetAddrCallReloc r = true) : r.kind ≠ .tlsgd := by
  intro hk
  simp [isTlsGetAddrCallReloc, hk, X86.Obj.RelocKind.isGotPcRel] at h

private theorem codeAtomRealizesBytes_tlsgd_aux {pl : LinkPlacement} {base : BitVec 64}
    {rs : List RelocSite} {pos : Nat} {a s : List (BitVec 8)} {r : RelocSite}
    (hb : codeAtomRealizesBytes pl base pos a s rs = true)
    (hr : r ∈ rs) (hkind : r.kind = .tlsgd) :
    4 ≤ r.offset ∧ pos ≤ r.offset - 4 ∧ r.offset + 12 ≤ pos + s.length ∧
    X86.Obj.relocInRange .tlsgd 0#64 (pl.codeTargetBase r.target) r.addend = true ∧
    (s.drop ((r.offset - 4) - pos)).take 16 =
      X86.Obj.tlsGdLe16Bytes (X86.Obj.relocWord32 .tlsgd 0#64 (pl.codeTargetBase r.target) r.addend) := by
  cases rs with
  | nil => cases hr
  | cons r0 rest =>
    cases realizesStep_of_cons hb with
    | got7 hGot0 hge3 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hs _ htail =>
      have hne : r ≠ r0 := by intro heq; subst heq; simp [hkind, X86.Obj.RelocKind.isGotPcRel] at hGot0
      rcases codeAtomRealizesBytes_tlsgd_aux htail ((List.mem_cons.mp hr).resolve_left hne) hkind with
        ⟨h4, hpo, hlen, hrng, htk⟩
      rw [drop_cons7_eq hs, List.length_drop] at hlen
      rw [drop_cons7_eq hs, drop_add_eq_drop] at htk
      rw [show r0.offset - 3 - pos + 7 + (r.offset - 4 - (r0.offset + 4)) = r.offset - 4 - pos by omega] at htk
      exact ⟨h4, by omega, by omega, hrng, htk⟩
    | got6 hGot0 hge2 _ _ _ _ _ _ _ _ _ _ _ _ _ sNext _ hs _ htail =>
      have hne : r ≠ r0 := by intro heq; subst heq; simp [hkind, X86.Obj.RelocKind.isGotPcRel] at hGot0
      rcases codeAtomRealizesBytes_tlsgd_aux htail ((List.mem_cons.mp hr).resolve_left hne) hkind with
        ⟨h4, hpo, hlen, hrng, htk⟩
      have hlenS : s.length = 6 + sNext.length := by simp [hs]; omega
      have hsNext : sNext = s.drop 6 := by simp [hs]
      rw [hsNext, drop_add_eq_drop] at htk
      rw [show 6 + (r.offset - 4 - (r0.offset + 4)) = r.offset - 4 - pos by omega] at htk
      exact ⟨h4, by omega, by omega, hrng, htk⟩
    | got4 hGot0 hle _ _ _ _ _ _ _ _ _ _ _ _ hs _ htail =>
      have hne : r ≠ r0 := by intro heq; subst heq; simp [hkind, X86.Obj.RelocKind.isGotPcRel] at hGot0
      rcases codeAtomRealizesBytes_tlsgd_aux htail ((List.mem_cons.mp hr).resolve_left hne) hkind with
        ⟨h4, hpo, hlen, hrng, htk⟩
      rw [drop_cons4_eq hs, List.length_drop] at hlen
      rw [drop_cons4_eq hs, drop_add_eq_drop] at htk
      rw [show r0.offset - pos + 4 + (r.offset - 4 - (r0.offset + 4)) = r.offset - 4 - pos by omega] at htk
      exact ⟨h4, by omega, by omega, hrng, htk⟩
    | tlsgd hGd0 r2 rs' hrest hr2Call _ hge4 _ h16 hchk htail =>
      subst hrest
      by_cases heq : r = r0
      · subst heq
        simp only [checkTlsGdWindow16, Bool.and_eq_true, beq_iff_eq] at hchk
        have hlenS : r.offset + 12 ≤ pos + s.length := by
          have := h16.2; rw [List.length_drop] at this; omega
        exact ⟨hge4.1, hge4.2, hlenS, hchk.1.2, hchk.2⟩
      · have hne2 : r ≠ r2 := fun h => isTlsGetAddrCallReloc_ne_tlsgd hr2Call (h ▸ hkind)
        have hr' : r ∈ rs' := (List.mem_cons.mp ((List.mem_cons.mp hr).resolve_left heq)).resolve_left hne2
        rcases codeAtomRealizesBytes_tlsgd_aux htail hr' hkind with ⟨h4, hpo, hlen, hrng, htk⟩
        rw [List.length_drop, List.length_drop] at hlen
        rw [drop_add_eq_drop, drop_add_eq_drop] at htk
        rw [show r0.offset - 4 - pos + (16 + (r.offset - 4 - (r0.offset + 12))) = r.offset - 4 - pos by omega] at htk
        exact ⟨h4, by omega, by omega, hrng, htk⟩
    | tlsld12 hLd0 r2 rs' hrest hr2Call _ hge3 _ _ htail =>
      subst hrest
      have hne0 : r ≠ r0 := by intro heq; subst heq; simp [hkind] at hLd0
      have hne2 : r ≠ r2 := fun h => isTlsGetAddrCallReloc_ne_tlsgd hr2Call (h ▸ hkind)
      have hr' : r ∈ rs' := (List.mem_cons.mp ((List.mem_cons.mp hr).resolve_left hne0)).resolve_left hne2
      rcases codeAtomRealizesBytes_tlsgd_aux htail hr' hkind with ⟨h4, hpo, hlen, hrng, htk⟩
      rw [List.length_drop, List.length_drop] at hlen
      rw [drop_add_eq_drop, drop_add_eq_drop] at htk
      rw [show r0.offset - 3 - pos + (12 + (r.offset - 4 - (r0.offset + 9))) = r.offset - 4 - pos by omega] at htk
      exact ⟨h4, by omega, by omega, hrng, htk⟩
    | tlsld13 hLd0 r2 rs' hrest hr2Call _ hge3 _ _ htail =>
      subst hrest
      have hne0 : r ≠ r0 := by intro heq; subst heq; simp [hkind] at hLd0
      have hne2 : r ≠ r2 := fun h => isTlsGetAddrCallReloc_ne_tlsgd hr2Call (h ▸ hkind)
      have hr' : r ∈ rs' := (List.mem_cons.mp ((List.mem_cons.mp hr).resolve_left hne0)).resolve_left hne2
      rcases codeAtomRealizesBytes_tlsgd_aux htail hr' hkind with ⟨h4, hpo, hlen, hrng, htk⟩
      rw [List.length_drop, List.length_drop] at hlen
      rw [drop_add_eq_drop, drop_add_eq_drop] at htk
      rw [show r0.offset - 3 - pos + (13 + (r.offset - 4 - (r0.offset + 10))) = r.offset - 4 - pos by omega] at htk
      exact ⟨h4, by omega, by omega, hrng, htk⟩
    | direct _ hNotGd0 _ hle _ _ _ _ htail =>
      have hne0 : r ≠ r0 := by intro heq; subst heq; exact hNotGd0 hkind
      rcases codeAtomRealizesBytes_tlsgd_aux htail ((List.mem_cons.mp hr).resolve_left hne0) hkind with
        ⟨h4, hpo, hlen, hrng, htk⟩
      rw [List.length_drop, List.length_drop] at hlen
      rw [drop_add_eq_drop, drop_add_eq_drop] at htk
      rw [show r0.offset - pos + (relocWidth r0.kind + (r.offset - 4 - (r0.offset + relocWidth r0.kind))) = r.offset - 4 - pos by omega] at htk
      exact ⟨h4, by omega, by omega, hrng, htk⟩

/-- Exact 16-byte static Local-Exec (`TLSGD → LE`) byte realization for any `R_X86_64_TLSGD`
    relocation `r ∈ atom.relocs` in a realized `CodeAtom` slice:
    `[r.offset - 4, r.offset + 12)` equals `movq %fs:0, %rax; leaq tpoff32(%rax), %rax`. -/
theorem codeAtomRealizesSlice_tlsgd_reloc {atom : CodeAtom} {pl : LinkPlacement}
    {linkedBytes : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl linkedBytes = true)
    {r : RelocSite} (hr : r ∈ atom.relocs) (hkind : r.kind = .tlsgd) :
    4 ≤ r.offset ∧ r.offset + 12 ≤ linkedBytes.length ∧
    X86.Obj.relocInRange .tlsgd 0#64 (pl.codeTargetBase r.target) r.addend = true ∧
    (linkedBytes.drop (r.offset - 4)).take 16 =
      X86.Obj.tlsGdLe16Bytes (X86.Obj.relocWord32 .tlsgd 0#64 (pl.codeTargetBase r.target) r.addend) := by
  have hrS : r ∈ sortRelocsByOffset atom.relocs := (mem_sortRelocsByOffset_iff atom.relocs r).mpr hr
  rcases codeAtomRealizesBytes_tlsgd_aux (codeAtomRealizesSlice_bytes h) hrS hkind with
    ⟨h4, _, hlen, hrng, htk⟩
  exact ⟨h4, by simpa using hlen, hrng, by simpa using htk⟩

/-- Extract the exact 16-byte static Local-Exec `TLSGD → LE` `X86.codeAt` slice (and range/bounds
    facts) directly from `CodeAtomLoaded atom pl` for any `R_X86_64_TLSGD` relocation site. -/
theorem codeAtomLoaded_tlsgd_le16 {atom : CodeAtom} {pl : LinkPlacement} {r : RelocSite}
    (hr : r ∈ atom.relocs) (hkind : r.kind = .tlsgd) :
    CodeAtomLoaded atom pl ⊢
      ⌜4 ≤ r.offset ∧ r.offset + 12 ≤ atom.bytes.length ∧
        X86.Obj.relocInRange .tlsgd 0#64 (pl.codeTargetBase r.target) r.addend = true⌝ ∗
      X86.codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 (r.offset - 4))
        (X86.Obj.tlsGdLe16Bytes
          (X86.Obj.relocWord32 .tlsgd 0#64 (pl.codeTargetBase r.target) r.addend)) := by
  refine X86.sepExists_elim fun linkedBytes => ?_
  refine X86.pure_sepConj_elim_left fun hreal => ?_
  have ⟨h4, hlen, hrng, htk⟩ := codeAtomRealizesSlice_tlsgd_reloc hreal hr hkind
  have ⟨hEqLen, _, hva⟩ := codeAtomRealizesSlice_bounds hreal
  refine X86.pure_sepConj_intro_left ⟨h4, by omega, hrng⟩ ?_
  rw [← htk]
  exact codeAt_subslice (by omega) (by have := (pl.atomAddr atom.id).isLt; omega)

/-- Split the 16-byte static Local-Exec `TLSGD → LE` `X86.codeAt` region into its two decoded
    instructions: 9-byte `movq %fs:0, %rax` at `pc` and 7-byte `leaq tpoff32(%rax), %rax` at
    `pc + 9`. -/
theorem codeAt_tlsGdLe16_split (pc : BitVec 64) (tpoff32 : BitVec 32) :
    X86.codeAt pc (X86.Obj.tlsGdLe16Bytes tpoff32) =
      (X86.codeAt pc [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ∗
       X86.codeAt (pc + 9#64) ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff32)) := by
  have hcat : X86.Obj.tlsGdLe16Bytes tpoff32 =
      [0x64#8, 0x48#8, 0x8b#8, 0x04#8, 0x25#8, 0x00#8, 0x00#8, 0x00#8, 0x00#8] ++
      ([0x48#8, 0x8d#8, 0x80#8] ++ X86.Obj.leBytes32 tpoff32) := rfl
  rw [hcat]
  exact X86.codeAt_append (by simp [X86.Obj.leBytes32])

end ProofLib.X86.Lowering

end
