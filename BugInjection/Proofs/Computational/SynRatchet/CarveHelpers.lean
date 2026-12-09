/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Linear-Time Code-Atom & `.rodata` Transfer Helpers (`SynRatchet.CarveHelpers`)

Provides an O(N) variant of `codeAtomLoaded_transfer` (`codeAtomRelocsMatchAdj` /
`codeAtomLoaded_transfer_adj`) for large byte-identical code atoms such as
`decrypt_signal` (~400 relocations, where quadratic target-equality checks time out
in the kernel), plus shared `.rodata` symbol-slot and merged-atom helpers for
`Bug03Carve`, `Bug11Carve`, and `Bug12Carve`.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynRatchet.CarveHelpers

open Arm64
open AtomSep (
  SepProp SepPersistent Entails pers_dup sepConj_mono ptsTo ptsToU64
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId CodeAtom LinkPlacement ObjDataAtom RelocSite
  CodeAtomLoaded RODataAtomLoaded
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relocSiteAt_some
  relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
  dataAtomRealizesSlice dataAtomRealizesBytes
  checkRODataRelocs roDataAtomLoaded_extract_abs64
)

/-- Checks that relocation offsets are 4-byte aligned and strictly increasing. -/
@[expose] def strictlyIncreasingMod4 : List RelocSite → Bool
  | [] => true
  | [r] => r.offset % 4 == 0
  | r1 :: r2 :: rest =>
      (r1.offset % 4 == 0) && decide (r1.offset < r2.offset) &&
      strictlyIncreasingMod4 (r2 :: rest)

/-- Checks adjacent relocation pairs preserve target-equality (`O(N)` instead of `O(N^2)`). -/
@[expose] def adjTargetsMatch : List (RelocSite × RelocSite) → Bool
  | [] => true
  | [_] => true
  | p :: q :: rest =>
      ((p.1.target == q.1.target) == (p.2.target == q.2.target)) &&
      adjTargetsMatch (q :: rest)

/-- Linear-time decidable check that `a1` under `pl1` and `a2` under `pl2` realize
identical instruction words at every offset. -/
@[expose] def codeAtomRelocsMatchAdj (a1 a2 : CodeAtom)
    (pl1 pl2 : LinkPlacement) : Bool :=
  let pairs := List.zip a1.relocs a2.relocs
  a1.bytes == a2.bytes &&
  a1.align == a2.align &&
  pl1.atomAddr a1.id == pl2.atomAddr a2.id &&
  a1.relocs.length == a2.relocs.length &&
  strictlyIncreasingMod4 a1.relocs &&
  adjTargetsMatch pairs &&
  pairs.all (fun (r1, r2) =>
    r1.offset == r2.offset &&
    r1.kind == r2.kind &&
    r1.addend == r2.addend &&
    pl1.resolveTarget r1.target r1.addend == pl2.resolveTarget r2.target r2.addend &&
    pl1.targetBase r1.target == pl2.targetBase r2.target &&
    pl1.isUndefWeakTarget r1.target == pl2.isUndefWeakTarget r2.target &&
    pl1.gotSlot r1.target == pl2.gotSlot r2.target &&
    pl1.veneerAt a1.id r1.offset == pl2.veneerAt a2.id r2.offset)

private theorem strictlyIncreasingMod4_head_mod4 {r : RelocSite} {rs : List RelocSite}
    (h : strictlyIncreasingMod4 (r :: rs) = true) : r.offset % 4 = 0 := by
  cases rs with
  | nil => simpa [strictlyIncreasingMod4] using h
  | cons r2 rest =>
    simp only [strictlyIncreasingMod4, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1

private theorem strictlyIncreasingMod4_head_lt {r : RelocSite} {rs : List RelocSite}
    (h : strictlyIncreasingMod4 (r :: rs) = true) :
    ∀ x ∈ rs, r.offset < x.offset := by
  induction rs generalizing r with
  | nil => intro _ hx; cases hx
  | cons r2 rest ih =>
    simp only [strictlyIncreasingMod4, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    intro x hx
    cases hx with
    | head => exact h.1.2
    | tail _ hmem => exact Nat.lt_trans h.1.2 (ih h.2 x hmem)

private theorem adj_of_find_plus4 {rs1 rs2 : List RelocSite} {off : Nat}
    {r1 r2 r1' r2' : RelocSite}
    (hlen : rs1.length = rs2.length)
    (hoff : ∀ p ∈ List.zip rs1 rs2, p.1.offset = p.2.offset)
    (hinc : strictlyIncreasingMod4 rs1 = true)
    (hadj : adjTargetsMatch (List.zip rs1 rs2) = true)
    (h1 : relocSiteAt rs1 off = some r1) (h2 : relocSiteAt rs2 off = some r2)
    (h1' : relocSiteAt rs1 (off + 4) = some r1')
    (h2' : relocSiteAt rs2 (off + 4) = some r2') :
    (r1.target == r1'.target) = (r2.target == r2'.target) := by
  induction rs1 generalizing rs2 with
  | nil => simp [relocSiteAt] at h1
  | cons a1 t1 ih =>
    cases rs2 with
    | nil => simp at hlen
    | cons a2 t2 =>
      have ha_eq : a1.offset = a2.offset := hoff (a1, a2) (by simp)
      cases t1 with
      | nil =>
        simp only [relocSiteAt, List.find?_cons, List.find?_nil] at h1 h1'
        cases heq1 : (a1.offset == off) <;> simp [heq1] at h1
        cases heq2 : (a1.offset == off + 4) <;> simp [heq2] at h1'
        have h_1 : a1.offset = off := beq_iff_eq.mp heq1
        have h_2 : a1.offset = off + 4 := beq_iff_eq.mp heq2
        omega
      | cons b1 u1 =>
        cases t2 with
        | nil => simp at hlen
        | cons b2 u2 =>
          have hinc_orig : strictlyIncreasingMod4 (a1 :: b1 :: u1) = true := hinc
          simp only [strictlyIncreasingMod4, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq] at hinc
          rcases hinc with ⟨⟨ha_m4, hab_lt⟩, hinc_tl⟩
          simp only [List.zip_cons_cons, adjTargetsMatch, Bool.and_eq_true,
            beq_iff_eq] at hadj
          rcases hadj with ⟨hadj_hd, hadj_tl⟩
          have hb_eq : b1.offset = b2.offset := hoff (b1, b2) (by simp)
          have hb_m4 : b1.offset % 4 = 0 := strictlyIncreasingMod4_head_mod4 hinc_tl
          unfold relocSiteAt at h1 h2 h1' h2'
          rw [List.find?_cons] at h1 h2 h1' h2'
          rw [← ha_eq] at h2 h2'
          cases hit : (a1.offset == off) with
          | true =>
            have ha_off : a1.offset = off := beq_iff_eq.mp hit
            simp only [hit, Option.some.injEq] at h1 h2
            subst h1; subst h2
            have hne4 : (a1.offset == off + 4) = false := beq_false_of_ne (by omega)
            rw [hne4] at h1' h2'
            rw [List.find?_cons] at h1' h2'
            rw [← hb_eq] at h2'
            cases hitb : (b1.offset == off + 4) with
            | true =>
              simp only [hitb, Option.some.injEq] at h1' h2'
              subst h1'; subst h2'
              exact hadj_hd
            | false =>
              rw [hitb] at h1'
              obtain ⟨hmem_u, hoff_r1'⟩ := relocSiteAt_some h1'
              have hblt := strictlyIncreasingMod4_head_lt hinc_tl r1' hmem_u
              omega
          | false =>
            rw [hit] at h1 h2
            dsimp only at h1 h2
            obtain ⟨hmem_tl, hoff_r1⟩ := relocSiteAt_some h1
            have halt := strictlyIncreasingMod4_head_lt hinc_orig r1 hmem_tl
            have hne4 : (a1.offset == off + 4) = false := beq_false_of_ne (by omega)
            rw [hne4] at h1' h2'
            dsimp only at h1' h2'
            exact ih (rs2 := b2 :: u2) (by simpa using hlen)
              (fun p hp => hoff p (List.mem_cons_of_mem _ hp))
              hinc_tl hadj_tl h1 h2 h1' h2'

private def relocPairMatches (id1 id2 : AtomId) (pl1 pl2 : LinkPlacement)
    (r1 r2 : RelocSite) : Prop :=
  r1.offset = r2.offset ∧
  r1.kind = r2.kind ∧
  r1.addend = r2.addend ∧
  pl1.resolveTarget r1.target r1.addend = pl2.resolveTarget r2.target r2.addend ∧
  pl1.targetBase r1.target = pl2.targetBase r2.target ∧
  pl1.isUndefWeakTarget r1.target = pl2.isUndefWeakTarget r2.target ∧
  pl1.gotSlot r1.target = pl2.gotSlot r2.target ∧
  pl1.veneerAt id1 r1.offset = pl2.veneerAt id2 r2.offset

private theorem singleRelocRealizesWord_eq_of_match {id1 id2 : AtomId}
    {pl1 pl2 : LinkPlacement} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32}
    {r1 r2 : RelocSite} (hoff : r1.offset = off)
    (hm : relocPairMatches id1 id2 pl1 pl2 r1 r2) :
    singleRelocRealizesWord id1 pl1 pc off w0 wElf r1 =
      singleRelocRealizesWord id2 pl2 pc off w0 wElf r2 := by
  rcases hm with ⟨ho, hk, _, hres, _, huw, hgot, hven⟩
  rw [hoff, ← ho, hoff] at hven
  unfold singleRelocRealizesWord
  rw [hk, hres, huw, hgot, hven]

private theorem find_zip_match {rs1 rs2 : List RelocSite} {P : RelocSite → RelocSite → Prop}
    (hlen : rs1.length = rs2.length)
    (hall : ∀ p ∈ List.zip rs1 rs2, p.1.offset = p.2.offset ∧ P p.1 p.2)
    (off : Nat) :
    (relocSiteAt rs1 off = none ∧ relocSiteAt rs2 off = none) ∨
    (∃ r1 r2, relocSiteAt rs1 off = some r1 ∧ relocSiteAt rs2 off = some r2 ∧
      r1.offset = off ∧ (r1, r2) ∈ List.zip rs1 rs2 ∧ P r1 r2) := by
  induction rs1 generalizing rs2 with
  | nil =>
    cases rs2 with
    | nil => exact Or.inl ⟨rfl, rfl⟩
    | cons _ _ => simp at hlen
  | cons a1 t1 ih =>
    cases rs2 with
    | nil => simp at hlen
    | cons a2 t2 =>
      have hlen' : t1.length = t2.length := by simpa using hlen
      have hhd := hall (a1, a2) (by simp)
      have htl : ∀ p ∈ List.zip t1 t2, p.1.offset = p.2.offset ∧ P p.1 p.2 :=
        fun p hp => hall p (by simp [hp])
      unfold relocSiteAt
      simp only [List.find?_cons]
      have hbeq : (a1.offset == off) = (a2.offset == off) := by rw [hhd.1]
      rw [hbeq]
      cases hhit : (a2.offset == off) with
      | true =>
        have ha2 : a2.offset = off := beq_iff_eq.mp hhit
        exact Or.inr ⟨a1, a2, rfl, rfl, hhd.1.trans ha2, by simp, hhd.2⟩
      | false =>
        rcases ih hlen' htl with ⟨h1, h2⟩ | ⟨r1, r2, h1, h2, ho, hmem, hp⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨r1, r2, h1, h2, ho, by simp [hmem], hp⟩

private theorem codeAtomRealizesWords_eq_of_matchAdj {a1 a2 : CodeAtom}
    {pl1 pl2 : LinkPlacement} {base : BitVec 64}
    (hbytes : a1.bytes = a2.bytes)
    (hlen : a1.relocs.length = a2.relocs.length)
    (hinc : strictlyIncreasingMod4 a1.relocs = true)
    (hadj : adjTargetsMatch (List.zip a1.relocs a2.relocs) = true)
    (hall : ∀ p ∈ List.zip a1.relocs a2.relocs,
      relocPairMatches a1.id a2.id pl1 pl2 p.1 p.2) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a1 pl1 base n off atomRest sliceRest =
        codeAtomRealizesWords a2 pl2 base n off atomRest sliceRest := by
  have hoff : ∀ p ∈ List.zip a1.relocs a2.relocs, p.1.offset = p.2.offset :=
    fun p hp => (hall p hp).1
  have hall' : ∀ p ∈ List.zip a1.relocs a2.relocs,
      p.1.offset = p.2.offset ∧ relocPairMatches a1.id a2.id pl1 pl2 p.1 p.2 :=
    fun p hp => ⟨(hall p hp).1, hall p hp⟩
  have hrelAt : ∀ off,
      (relocSiteAt a1.relocs off = none ∧ relocSiteAt a2.relocs off = none) ∨
      (∃ r1 r2, relocSiteAt a1.relocs off = some r1 ∧ relocSiteAt a2.relocs off = some r2 ∧
        r1.offset = off ∧ (r1, r2) ∈ List.zip a1.relocs a2.relocs ∧
        relocPairMatches a1.id a2.id pl1 pl2 r1 r2) :=
    fun off => find_zip_match hlen hall' off
  have hadrp : ∀ off,
      (relaxableAdrpAddAt a1 off = none ∧ relaxableAdrpAddAt a2 off = none) ∨
      (∃ rd r1 r2, relaxableAdrpAddAt a1 off = some (rd, r1) ∧
        relaxableAdrpAddAt a2 off = some (rd, r2) ∧
        relocPairMatches a1.id a2.id pl1 pl2 r1 r2) := by
    intro off
    unfold relaxableAdrpAddAt
    rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, _, _, hpm1⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hs1, hs2]; dsimp only; rw [hpm1.2.1]
      by_cases hk : (r2.kind != .adrpHi21) = true
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rcases hrelAt (off + 4) with ⟨hn1', hn2'⟩ | ⟨r1', r2', hs1', hs2', _, _, hpm2⟩
        · rw [hn1', hn2']; exact Or.inl ⟨rfl, rfl⟩
        · rw [hs1', hs2']; dsimp only
          have ht := adj_of_find_plus4 hlen hoff hinc hadj hs1 hs2 hs1' hs2'
          rw [hbytes, hpm2.2.1, hpm1.2.2.1, hpm2.2.2.1, ht]
          split
          · exact Or.inr ⟨_, r1, r2, rfl, rfl, hpm1⟩
          · exact Or.inl ⟨rfl, rfl⟩
  have hgot : ∀ off,
      (relaxableGotPairAt a1 off = none ∧ relaxableGotPairAt a2 off = none) ∨
      (∃ rd r1 r2, relaxableGotPairAt a1 off = some (rd, r1) ∧
        relaxableGotPairAt a2 off = some (rd, r2) ∧
        relocPairMatches a1.id a2.id pl1 pl2 r1 r2) := by
    intro off
    unfold relaxableGotPairAt
    rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, _, _, hpm1⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hs1, hs2]; dsimp only; rw [hpm1.2.1, hpm1.2.2.1]
      by_cases hk : (r2.kind != .adrGotPage || r2.addend != 0) = true
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rcases hrelAt (off + 4) with ⟨hn1', hn2'⟩ | ⟨r1', r2', hs1', hs2', _, _, hpm2⟩
        · rw [hn1', hn2']; exact Or.inl ⟨rfl, rfl⟩
        · rw [hs1', hs2']; dsimp only
          have ht := adj_of_find_plus4 hlen hoff hinc hadj hs1 hs2 hs1' hs2'
          rw [hbytes, hpm2.2.1, hpm2.2.2.1, ht]
          split
          · exact Or.inr ⟨_, r1, r2, rfl, rfl, hpm1⟩
          · exact Or.inl ⟨rfl, rfl⟩
  have htls : ∀ off,
      (relaxableTlsIePairAt a1 off = none ∧ relaxableTlsIePairAt a2 off = none) ∨
      (∃ rd r1 r2, relaxableTlsIePairAt a1 off = some (rd, r1) ∧
        relaxableTlsIePairAt a2 off = some (rd, r2) ∧
        relocPairMatches a1.id a2.id pl1 pl2 r1 r2) := by
    intro off
    unfold relaxableTlsIePairAt
    rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, _, _, hpm1⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hs1, hs2]; dsimp only; rw [hpm1.2.1, hpm1.2.2.1]
      by_cases hk : (r2.kind != .tlsieAdrGottprelPage21 || r2.addend != 0) = true
      · simp [hk]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        rcases hrelAt (off + 4) with ⟨hn1', hn2'⟩ | ⟨r1', r2', hs1', hs2', _, _, hpm2⟩
        · rw [hn1', hn2']; exact Or.inl ⟨rfl, rfl⟩
        · rw [hs1', hs2']; dsimp only
          have ht := adj_of_find_plus4 hlen hoff hinc hadj hs1 hs2 hs1' hs2'
          rw [hbytes, hpm2.2.1, hpm2.2.2.1, ht]
          split
          · exact Or.inr ⟨_, r1, r2, rfl, rfl, hpm1⟩
          · exact Or.inl ⟨rfl, rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off atomRest sliceRest
    match n with
    | 0 => rfl
    | 1 =>
      simp only [codeAtomRealizesWords]
      rcases hrelAt off with ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, ho, _, hpm⟩
      · rw [hn1, hn2]
      · rw [hs1, hs2]; exact singleRelocRealizesWord_eq_of_match ho hpm
    | k' + 2 =>
      simp only [codeAtomRealizesWords]
      rcases hadrp off with ⟨hn1, hn2⟩ | ⟨rd, r1, r2, hs1, hs2, hpm⟩
      · rw [hn1, hn2]
        rcases hgot off with ⟨hn1g, hn2g⟩ | ⟨rd, r1, r2, hs1g, hs2g, hpm⟩
        · rw [hn1g, hn2g]
          rcases htls off with ⟨hn1t, hn2t⟩ | ⟨rd, r1, r2, hs1t, hs2t, hpm⟩
          · rw [hn1t, hn2t]
            have hword :
                (match relocSiteAt a1.relocs off with
                  | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                  | some r => singleRelocRealizesWord a1.id pl1 (base + BitVec.ofNat 64 off)
                      off (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) =
                (match relocSiteAt a2.relocs off with
                  | none => (Arm64.word32OfBytesLE sliceRest 0 == Arm64.word32OfBytesLE atomRest 0)
                  | some r => singleRelocRealizesWord a2.id pl2 (base + BitVec.ofNat 64 off)
                      off (Arm64.word32OfBytesLE atomRest 0) (Arm64.word32OfBytesLE sliceRest 0) r) := by
              rcases hrelAt off with ⟨hn1r, hn2r⟩ | ⟨r1, r2, hs1r, hs2r, ho, _, hpm⟩
              · rw [hn1r, hn2r]
              · rw [hs1r, hs2r]; exact singleRelocRealizesWord_eq_of_match ho hpm
            dsimp only
            exact congr (congrArg (· && ·) hword)
              (ih (k' + 1) (by omega) (off + 4) (atomRest.drop 4) (sliceRest.drop 4))
          · rw [hs1t, hs2t]
            dsimp only
            rw [hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1,
              ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]
        · rw [hs1g, hs2g]
          dsimp only
          rw [hpm.2.2.2.2.1, hpm.2.2.2.2.2.2.1,
            ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]
      · rw [hs1, hs2]
        dsimp only
        rw [hpm.2.2.2.1, ih k' (by omega) (off + 8) (atomRest.drop 8) (sliceRest.drop 8)]

/-- Linear-time transfer `CodeAtomLoaded a2 pl2 ⊢ CodeAtomLoaded a1 pl1` from
`codeAtomRelocsMatchAdj a1 a2 pl1 pl2 = true`. -/
theorem codeAtomLoaded_transfer_adj {a1 a2 : CodeAtom} {pl1 pl2 : LinkPlacement}
    (hmatch : codeAtomRelocsMatchAdj a1 a2 pl1 pl2 = true) :
    CodeAtomLoaded a2 pl2 ⊢ CodeAtomLoaded a1 pl1 := by
  unfold codeAtomRelocsMatchAdj at hmatch
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hmatch
  rcases hmatch with ⟨⟨⟨⟨⟨⟨hbytes, halign⟩, haddr⟩, hlen⟩, hinc⟩, hadj⟩, hall0⟩
  have hall : ∀ p ∈ List.zip a1.relocs a2.relocs,
      relocPairMatches a1.id a2.id pl1 pl2 p.1 p.2 := by
    intro ⟨r1, r2⟩ hp
    have h := hall0 (r1, r2) hp
    rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  have hrelAll :
      a1.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a1.bytes.length)) =
      a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) := by
    rw [hbytes]
    have haux : ∀ (l1 l2 : List RelocSite),
        l1.length = l2.length →
        (∀ p ∈ List.zip l1 l2, p.1.offset = p.2.offset) →
        l1.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) =
        l2.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) := by
      intro l1 l2 hl ho
      induction l1 generalizing l2 with
      | nil => cases l2 with | nil => rfl | cons _ _ => simp at hl
      | cons x1 xs1 ih =>
        cases l2 with
        | nil => simp at hl
        | cons x2 xs2 =>
          have hhd : x1.offset = x2.offset := ho (x1, x2) (by simp)
          simp only [List.all_cons, hhd]
          congr 1
          exact ih xs2 (by simpa using hl) (fun p hp => ho p (by simp [hp]))
    exact haux a1.relocs a2.relocs hlen (fun p hp => (hall p hp).1)
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  rw [haddr]
  refine pure_sepConj_intro_left ?_ Entails.rfl
  rw [← hreal]
  unfold codeAtomRealizesSlice
  dsimp only
  rw [haddr, halign, hrelAll,
    codeAtomRealizesWords_eq_of_matchAdj hbytes hlen hinc hadj hall]
  rw [hbytes]

/-- Persistent conjunction fan-out helper. -/
theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

/-- Extract a single `.abs64` symbol pointer slot from an `RODataAtomLoaded` vtable atom. -/
theorem rodata_reloc_sym64 (pl : LinkPlacement) (vtAtom : ObjDataAtom)
    (off : Nat) (sym : String)
    (hok : checkRODataRelocs vtAtom = true := by decide)
    (hrel : relocSiteAt vtAtom.relocs off =
      some { offset := off, kind := .abs64, target := .sym sym false, addend := 0 } := by rfl) :
    RODataAtomLoaded vtAtom pl ⊢
      ptsToU64 (pl.atomAddr vtAtom.id + BitVec.ofNat 64 off) .discarded (pl.symAddr sym) := by
  have h := roDataAtomLoaded_extract_abs64 vtAtom pl off (.sym sym false) 0 hok hrel
  simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase] using h

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split
      · split <;> simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]
      · simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

/-- Transfer `RODataAtomLoaded primary pl` to a linker-merged `secondary` atom with
identical bytes, size, and address and empty relocations. -/
theorem roData_of_merged_at {ctx : SepProp} [SepPersistent ctx]
    (pl : LinkPlacement) (primary secondary : ObjDataAtom)
    (hprim : ctx ⊢ RODataAtomLoaded primary pl)
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id)
    (hsz : secondary.size = primary.size)
    (hbs : secondary.bytes = primary.bytes)
    (hr1 : primary.relocs = [])
    (hr2 : secondary.relocs = [])
    (hal : (pl.atomAddr secondary.id).toNat % secondary.align.max 1 = 0) :
    ctx ⊢ RODataAtomLoaded secondary pl := by
  refine Entails.trans hprim ?_
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_congr pl (pl.atomAddr primary.id) hsz (hr2.trans hr1.symm)]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

end BugInjection.Proofs.Computational.SynRatchet.CarveHelpers
