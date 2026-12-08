/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Placement-Aware `CodeAtomLoaded` & `RODataAtomLoaded` Transfer (`AtomTransfer`)

Allows static canonical mutant `CodeAtom` proofs in `Tier1a` (using canonical
`AtomId`s from `ProtocolAtoms`) to transfer cleanly onto dynamically extracted
`GeneratedLean.BugInjectionMutantAtoms` atoms whose `.o` stem or local section
indices differ, via a single `decide +kernel` check at the `DisproofComputational`
leaf.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.AtomTransfer

open AtomSep (Entails SepProp sepExists_elim sepExists_intro pure_sepConj_elim_left
  pure_sepConj_intro_left)
open AtomSep.ObjLink (
  AtomId CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded
  RelocSite TargetRef codeAtomRealizesSlice codeAtomRealizesWords
  dataAtomRealizesSlice relocSiteAt relaxableAdrpAddAt relaxableGotPairAt
  relaxableTlsIePairAt singleRelocRealizesWord
)

/-- Rebind `dstId`'s `atomAddr` and `veneerAt` to `srcId`'s values while leaving
every other `AtomId`, `symAddr`, `gotSlot`, and `undefWeak` unchanged. -/
def rebindPlAtom (pl : LinkPlacement) (srcId dstId : AtomId) : LinkPlacement :=
  { pl with
    atomAddr := fun id => if id == dstId then pl.atomAddr srcId else pl.atomAddr id
    veneerAt := fun id off =>
      if id == dstId then pl.veneerAt srcId off else pl.veneerAt id off }

theorem rebindPlAtom_atomAddr_self (pl : LinkPlacement) (srcId dstId : AtomId) :
    (rebindPlAtom pl srcId dstId).atomAddr dstId = pl.atomAddr srcId := by
  simp [rebindPlAtom]

theorem rebindPlAtom_atomAddr_ne (pl : LinkPlacement) {srcId dstId id : AtomId}
    (hne : id ≠ dstId) :
    (rebindPlAtom pl srcId dstId).atomAddr id = pl.atomAddr id := by
  simp [rebindPlAtom, hne]

theorem rebindPlAtom_symAddr (pl : LinkPlacement) (srcId dstId : AtomId)
    (s : String) :
    (rebindPlAtom pl srcId dstId).symAddr s = pl.symAddr s := rfl

theorem rebindPlAtom_veneerAt_self (pl : LinkPlacement) (srcId dstId : AtomId)
    (off : Nat) :
    (rebindPlAtom pl srcId dstId).veneerAt dstId off = pl.veneerAt srcId off := by
  simp [rebindPlAtom]

theorem rebindPlAtom_veneerAt_ne (pl : LinkPlacement) {srcId dstId id : AtomId}
    (hne : id ≠ dstId) (off : Nat) :
    (rebindPlAtom pl srcId dstId).veneerAt id off = pl.veneerAt id off := by
  simp [rebindPlAtom, hne]

theorem rebindPlAtom_targetBase_of_ne (pl : LinkPlacement)
    {srcId dstId : AtomId} {t : TargetRef}
    (hne : ∀ add, t ≠ .atom dstId add) :
    (rebindPlAtom pl srcId dstId).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id add =>
    have hid : id ≠ dstId := fun h => hne add (by rw [h])
    simp [LinkPlacement.targetBase, rebindPlAtom, hid]

/-- Sequentially rebind a list of `(srcId, dstId)` pairs onto `pl`. -/
def rebindPlAtoms (pl : LinkPlacement) :
    List (AtomId × AtomId) → LinkPlacement
  | [] => pl
  | (srcId, dstId) :: rest => rebindPlAtoms (rebindPlAtom pl srcId dstId) rest

theorem rebindPlAtoms_symAddr (pl : LinkPlacement) (pairs : List (AtomId × AtomId))
    (s : String) :
    (rebindPlAtoms pl pairs).symAddr s = pl.symAddr s := by
  induction pairs generalizing pl with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    exact ih (rebindPlAtom pl src dst)

theorem rebindPlAtoms_atomAddr_of_ne (pl : LinkPlacement)
    (pairs : List (AtomId × AtomId)) {id : AtomId}
    (hne : ∀ p ∈ pairs, id ≠ p.2) :
    (rebindPlAtoms pl pairs).atomAddr id = pl.atomAddr id := by
  induction pairs generalizing pl with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    have h1 : id ≠ dst := hne (src, dst) (by simp)
    have h2 : ∀ q ∈ rest, id ≠ q.2 := fun q hq => hne q (by simp [hq])
    rw [rebindPlAtoms, ih (rebindPlAtom pl src dst) h2,
      rebindPlAtom_atomAddr_ne pl h1]

theorem rebindPlAtoms_veneerAt_of_ne (pl : LinkPlacement)
    (pairs : List (AtomId × AtomId)) {id : AtomId}
    (hne : ∀ p ∈ pairs, id ≠ p.2) (off : Nat) :
    (rebindPlAtoms pl pairs).veneerAt id off = pl.veneerAt id off := by
  induction pairs generalizing pl with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨src, dst⟩
    have h1 : id ≠ dst := hne (src, dst) (by simp)
    have h2 : ∀ q ∈ rest, id ≠ q.2 := fun q hq => hne q (by simp [hq])
    rw [rebindPlAtoms, ih (rebindPlAtom pl src dst) h2,
      rebindPlAtom_veneerAt_ne pl h1 off]

/-- Check that two relocation tables agree on offsets, kinds, addends, resolved
target/GOT/weak/veneer addresses under `(pl1, id1)` vs `(pl2, id2)`, and
pairwise target equality (preserving `ld.lld` relaxable-pair detection). -/
def relocsEquivAtPl (pl1 pl2 : LinkPlacement) (id1 id2 : AtomId)
    (rs1 rs2 : List RelocSite) : Bool :=
  (rs1.length == rs2.length) &&
  ((rs1.zip rs2).all fun (r1, r2) =>
    r1.offset == r2.offset &&
    r1.kind == r2.kind &&
    r1.addend == r2.addend &&
    pl1.targetBase r1.target == pl2.targetBase r2.target &&
    pl1.gotSlot r1.target == pl2.gotSlot r2.target &&
    pl1.isUndefWeakTarget r1.target == pl2.isUndefWeakTarget r2.target &&
    pl1.veneerAt id1 r1.offset == pl2.veneerAt id2 r2.offset) &&
  ((rs1.zip rs2).all fun (a1, a2) =>
    (rs1.zip rs2).all fun (b1, b2) =>
      (a1.target == b1.target) == (a2.target == b2.target))

private theorem relocSiteAt_zip_iff :
    ∀ {rs1 rs2 : List RelocSite},
      rs1.length = rs2.length →
      (∀ p ∈ rs1.zip rs2, p.1.offset = p.2.offset) →
      ∀ (off : Nat),
        (relocSiteAt rs1 off = none ∧ relocSiteAt rs2 off = none) ∨
        (∃ r1 r2,
          relocSiteAt rs1 off = some r1 ∧
          relocSiteAt rs2 off = some r2 ∧
          (r1, r2) ∈ rs1.zip rs2)
  | [], [], _, _, _ => Or.inl ⟨rfl, rfl⟩
  | r1 :: t1, r2 :: t2, hlen, hoff, off => by
    have h1 : r1.offset = r2.offset := hoff (r1, r2) (by simp)
    unfold relocSiteAt
    simp only [List.find?_cons]
    rw [h1]
    cases hb : (r2.offset == off) with
    | true =>
      exact Or.inr ⟨r1, r2, rfl, rfl, by simp⟩
    | false =>
      have hlen' : t1.length = t2.length := by simpa using hlen
      have hoff' : ∀ p ∈ t1.zip t2, p.1.offset = p.2.offset :=
        fun p hp => hoff p (by simp [hp])
      rcases relocSiteAt_zip_iff hlen' hoff' off with ⟨hn1, hn2⟩ |
        ⟨x1, x2, hx1, hx2, hmem⟩
      · exact Or.inl ⟨hn1, hn2⟩
      · exact Or.inr ⟨x1, x2, hx1, hx2, by simp [hmem]⟩

private theorem resolveTarget_eq_of_targetBase {pl1 pl2 : LinkPlacement}
    {t1 t2 : TargetRef} {a : Int}
    (htb : pl1.targetBase t1 = pl2.targetBase t2) :
    pl1.resolveTarget t1 a = pl2.resolveTarget t2 a := by
  unfold LinkPlacement.resolveTarget
  rw [htb]

private theorem codeAtomRealizesWords_congr
    {a1 a2 : CodeAtom} {pl1 pl2 : LinkPlacement} {base : BitVec 64}
    (hbytes : a1.bytes = a2.bytes)
    (heq : relocsEquivAtPl pl1 pl2 a1.id a2.id a1.relocs a2.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a1 pl1 base n off atomRest sliceRest =
      codeAtomRealizesWords a2 pl2 base n off atomRest sliceRest := by
  unfold relocsEquivAtPl at heq
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at heq
  rcases heq with ⟨⟨hlen, hpt⟩, hpair⟩
  have hoff : ∀ p ∈ a1.relocs.zip a2.relocs, p.1.offset = p.2.offset :=
    fun p hp => (hpt p hp).1.1.1.1.1.1
  have hsingle : ∀ off pc w0 wElf,
      (match relocSiteAt a1.relocs off with
       | none => wElf == w0
       | some r => singleRelocRealizesWord a1.id pl1 pc off w0 wElf r) =
      (match relocSiteAt a2.relocs off with
       | none => wElf == w0
       | some r => singleRelocRealizesWord a2.id pl2 pc off w0 wElf r) := by
    intro off pc w0 wElf
    rcases relocSiteAt_zip_iff hlen hoff off with ⟨hn1, hn2⟩ |
      ⟨r1, r2, hr1, hr2, hmem⟩
    · rw [hn1, hn2]
    · rw [hr1, hr2]
      have hp := hpt (r1, r2) hmem
      dsimp only at hp
      rcases hp with ⟨⟨⟨⟨⟨⟨ho, hk⟩, ha⟩, htb⟩, hgot⟩, hwk⟩, hven⟩
      have hoffEq : r1.offset = off := by
        unfold relocSiteAt at hr1
        exact beq_iff_eq.mp
          (List.find?_some (p := fun r : RelocSite => r.offset == off) hr1)
      have hven' : pl1.veneerAt a1.id off = pl2.veneerAt a2.id off := by
        rw [← ho, hoffEq] at hven; exact hven
      dsimp only
      unfold singleRelocRealizesWord
      rw [hk, ha, resolveTarget_eq_of_targetBase htb, hgot, hwk, hven']
  have hadrp : ∀ off,
      (relaxableAdrpAddAt a1 off = none ∧ relaxableAdrpAddAt a2 off = none) ∨
      (∃ rd r1 r2,
        relaxableAdrpAddAt a1 off = some (rd, r1) ∧
        relaxableAdrpAddAt a2 off = some (rd, r2) ∧
        pl1.resolveTarget r1.target r1.addend =
          pl2.resolveTarget r2.target r2.addend) := by
    intro off
    unfold relaxableAdrpAddAt
    rcases relocSiteAt_zip_iff hlen hoff off with ⟨hn1, hn2⟩ |
      ⟨r1, s1, hr1, hs1, hm1⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hr1, hs1]; dsimp only
      have hp1 := hpt (r1, s1) hm1; dsimp only at hp1
      rcases hp1 with ⟨⟨⟨⟨⟨⟨_, hk1⟩, ha1⟩, htb1⟩, _⟩, _⟩, _⟩
      rw [hk1]
      cases hne : (s1.kind != .adrpHi21) with
      | true => exact Or.inl ⟨rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases relocSiteAt_zip_iff hlen hoff (off + 4) with ⟨hn3, hn4⟩ |
          ⟨r2, s2, hr2, hs2, hm2⟩
        · rw [hn3, hn4]; exact Or.inl ⟨rfl, rfl⟩
        · rw [hr2, hs2, hbytes]; dsimp only
          have hp2 := hpt (r2, s2) hm2; dsimp only at hp2
          rcases hp2 with ⟨⟨⟨⟨⟨⟨_, hk2⟩, ha2⟩, _⟩, _⟩, _⟩, _⟩
          have htEq : (r1.target == r2.target) = (s1.target == s2.target) :=
            hpair (r1, s1) hm1 (r2, s2) hm2
          rw [hk2, ha1, ha2, htEq]
          split
          · exact Or.inr ⟨_, r1, s1, rfl, rfl,
              by rw [ha1]; exact resolveTarget_eq_of_targetBase htb1⟩
          · exact Or.inl ⟨rfl, rfl⟩
  have hgotp : ∀ off,
      (relaxableGotPairAt a1 off = none ∧ relaxableGotPairAt a2 off = none) ∨
      (∃ rd r1 r2,
        relaxableGotPairAt a1 off = some (rd, r1) ∧
        relaxableGotPairAt a2 off = some (rd, r2) ∧
        pl1.targetBase r1.target = pl2.targetBase r2.target ∧
        pl1.gotSlot r1.target = pl2.gotSlot r2.target) := by
    intro off
    unfold relaxableGotPairAt
    rcases relocSiteAt_zip_iff hlen hoff off with ⟨hn1, hn2⟩ |
      ⟨r1, s1, hr1, hs1, hm1⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hr1, hs1]; dsimp only
      have hp1 := hpt (r1, s1) hm1; dsimp only at hp1
      rcases hp1 with ⟨⟨⟨⟨⟨⟨_, hk1⟩, ha1⟩, htb1⟩, hgot1⟩, _⟩, _⟩
      rw [hk1, ha1]
      cases hne : (s1.kind != .adrGotPage || s1.addend != 0) with
      | true => exact Or.inl ⟨rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases relocSiteAt_zip_iff hlen hoff (off + 4) with ⟨hn3, hn4⟩ |
          ⟨r2, s2, hr2, hs2, hm2⟩
        · rw [hn3, hn4]; exact Or.inl ⟨rfl, rfl⟩
        · rw [hr2, hs2, hbytes]; dsimp only
          have hp2 := hpt (r2, s2) hm2; dsimp only at hp2
          rcases hp2 with ⟨⟨⟨⟨⟨⟨_, hk2⟩, ha2⟩, _⟩, _⟩, _⟩, _⟩
          have htEq : (r1.target == r2.target) = (s1.target == s2.target) :=
            hpair (r1, s1) hm1 (r2, s2) hm2
          rw [hk2, ha2, htEq]
          split
          · exact Or.inr ⟨_, r1, s1, rfl, rfl, htb1, hgot1⟩
          · exact Or.inl ⟨rfl, rfl⟩
  have htlsp : ∀ off,
      (relaxableTlsIePairAt a1 off = none ∧
        relaxableTlsIePairAt a2 off = none) ∨
      (∃ rd r1 r2,
        relaxableTlsIePairAt a1 off = some (rd, r1) ∧
        relaxableTlsIePairAt a2 off = some (rd, r2) ∧
        pl1.targetBase r1.target = pl2.targetBase r2.target ∧
        pl1.gotSlot r1.target = pl2.gotSlot r2.target) := by
    intro off
    unfold relaxableTlsIePairAt
    rcases relocSiteAt_zip_iff hlen hoff off with ⟨hn1, hn2⟩ |
      ⟨r1, s1, hr1, hs1, hm1⟩
    · rw [hn1, hn2]; exact Or.inl ⟨rfl, rfl⟩
    · rw [hr1, hs1]; dsimp only
      have hp1 := hpt (r1, s1) hm1; dsimp only at hp1
      rcases hp1 with ⟨⟨⟨⟨⟨⟨_, hk1⟩, ha1⟩, htb1⟩, hgot1⟩, _⟩, _⟩
      rw [hk1, ha1]
      cases hne : (s1.kind != .tlsieAdrGottprelPage21 || s1.addend != 0) with
      | true => exact Or.inl ⟨rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rcases relocSiteAt_zip_iff hlen hoff (off + 4) with ⟨hn3, hn4⟩ |
          ⟨r2, s2, hr2, hs2, hm2⟩
        · rw [hn3, hn4]; exact Or.inl ⟨rfl, rfl⟩
        · rw [hr2, hs2, hbytes]; dsimp only
          have hp2 := hpt (r2, s2) hm2; dsimp only at hp2
          rcases hp2 with ⟨⟨⟨⟨⟨⟨_, hk2⟩, ha2⟩, _⟩, _⟩, _⟩, _⟩
          have htEq : (r1.target == r2.target) = (s1.target == s2.target) :=
            hpair (r1, s1) hm1 (r2, s2) hm2
          rw [hk2, ha2, htEq]
          split
          · exact Or.inr ⟨_, r1, s1, rfl, rfl, htb1, hgot1⟩
          · exact Or.inl ⟨rfl, rfl⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off atomRest sliceRest
    match n with
    | 0 => rfl
    | 1 =>
      unfold codeAtomRealizesWords
      exact hsingle off _ _ _
    | k' + 2 =>
      unfold codeAtomRealizesWords
      rcases hadrp off with ⟨ha1, ha2⟩ | ⟨rd, r1, r2, ha1, ha2, hres⟩
      · rw [ha1, ha2]; dsimp only
        rcases hgotp off with ⟨hg1, hg2⟩ | ⟨rd, r1, r2, hg1, hg2, htb, hgot⟩
        · rw [hg1, hg2]; dsimp only
          rcases htlsp off with ⟨ht1, ht2⟩ | ⟨rd, r1, r2, ht1, ht2, htb, hgot⟩
          · rw [ht1, ht2]; dsimp only
            exact congr (congrArg Bool.and (hsingle off _ _ _))
              (ih (k' + 1) (by omega) _ _ _)
          · rw [ht1, ht2]; dsimp only
            rw [htb, hgot, ih k' (by omega)]
        · rw [hg1, hg2]; dsimp only
          rw [htb, hgot, ih k' (by omega)]
      · rw [ha1, ha2]; dsimp only
        rw [hres, ih k' (by omega)]

/-- Transfer `CodeAtomLoaded a1 pl1` onto `CodeAtomLoaded a2 pl2` whenever their
bases, bytes, alignments, and resolved relocations match. -/
theorem codeAtomLoaded_transfer_relocs
    {a1 a2 : CodeAtom} {pl1 pl2 : LinkPlacement}
    (hbase : pl1.atomAddr a1.id = pl2.atomAddr a2.id)
    (hbytes : a1.bytes = a2.bytes)
    (halign : a1.align = a2.align)
    (hrel : relocsEquivAtPl pl1 pl2 a1.id a2.id a1.relocs a2.relocs = true) :
    CodeAtomLoaded a1 pl1 ⊢ CodeAtomLoaded a2 pl2 := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => ?_
  refine pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.of_eq (by rw [hbase]))
  have hall : a1.relocs.all (fun r =>
      r.offset % 4 == 0 && decide (r.offset + 4 ≤ a1.bytes.length)) =
      a2.relocs.all (fun r =>
      r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) := by
    unfold relocsEquivAtPl at hrel
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrel
    rcases hrel with ⟨⟨hlen, hpt⟩, _⟩
    rw [hbytes]
    let rec go : ∀ (l1 l2 : List RelocSite), l1.length = l2.length →
        (∀ p ∈ l1.zip l2, p.1.offset = p.2.offset) →
        l1.all (fun r =>
          r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) =
        l2.all (fun r =>
          r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length))
      | [], [], _, _ => rfl
      | x :: xs, y :: ys, hl, hp => by
        have hxy : x.offset = y.offset := hp (x, y) (by simp)
        simp only [List.all_cons, hxy]
        rw [go xs ys (by simpa using hl) (fun p h => hp p (by simp [h]))]
    exact go a1.relocs a2.relocs hlen
      (fun p hp => (hpt p hp).1.1.1.1.1.1)
  unfold codeAtomRealizesSlice at hreal ⊢
  dsimp only at hreal ⊢
  rw [← hbase, ← halign, ← hall, ← hbytes,
    ← codeAtomRealizesWords_congr hbytes hrel]
  exact hreal

private theorem dataAtomRealizesBytes_congr_noRelocs
    {a1 a2 : ObjDataAtom} {pl1 pl2 : LinkPlacement} {base : BitVec 64}
    (hsize : a1.size = a2.size) (hr1 : a1.relocs = []) (hr2 : a2.relocs = []) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      AtomSep.ObjLink.dataAtomRealizesBytes a1 pl1 base fuel off atomRest sliceRest =
      AtomSep.ObjLink.dataAtomRealizesBytes a2 pl2 base fuel off atomRest sliceRest
  | 0, off, _, _ => by simp [AtomSep.ObjLink.dataAtomRealizesBytes, hsize]
  | fuel + 1, off, atomRest, sliceRest => by
    unfold AtomSep.ObjLink.dataAtomRealizesBytes
    rw [hsize, hr1, hr2]
    simp only [relocSiteAt, List.find?_nil]
    split
    · rfl
    · rw [dataAtomRealizesBytes_congr_noRelocs hsize hr1 hr2 fuel]

/-- Transfer relocation-free `RODataAtomLoaded a1 pl1` onto `a2 pl2`. -/
theorem roDataAtomLoaded_transfer_noRelocs
    {a1 a2 : ObjDataAtom} {pl1 pl2 : LinkPlacement}
    (hbase : pl1.atomAddr a1.id = pl2.atomAddr a2.id)
    (hbytes : a1.bytes = a2.bytes)
    (halign : a1.align = a2.align)
    (hsize : a1.size = a2.size)
    (hr1 : a1.relocs = []) (hr2 : a2.relocs = []) :
    RODataAtomLoaded a1 pl1 ⊢ RODataAtomLoaded a2 pl2 := by
  unfold RODataAtomLoaded
  refine sepExists_elim fun slice => ?_
  refine pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.of_eq (by rw [hbase]))
  unfold dataAtomRealizesSlice at hreal ⊢
  dsimp only at hreal ⊢
  rw [← hbase, ← hbytes, ← halign, ← hsize,
    ← dataAtomRealizesBytes_congr_noRelocs hsize hr1 hr2]
  exact hreal

/-- Computable check that two data relocation lists match entry-for-entry in
offset, kind, and resolved target under `pl1` and `pl2`. -/
def dataRelocsEquivAtPl (pl1 pl2 : LinkPlacement)
    (rs1 rs2 : List RelocSite) : Bool :=
  rs1.length == rs2.length &&
  (rs1.zip rs2).all fun (r1, r2) =>
    r1.offset == r2.offset &&
    r1.kind == r2.kind &&
    pl1.resolveTarget r1.target r1.addend ==
      pl2.resolveTarget r2.target r2.addend

private theorem relocSiteAt_of_dataRelocsEquiv {pl1 pl2 : LinkPlacement}
    {rs1 rs2 : List RelocSite}
    (heq : dataRelocsEquivAtPl pl1 pl2 rs1 rs2 = true) (off : Nat) :
    (relocSiteAt rs1 off = none ∧ relocSiteAt rs2 off = none) ∨
    (∃ r1 r2, relocSiteAt rs1 off = some r1 ∧ relocSiteAt rs2 off = some r2 ∧
      r1.kind = r2.kind ∧
      pl1.resolveTarget r1.target r1.addend =
        pl2.resolveTarget r2.target r2.addend) := by
  unfold dataRelocsEquivAtPl at heq
  simp only [Bool.and_eq_true, beq_iff_eq] at heq
  rcases heq with ⟨hlen, hall⟩
  induction rs1 generalizing rs2 with
  | nil =>
    cases rs2 with
    | nil => left; simp [relocSiteAt]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases rs2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true,
        beq_iff_eq] at hall
      rcases hall with ⟨⟨⟨hoff, hkind⟩, htgt⟩, hrest⟩
      unfold relocSiteAt
      simp only [List.find?_cons, hoff]
      by_cases h : (y.offset == off) = true
      · right; exact ⟨x, y, by simp [h], by simp [h], hkind, htgt⟩
      · have h' : (y.offset == off) = false := Bool.eq_false_iff.mpr h
        simp only [h']
        exact ih (by simpa using hlen) hrest

private theorem dataAtomRealizesBytes_congr_relocs
    {a1 a2 : ObjDataAtom} {pl1 pl2 : LinkPlacement} {base : BitVec 64}
    (hsize : a1.size = a2.size)
    (hrel : dataRelocsEquivAtPl pl1 pl2 a1.relocs a2.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      AtomSep.ObjLink.dataAtomRealizesBytes a1 pl1 base fuel off atomRest sliceRest =
      AtomSep.ObjLink.dataAtomRealizesBytes a2 pl2 base fuel off atomRest sliceRest
  | 0, off, _, _ => by simp [AtomSep.ObjLink.dataAtomRealizesBytes, hsize]
  | fuel + 1, off, atomRest, sliceRest => by
    unfold AtomSep.ObjLink.dataAtomRealizesBytes
    rw [hsize]
    split
    · rfl
    · rcases relocSiteAt_of_dataRelocsEquiv hrel off with
        ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, hkind, htgt⟩
      · rw [hn1, hn2]; dsimp only
        rw [dataAtomRealizesBytes_congr_relocs hsize hrel fuel]
      · rw [hs1, hs2]; dsimp only
        rw [hkind, htgt]
        cases r2.kind <;>
          simp only [dataAtomRealizesBytes_congr_relocs hsize hrel fuel]

/-- Transfer `RODataAtomLoaded a1 pl1` onto `RODataAtomLoaded a2 pl2` whenever
their bases, bytes, alignments, sizes, and resolved data relocations match. -/
theorem roDataAtomLoaded_transfer_relocs
    {a1 a2 : ObjDataAtom} {pl1 pl2 : LinkPlacement}
    (hbase : pl1.atomAddr a1.id = pl2.atomAddr a2.id)
    (hbytes : a1.bytes = a2.bytes)
    (halign : a1.align = a2.align)
    (hsize : a1.size = a2.size)
    (hrel : dataRelocsEquivAtPl pl1 pl2 a1.relocs a2.relocs = true) :
    RODataAtomLoaded a1 pl1 ⊢ RODataAtomLoaded a2 pl2 := by
  unfold RODataAtomLoaded
  refine sepExists_elim fun slice => ?_
  refine pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.of_eq (by rw [hbase]))
  unfold dataAtomRealizesSlice at hreal ⊢
  dsimp only at hreal ⊢
  rw [← hbase, ← hbytes, ← halign, ← hsize,
    ← dataAtomRealizesBytes_congr_relocs hsize hrel]
  exact hreal

end BugInjection.Proofs.Computational.Tier1a.AtomTransfer
