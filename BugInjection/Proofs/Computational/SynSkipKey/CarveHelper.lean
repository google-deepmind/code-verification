/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.StaticCarve
public import BugInjection.Proofs.Computational.Tier1b.MutantStartup

/-!
# Generic Placement Rebinding & `.rodata` Transfer Helpers (`SynSkipKey.CarveHelper`)

Image-free lemmas shared by `Bug08Carve` and `Bug15Carve`:
- `rebindPl aliasFn pl`: rebinds aliased `AtomId`s in a `LinkPlacement` while preserving
  all non-aliased `CodeAtomLoaded`, `RODataAtomLoaded`, `RWDataAtomInit`, `BssDataAtomInit`,
  and `GotSlotFrozen` assertions.
- `dataAtomRelocsMatch` / `roDataAtomLoaded_transfer`: transfers `RODataAtomLoaded` across
  two `ObjDataAtom`s with identical size, bytes, address, alignment, and resolved relocations
  (handling both zero-reloc `SHF_MERGE` atoms and relocated panic/descriptor tables).
- `dup_entails`, `congr_sepConj`: small persistent-context combinators.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.SynSkipKey.CarveHelper

open Arm64
open AtomSep (
  SepProp SepPersistent Entails pers_dup sepConj_mono ptsTo
  sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom LinkPlacement ObjDataAtom
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  dataAtomRealizesBytes dataAtomRealizesSlice
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  relocSiteAt relocSiteAt_some
  relaxableAdrpAddAt relaxableAdrpAddAt_some
  relaxableGotPairAt relaxableGotPairAt_some
  relaxableTlsIePairAt relaxableTlsIePairAt_some
)

/-- Rebind aliased `AtomId`s in `pl` to their canonical mutant placement IDs while leaving
`symAddr`, `undefWeak`, `gotSlot`, `veneerAt`, and all non-aliased `atomAddr` entries intact. -/
@[expose] def rebindPl (aliasFn : AtomId → Option AtomId) (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    atomAddr := fun id =>
      match aliasFn id with
      | some canon => pl.atomAddr canon
      | none => pl.atomAddr id }

@[expose] def noAliasedTarget (aliasFn : AtomId → Option AtomId) : TargetRef → Bool
  | .atom id _ => (aliasFn id).isNone
  | .sym _ _ => true

@[expose] def noAliasedRelocs (aliasFn : AtomId → Option AtomId) (rs : List RelocSite) : Bool :=
  rs.all fun r => noAliasedTarget aliasFn r.target

private theorem rebindPl_atomAddr_of_isNone (aliasFn : AtomId → Option AtomId)
    (pl : LinkPlacement) (id : AtomId) (h : (aliasFn id).isNone = true) :
    (rebindPl aliasFn pl).atomAddr id = pl.atomAddr id := by
  unfold rebindPl
  cases hc : aliasFn id with
  | none => simp [hc]
  | some _ => simp [hc] at h

private theorem rebindPl_targetBase_of_noAlias (aliasFn : AtomId → Option AtomId)
    (pl : LinkPlacement) (t : TargetRef) (h : noAliasedTarget aliasFn t = true) :
    (rebindPl aliasFn pl).targetBase t = pl.targetBase t := by
  cases t with
  | sym _ _ => rfl
  | atom id off =>
    simp only [LinkPlacement.targetBase, rebindPl_atomAddr_of_isNone aliasFn pl id h]

private theorem rebindPl_resolveTarget_of_noAlias (aliasFn : AtomId → Option AtomId)
    (pl : LinkPlacement) (t : TargetRef) (a : Int) (h : noAliasedTarget aliasFn t = true) :
    (rebindPl aliasFn pl).resolveTarget t a = pl.resolveTarget t a := by
  simp [LinkPlacement.resolveTarget, rebindPl_targetBase_of_noAlias aliasFn pl t h]

private theorem rebindPl_isUndefWeakTarget (aliasFn : AtomId → Option AtomId)
    (pl : LinkPlacement) (t : TargetRef) :
    (rebindPl aliasFn pl).isUndefWeakTarget t = pl.isUndefWeakTarget t := by
  cases t with
  | atom _ _ => rfl
  | sym _ w => cases w <;> rfl

private theorem singleRelocRealizesWord_rebindPl {aliasFn : AtomId → Option AtomId}
    {atomId : AtomId} {pl : LinkPlacement} {pc : BitVec 64} {off : Nat}
    {w0 wElf : BitVec 32} {r : RelocSite}
    (hno : noAliasedTarget aliasFn r.target = true) :
    singleRelocRealizesWord atomId (rebindPl aliasFn pl) pc off w0 wElf r =
      singleRelocRealizesWord atomId pl pc off w0 wElf r := by
  unfold singleRelocRealizesWord
  rw [rebindPl_resolveTarget_of_noAlias aliasFn pl r.target r.addend hno,
      rebindPl_isUndefWeakTarget]
  rfl

private theorem codeAtomRealizesWords_rebindPl (aliasFn : AtomId → Option AtomId)
    (atom : CodeAtom) (pl : LinkPlacement) (base : BitVec 64)
    (hno : noAliasedRelocs aliasFn atom.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords atom (rebindPl aliasFn pl) base n off atomRest sliceRest =
        codeAtomRealizesWords atom pl base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hrel : relocSiteAt atom.relocs off with
    | none => rfl
    | some r =>
      obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
      exact singleRelocRealizesWord_rebindPl (List.all_eq_true.mp hno r hmem)
  | k' + 2, off, atomRest, sliceRest => by
    simp only [codeAtomRealizesWords]
    cases hadrp : relaxableAdrpAddAt atom off with
    | some p =>
      rcases p with ⟨rd, r1⟩
      obtain ⟨hr1, _⟩ := relaxableAdrpAddAt_some hadrp
      obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
      have hno1 := List.all_eq_true.mp hno r1 hmem
      simp only [rebindPl_resolveTarget_of_noAlias aliasFn pl r1.target r1.addend hno1,
        codeAtomRealizesWords_rebindPl aliasFn atom pl base hno k' (off + 8)]
    | none =>
      cases hgot : relaxableGotPairAt atom off with
      | some p =>
        rcases p with ⟨rd, r1⟩
        obtain ⟨hr1, _⟩ := relaxableGotPairAt_some hgot
        obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
        have hno1 := List.all_eq_true.mp hno r1 hmem
        simp only [rebindPl_targetBase_of_noAlias aliasFn pl r1.target hno1,
          codeAtomRealizesWords_rebindPl aliasFn atom pl base hno k' (off + 8)]
        rfl
      | none =>
        cases htls : relaxableTlsIePairAt atom off with
        | some p =>
          rcases p with ⟨rd, r1⟩
          obtain ⟨hr1, _⟩ := relaxableTlsIePairAt_some htls
          obtain ⟨hmem, _⟩ := relocSiteAt_some hr1
          have hno1 := List.all_eq_true.mp hno r1 hmem
          simp only [rebindPl_targetBase_of_noAlias aliasFn pl r1.target hno1,
            codeAtomRealizesWords_rebindPl aliasFn atom pl base hno k' (off + 8)]
          rfl
        | none =>
          dsimp only
          have hword :
              (match relocSiteAt atom.relocs off with
                | none => (word32OfBytesLE sliceRest 0 == word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id (rebindPl aliasFn pl)
                      (base + BitVec.ofNat 64 off) off
                      (word32OfBytesLE atomRest 0) (word32OfBytesLE sliceRest 0) r) =
              (match relocSiteAt atom.relocs off with
                | none => (word32OfBytesLE sliceRest 0 == word32OfBytesLE atomRest 0)
                | some r =>
                    singleRelocRealizesWord atom.id pl
                      (base + BitVec.ofNat 64 off) off
                      (word32OfBytesLE atomRest 0) (word32OfBytesLE sliceRest 0) r) := by
            cases hrel : relocSiteAt atom.relocs off with
            | none => rfl
            | some r =>
              obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
              exact singleRelocRealizesWord_rebindPl (List.all_eq_true.mp hno r hmem)
          exact congr (congrArg (· && ·) hword)
            (codeAtomRealizesWords_rebindPl aliasFn atom pl base hno (k' + 1) (off + 4) _ _)
termination_by structural n => n

private theorem dataAtomRealizesBytes_rebindPl (aliasFn : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement) (base : BitVec 64)
    (hno : noAliasedRelocs aliasFn atom.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes atom (rebindPl aliasFn pl) base fuel off atomRest sliceRest =
        dataAtomRealizesBytes atom pl base fuel off atomRest sliceRest
  | 0, _, _, _ => rfl
  | fuel + 1, off, atomRest, sliceRest => by
    simp only [dataAtomRealizesBytes]
    split
    · rfl
    · cases hrel : relocSiteAt atom.relocs off with
      | none =>
        rw [dataAtomRealizesBytes_rebindPl aliasFn atom pl base hno fuel (off + 1)]
      | some r =>
        obtain ⟨hmem, _⟩ := relocSiteAt_some hrel
        have hno1 := List.all_eq_true.mp hno r hmem
        simp only [rebindPl_resolveTarget_of_noAlias aliasFn pl r.target r.addend hno1]
        cases r.kind <;>
          simp only [dataAtomRealizesBytes_rebindPl aliasFn atom pl base hno fuel]

theorem codeAtomLoaded_rebindPl (aliasFn : AtomId → Option AtomId)
    (atom : CodeAtom) (pl : LinkPlacement)
    (hself : (aliasFn atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasFn atom.relocs = true) :
    CodeAtomLoaded atom pl = CodeAtomLoaded atom (rebindPl aliasFn pl) := by
  unfold CodeAtomLoaded
  have hreal : ∀ slice, codeAtomRealizesSlice atom (rebindPl aliasFn pl) slice =
      codeAtomRealizesSlice atom pl slice := fun slice => by
    unfold codeAtomRealizesSlice
    simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself,
      codeAtomRealizesWords_rebindPl aliasFn atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself, hreal]

theorem roDataAtomLoaded_rebindPl (aliasFn : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasFn atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasFn atom.relocs = true) :
    RODataAtomLoaded atom pl = RODataAtomLoaded atom (rebindPl aliasFn pl) := by
  unfold RODataAtomLoaded
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindPl aliasFn pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself,
      dataAtomRealizesBytes_rebindPl aliasFn atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself, hreal]

theorem rwDataAtomInit_rebindPl (aliasFn : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasFn atom.id).isNone = true)
    (hrel : noAliasedRelocs aliasFn atom.relocs = true) :
    RWDataAtomInit atom pl = RWDataAtomInit atom (rebindPl aliasFn pl) := by
  unfold RWDataAtomInit
  have hreal : ∀ slice, dataAtomRealizesSlice atom (rebindPl aliasFn pl) slice =
      dataAtomRealizesSlice atom pl slice := fun slice => by
    unfold dataAtomRealizesSlice
    simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself,
      dataAtomRealizesBytes_rebindPl aliasFn atom pl (pl.atomAddr atom.id) hrel]
  simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself, hreal]

theorem bssDataAtomInit_rebindPl (aliasFn : AtomId → Option AtomId)
    (atom : ObjDataAtom) (pl : LinkPlacement)
    (hself : (aliasFn atom.id).isNone = true) :
    BssDataAtomInit atom pl = BssDataAtomInit atom (rebindPl aliasFn pl) := by
  unfold BssDataAtomInit
  simp only [rebindPl_atomAddr_of_isNone aliasFn pl atom.id hself]

theorem gotSlotFrozen_rebindPl (aliasFn : AtomId → Option AtomId)
    (pl : LinkPlacement) (tgt : TargetRef)
    (hno : noAliasedTarget aliasFn tgt = true) :
    GotSlotFrozen pl tgt = GotSlotFrozen (rebindPl aliasFn pl) tgt := by
  unfold GotSlotFrozen
  simp only [rebindPl_targetBase_of_noAlias aliasFn pl tgt hno]
  rfl

theorem congr_sepConj {a a' b b' : SepProp} (ha : a = a') (hb : b = b') :
    (a ∗ b) = (a' ∗ b') := by
  rw [ha, hb]

theorem dup_entails {ctx A B : SepProp} [SepPersistent ctx]
    (hA : ctx ⊢ A) (hB : ctx ⊢ B) : ctx ⊢ A ∗ B :=
  Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hA hB)

/-- Decidable check that two relocation sites resolve identically under `pl`. -/
@[expose] def dataRelocMatch (pl : LinkPlacement) (r2 r1 : RelocSite) : Bool :=
  (r2.offset == r1.offset) && (r2.kind == r1.kind) &&
  (pl.resolveTarget r2.target r2.addend == pl.resolveTarget r1.target r1.addend)

/-- Decidable check that `secondary` and `primary` realize identical `.rodata` bytes under `pl`. -/
@[expose] def dataAtomRelocsMatch (secondary primary : ObjDataAtom) (pl : LinkPlacement) : Bool :=
  (secondary.size == primary.size) && (secondary.bytes == primary.bytes) &&
  (pl.atomAddr secondary.id == pl.atomAddr primary.id) &&
  ((pl.atomAddr secondary.id).toNat % secondary.align.max 1 == 0) &&
  (secondary.relocs.length == primary.relocs.length) &&
  (secondary.relocs.zip primary.relocs).all fun p => dataRelocMatch pl p.1 p.2

private theorem relocSiteAt_match (pl : LinkPlacement) (off : Nat) :
    ∀ (rs2 rs1 : List RelocSite),
      rs2.length = rs1.length →
      ((rs2.zip rs1).all fun p => dataRelocMatch pl p.1 p.2) = true →
      match relocSiteAt rs2 off, relocSiteAt rs1 off with
      | none, none => True
      | some r2, some r1 =>
          r2.kind = r1.kind ∧
          pl.resolveTarget r2.target r2.addend = pl.resolveTarget r1.target r1.addend
      | _, _ => False
  | [], [], _, _ => by simp [relocSiteAt]
  | r2 :: t2, r1 :: t1, hlen, hall => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, dataRelocMatch,
      beq_iff_eq] at hall
    rcases hall with ⟨⟨⟨hoff, hkind⟩, hres⟩, htl⟩
    simp only [relocSiteAt, List.find?_cons, hoff]
    cases h : (r1.offset == off)
    · exact relocSiteAt_match pl off t2 t1 (by simpa using hlen) htl
    · exact ⟨hkind, hres⟩

private theorem dataAtomRealizesBytes_transfer {a2 a1 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size)
    (hlen : a2.relocs.length = a1.relocs.length)
    (hall : ((a2.relocs.zip a1.relocs).all fun p => dataRelocMatch pl p.1 p.2) = true) :
    ∀ (fuel off : Nat) (ar sr : List (BitVec 8)),
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz]
    split
    · rfl
    · have hm := relocSiteAt_match pl off a2.relocs a1.relocs hlen hall
      cases h2 : relocSiteAt a2.relocs off with
      | none =>
        cases h1 : relocSiteAt a1.relocs off with
        | none =>
          exact congrArg (_ && ·) (dataAtomRealizesBytes_transfer pl base hsz hlen hall fuel _ _ _)
        | some r1 => simp only [h2, h1] at hm
      | some r2 =>
        cases h1 : relocSiteAt a1.relocs off with
        | none => simp only [h2, h1] at hm
        | some r1 =>
          simp only [h2, h1] at hm
          rcases hm with ⟨hkind, hres⟩
          simp only [hkind, hres]
          cases r1.kind <;>
            simp only [dataAtomRealizesBytes_transfer pl base hsz hlen hall fuel]

/-- Transfer `RODataAtomLoaded` from `primary` to `secondary` when `dataAtomRelocsMatch` holds
(covers both zero-reloc `SHF_MERGE` atoms and relocated `.rodata` atoms). -/
theorem roDataAtomLoaded_transfer {secondary primary : ObjDataAtom} {pl : LinkPlacement}
    (hm : dataAtomRelocsMatch secondary primary pl = true) :
    RODataAtomLoaded primary pl ⊢ RODataAtomLoaded secondary pl := by
  simp only [dataAtomRelocsMatch, Bool.and_eq_true, beq_iff_eq] at hm
  rcases hm with ⟨⟨⟨⟨⟨hsz, hbs⟩, haddr⟩, hal⟩, hlen⟩, hall⟩
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice; apply pure_sepConj_elim_left; intro hreal
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, hsz, hbs]
    dsimp only at hreal ⊢
    rw [dataAtomRealizesBytes_transfer pl (pl.atomAddr primary.id) hsz hlen hall]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hreal ⊢
    exact ⟨⟨⟨hreal.1.1.1, haddr ▸ hal⟩, hreal.1.2⟩, hreal.2⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

end BugInjection.Proofs.Computational.SynSkipKey.CarveHelper
