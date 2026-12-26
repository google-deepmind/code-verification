/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64
public import VerifiedLibraries.Mallocng

/-!
# Generic Relocation-Remap & Twin-Atom Transfer Engine (`LibsignalBinary.Proofs.Cli.AutoCliTransfer`)

Provides a placement-remapping structure (`PlRemap`), computable twin-atom checkers
(`checkTwinCodeAtom`, `checkTwinDataAtom`), and kernel-checked `CodeAtomLoaded` /
`RODataAtomLoaded` / `GotSlotFrozen` / `MallocngIface` transfer theorems for all AArch64
relocation kinds (including relaxable `ADRP+ADD`, GOT, and TLS-IE pairs). Enables
byte-identical COMDAT / cross-crate monomorphizations in `LibsignalBinary.Proofs.Cli` to
transfer existing `AbiCallOk` contracts in a few lines with `std3` axioms only.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.AutoCliTransfer

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Entails
  codeAt ptsTo sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId TargetRef RelocSite CodeAtom ObjDataAtom LinkPlacement
  CodeAtomLoaded RODataAtomLoaded GotSlotFrozen
  codeAtomRealizesSlice codeAtomRealizesWords singleRelocRealizesWord
  dataAtomRealizesSlice dataAtomRealizesBytes
  relocSiteAt relaxableAdrpAddAt relaxableGotPairAt relaxableTlsIePairAt
)
open VerifiedLibraries.Mallocng (MallocngIface)

/-! ## 1. `PlRemap`: Placement Remapping & Target Compatibility -/

/-- Whether a `TargetRef` is a weak symbol reference. -/
@[expose] def targetRefIsWeakSym : TargetRef → Bool
  | .sym _ true => true
  | _ => false

/-- Finite relocation-remapping table mapping target (`aDst`) atom IDs and symbol names back to
source (`aSrc`) `TargetRef`s evaluated under the caller's `LinkPlacement`. -/
structure PlRemap where
  atoms : List (AtomId × TargetRef) := []
  syms  : List (String × TargetRef) := []
  deriving DecidableEq

/-- Translate a target `TargetRef` to its corresponding source `TargetRef` under `m`. -/
@[expose] def PlRemap.mapTarget (m : PlRemap) : TargetRef → TargetRef
  | .atom id secOff =>
    match m.atoms.lookup id with
    | some (.atom id' off') => .atom id' (off' + secOff)
    | some (.sym s' w') => if secOff == 0 then .sym s' w' else .atom id secOff
    | none => .atom id secOff
  | .sym s w =>
    match m.syms.lookup s with
    | some t => t
    | none => .sym s w

/-- Remap a `LinkPlacement` so that resolving `aDst`'s atoms, symbols, GOT slots, and veneers
evaluates to the corresponding addresses of `aSrc` under `pl`. -/
@[expose] def PlRemap.apply (m : PlRemap) (pl : LinkPlacement) : LinkPlacement where
  atomAddr id :=
    match m.atoms.lookup id with
    | some t => pl.targetBase t
    | none => pl.atomAddr id
  symAddr s :=
    match m.syms.lookup s with
    | some t => pl.targetBase t
    | none => pl.symAddr s
  undefWeak s :=
    match m.syms.lookup s with
    | some t => pl.isUndefWeakTarget t
    | none => pl.undefWeak s
  gotSlot t := pl.gotSlot (m.mapTarget t)
  veneerAt id off :=
    match m.atoms.lookup id with
    | some (.atom id' 0) => pl.veneerAt id' off
    | _ => pl.veneerAt id off

/-- Computable compatibility check guaranteeing that `tDst` under `m.apply pl` has identical
`targetBase`, `isUndefWeakTarget`, and `gotSlot` to `tSrc` under `pl`. -/
@[expose] def PlRemap.targetCompat (m : PlRemap) (tDst tSrc : TargetRef) : Bool :=
  match tDst with
  | .atom id secOff =>
    match m.atoms.lookup id with
    | none => tSrc == .atom id secOff
    | some (.atom id' off') => tSrc == .atom id' (off' + secOff)
    | some (.sym s' w') => secOff == 0 && !w' && tSrc == .sym s' false
  | .sym s w =>
    match m.syms.lookup s with
    | none => tSrc == .sym s w
    | some t' =>
      if w then tSrc == t'
      else !targetRefIsWeakSym tSrc && tSrc == t'

/-- Whether `aDst.id` maps cleanly to `aSrc.id` at section offset `0`. -/
@[expose] def PlRemap.idMapsTo (m : PlRemap) (dstId srcId : AtomId) : Bool :=
  match m.atoms.lookup dstId with
  | some (.atom id' 0) => id' == srcId
  | none => dstId == srcId
  | _ => false

theorem PlRemap.apply_atomAddr_of_lookup (m : PlRemap) (pl : LinkPlacement) (id : AtomId)
    {t : TargetRef} (h : m.atoms.lookup id = some t := by decide) :
    (m.apply pl).atomAddr id = pl.targetBase t := by
  simp [PlRemap.apply, h]

theorem PlRemap.apply_atomAddr_of_none (m : PlRemap) (pl : LinkPlacement) (id : AtomId)
    (h : m.atoms.lookup id = none := by decide) :
    (m.apply pl).atomAddr id = pl.atomAddr id := by
  simp [PlRemap.apply, h]

theorem PlRemap.apply_symAddr_of_lookup (m : PlRemap) (pl : LinkPlacement) (s : String)
    {t : TargetRef} (h : m.syms.lookup s = some t := by decide) :
    (m.apply pl).symAddr s = pl.targetBase t := by
  simp [PlRemap.apply, h]

theorem PlRemap.apply_symAddr_of_none (m : PlRemap) (pl : LinkPlacement) (s : String)
    (h : m.syms.lookup s = none := by decide) :
    (m.apply pl).symAddr s = pl.symAddr s := by
  simp [PlRemap.apply, h]

theorem PlRemap.apply_no_veneers (m : PlRemap) {pl : LinkPlacement}
    (h : ∀ id off, pl.veneerAt id off = none) :
    ∀ id off, (m.apply pl).veneerAt id off = none := by
  intro id off
  dsimp only [PlRemap.apply]
  cases hlu : m.atoms.lookup id with
  | none => exact h id off
  | some t =>
    cases t with
    | sym _ _ => exact h id off
    | atom id' off' =>
      cases off' with
      | zero => exact h id' off
      | succ _ => exact h id off

theorem PlRemap.apply_idMapsTo_addr {m : PlRemap} {pl : LinkPlacement} {dstId srcId : AtomId}
    (h : m.idMapsTo dstId srcId = true) :
    (m.apply pl).atomAddr dstId = pl.atomAddr srcId := by
  unfold PlRemap.idMapsTo at h
  dsimp only [PlRemap.apply]
  cases hlu : m.atoms.lookup dstId with
  | none =>
    rw [hlu] at h
    simp only [beq_iff_eq] at h
    rw [h]
  | some t =>
    rw [hlu] at h
    cases t with
    | sym _ _ => simp at h
    | atom id' off' =>
      cases off' with
      | zero =>
        simp only [beq_iff_eq] at h
        subst h
        simp [LinkPlacement.targetBase]
      | succ _ => simp at h

theorem PlRemap.apply_idMapsTo_veneer {m : PlRemap} {pl : LinkPlacement} {dstId srcId : AtomId}
    (h : m.idMapsTo dstId srcId = true) (off : Nat) :
    (m.apply pl).veneerAt dstId off = pl.veneerAt srcId off := by
  unfold PlRemap.idMapsTo at h
  dsimp only [PlRemap.apply]
  cases hlu : m.atoms.lookup dstId with
  | none =>
    rw [hlu] at h
    simp only [beq_iff_eq] at h
    rw [h]
  | some t =>
    rw [hlu] at h
    cases t with
    | sym _ _ => simp at h
    | atom id' off' =>
      cases off' with
      | zero =>
        simp only [beq_iff_eq] at h
        rw [h]; rfl
      | succ _ => simp at h

theorem PlRemap.targetCompat_targetBase {m : PlRemap} {pl : LinkPlacement} {tDst tSrc : TargetRef}
    (h : m.targetCompat tDst tSrc = true) :
    (m.apply pl).targetBase tDst = pl.targetBase tSrc := by
  cases tDst with
  | atom id secOff =>
    simp only [PlRemap.targetCompat] at h
    cases hlu : m.atoms.lookup id with
    | none =>
      rw [hlu] at h
      simp only [beq_iff_eq] at h
      rw [h]
      simp [LinkPlacement.targetBase, PlRemap.apply, hlu]
    | some t' =>
      rw [hlu] at h
      cases t' with
      | atom id' off' =>
        simp only [beq_iff_eq] at h
        rw [h]
        simp only [LinkPlacement.targetBase, PlRemap.apply, hlu]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      | sym s' w' =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
        rcases h with ⟨⟨hsec, _⟩, hsrc⟩
        subst hsec; subst hsrc
        simp [LinkPlacement.targetBase, PlRemap.apply, hlu]
  | sym s w =>
    simp only [PlRemap.targetCompat] at h
    cases hlu : m.syms.lookup s with
    | none =>
      rw [hlu] at h
      simp only [beq_iff_eq] at h
      rw [h]
      simp [LinkPlacement.targetBase, PlRemap.apply, hlu]
    | some t' =>
      rw [hlu] at h
      cases w with
      | true =>
        simp only [↓reduceIte, beq_iff_eq] at h
        rw [h]
        simp [LinkPlacement.targetBase, PlRemap.apply, hlu]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.2]
        simp [LinkPlacement.targetBase, PlRemap.apply, hlu]

theorem PlRemap.targetCompat_resolveTarget {m : PlRemap} {pl : LinkPlacement}
    {tDst tSrc : TargetRef} (addend : Int) (h : m.targetCompat tDst tSrc = true) :
    (m.apply pl).resolveTarget tDst addend = pl.resolveTarget tSrc addend := by
  unfold LinkPlacement.resolveTarget
  rw [m.targetCompat_targetBase h]

theorem PlRemap.targetCompat_isUndefWeak {m : PlRemap} {pl : LinkPlacement}
    {tDst tSrc : TargetRef} (h : m.targetCompat tDst tSrc = true) :
    (m.apply pl).isUndefWeakTarget tDst = pl.isUndefWeakTarget tSrc := by
  cases tDst with
  | atom id secOff =>
    simp only [PlRemap.targetCompat] at h
    cases hlu : m.atoms.lookup id with
    | none =>
      rw [hlu] at h
      simp only [beq_iff_eq] at h
      rw [h]; rfl
    | some t' =>
      rw [hlu] at h
      cases t' with
      | atom id' off' =>
        simp only [beq_iff_eq] at h
        rw [h]; rfl
      | sym s' w' =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
        rw [h.2]; rfl
  | sym s w =>
    simp only [PlRemap.targetCompat] at h
    cases hlu : m.syms.lookup s with
    | none =>
      rw [hlu] at h
      simp only [beq_iff_eq] at h
      rw [h]
      cases w <;> simp [LinkPlacement.isUndefWeakTarget, PlRemap.apply, hlu]
    | some t' =>
      rw [hlu] at h
      cases w with
      | true =>
        simp only [↓reduceIte, beq_iff_eq] at h
        rw [h]
        simp [LinkPlacement.isUndefWeakTarget, PlRemap.apply, hlu]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
        rcases h with ⟨hnw, hsrc⟩
        rw [hsrc] at hnw ⊢
        cases t' with
        | atom _ _ => rfl
        | sym _ w' =>
          cases w' with
          | false => rfl
          | true => simp [targetRefIsWeakSym] at hnw

theorem PlRemap.targetCompat_mapTarget {m : PlRemap} {tDst tSrc : TargetRef}
    (h : m.targetCompat tDst tSrc = true) :
    m.mapTarget tDst = tSrc := by
  cases tDst with
  | atom id secOff =>
    simp only [PlRemap.targetCompat] at h
    simp only [PlRemap.mapTarget]
    cases hlu : m.atoms.lookup id with
    | none =>
      rw [hlu] at h
      simp only [beq_iff_eq] at h
      exact h.symm
    | some t' =>
      rw [hlu] at h
      cases t' with
      | atom id' off' =>
        simp only [beq_iff_eq] at h
        exact h.symm
      | sym s' w' =>
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
        rcases h with ⟨⟨hsec, hw⟩, hsrc⟩
        subst hsec; subst hw; subst hsrc; rfl
  | sym s w =>
    simp only [PlRemap.targetCompat] at h
    simp only [PlRemap.mapTarget]
    cases hlu : m.syms.lookup s with
    | none =>
      rw [hlu] at h
      simp only [beq_iff_eq] at h
      exact h.symm
    | some t' =>
      rw [hlu] at h
      cases w with
      | true =>
        simp only [↓reduceIte, beq_iff_eq] at h
        exact h.symm
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
        exact h.2.symm

theorem PlRemap.targetCompat_gotSlot {m : PlRemap} {pl : LinkPlacement}
    {tDst tSrc : TargetRef} (h : m.targetCompat tDst tSrc = true) :
    (m.apply pl).gotSlot tDst = pl.gotSlot tSrc := by
  simp [PlRemap.apply, m.targetCompat_mapTarget h]

theorem gotSlotFrozen_of_remap {m : PlRemap} {pl : LinkPlacement} {tDst tSrc : TargetRef}
    (h : m.targetCompat tDst tSrc = true) :
    GotSlotFrozen pl tSrc ⊢ GotSlotFrozen (m.apply pl) tDst := by
  unfold GotSlotFrozen
  rw [m.targetCompat_gotSlot h, m.targetCompat_targetBase h]
  exact Entails.rfl

/-! ## 2. Generic `CodeAtomLoaded` Twin-Atom Transfer (All AArch64 Relocations) -/

/-- Compatibility of two optional relocation sites at the same offset. -/
@[expose] def PlRemap.relocOptCompat (m : PlRemap) (oSrc oDst : Option RelocSite) : Bool :=
  match oSrc, oDst with
  | none, none => true
  | some rSrc, some rDst =>
    rSrc.offset == rDst.offset &&
    rSrc.kind == rDst.kind &&
    rSrc.addend == rDst.addend &&
    m.targetCompat rDst.target rSrc.target
  | _, _ => false

/-- Structural word-by-word relocation compatibility check mirroring `codeAtomRealizesWords`. -/
@[expose] def checkTwinWords (m : PlRemap) (aSrc aDst : CodeAtom) : Nat → Nat → Bool
  | 0, _ => true
  | 1, off =>
    m.relocOptCompat (relocSiteAt aSrc.relocs off) (relocSiteAt aDst.relocs off)
  | k' + 2, off =>
    match relaxableAdrpAddAt aSrc off, relaxableAdrpAddAt aDst off with
    | some (rdS, rS), some (rdD, rD) =>
      rdS == rdD && rS.addend == rD.addend && m.targetCompat rD.target rS.target &&
      checkTwinWords m aSrc aDst k' (off + 8)
    | none, none =>
      match relaxableGotPairAt aSrc off, relaxableGotPairAt aDst off with
      | some (rdS, rS), some (rdD, rD) =>
        rdS == rdD && m.targetCompat rD.target rS.target &&
        checkTwinWords m aSrc aDst k' (off + 8)
      | none, none =>
        match relaxableTlsIePairAt aSrc off, relaxableTlsIePairAt aDst off with
        | some (_rdS, rS), some (_rdD, rD) =>
          m.targetCompat rD.target rS.target &&
          checkTwinWords m aSrc aDst k' (off + 8)
        | none, none =>
          m.relocOptCompat (relocSiteAt aSrc.relocs off) (relocSiteAt aDst.relocs off) &&
          checkTwinWords m aSrc aDst (k' + 1) (off + 4)
        | _, _ => false
      | _, _ => false
    | _, _ => false
termination_by structural n => n

/-- Computable certificate that `aSrc` under `pl` realizes `aDst` under `m.apply pl`. -/
@[expose] def checkTwinCodeAtom (m : PlRemap) (aSrc aDst : CodeAtom) : Bool :=
  aSrc.bytes == aDst.bytes &&
  aSrc.align == aDst.align &&
  m.idMapsTo aDst.id aSrc.id &&
  aDst.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ aDst.bytes.length)) &&
  checkTwinWords m aSrc aDst (aSrc.bytes.length / 4) 0

private theorem singleRelocRealizesWord_remap {m : PlRemap} {pl : LinkPlacement}
    {srcId dstId : AtomId} {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32}
    {rSrc rDst : RelocSite}
    (hid : m.idMapsTo dstId srcId = true)
    (hk : rSrc.kind = rDst.kind) (ha : rSrc.addend = rDst.addend)
    (ht : m.targetCompat rDst.target rSrc.target = true) :
    singleRelocRealizesWord dstId (m.apply pl) pc off w0 wElf rDst =
      singleRelocRealizesWord srcId pl pc off w0 wElf rSrc := by
  unfold singleRelocRealizesWord
  have hres := m.targetCompat_resolveTarget (pl := pl) rDst.addend ht
  have huw := m.targetCompat_isUndefWeak (pl := pl) ht
  have hgot := m.targetCompat_gotSlot (pl := pl) ht
  have hven := m.apply_idMapsTo_veneer (pl := pl) hid off
  rw [← hk]
  rw [← ha] at hres ⊢
  rw [hres, huw, hgot, hven]

private theorem checkTwinWords_realizes_eq (m : PlRemap) (aSrc aDst : CodeAtom) (pl : LinkPlacement)
    (hid : m.idMapsTo aDst.id aSrc.id = true) (base : BitVec 64) :
    ∀ (n off : Nat) (rRest sRest : List (BitVec 8)),
      checkTwinWords m aSrc aDst n off = true →
      codeAtomRealizesWords aDst (m.apply pl) base n off rRest sRest =
        codeAtomRealizesWords aSrc pl base n off rRest sRest
  | 0, _, _, _, _ => rfl
  | 1, off, rRest, sRest, hok => by
    simp only [checkTwinWords, PlRemap.relocOptCompat] at hok
    simp only [codeAtomRealizesWords]
    cases hs : relocSiteAt aSrc.relocs off <;> cases hd : relocSiteAt aDst.relocs off <;>
      simp only [hs, hd] at hok ⊢
    · contradiction
    · contradiction
    · rename_i rS rD
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      exact singleRelocRealizesWord_remap hid hok.1.1.2 hok.1.2 hok.2
  | k' + 2, off, rRest, sRest, hok => by
    simp only [checkTwinWords] at hok
    simp only [codeAtomRealizesWords]
    cases haS : relaxableAdrpAddAt aSrc off <;> cases haD : relaxableAdrpAddAt aDst off <;>
      simp only [haS, haD] at hok ⊢ <;> try contradiction
    · cases hgS : relaxableGotPairAt aSrc off <;> cases hgD : relaxableGotPairAt aDst off <;>
        simp only [hgS, hgD] at hok ⊢ <;> try contradiction
      · cases htS : relaxableTlsIePairAt aSrc off <;> cases htD : relaxableTlsIePairAt aDst off <;>
          simp only [htS, htD] at hok ⊢ <;> try contradiction
        · simp only [Bool.and_eq_true] at hok
          have ih := checkTwinWords_realizes_eq m aSrc aDst pl hid base (k' + 1) (off + 4)
            (rRest.drop 4) (sRest.drop 4) hok.2
          have h1 := hok.1
          simp only [PlRemap.relocOptCompat] at h1
          cases hs : relocSiteAt aSrc.relocs off <;> cases hd : relocSiteAt aDst.relocs off <;>
            simp only [hs, hd] at h1 ⊢ <;> try contradiction
          · rw [ih]
          · rename_i rS rD
            simp only [Bool.and_eq_true, beq_iff_eq] at h1
            rw [singleRelocRealizesWord_remap hid h1.1.1.2 h1.1.2 h1.2, ih]
        · rename_i pS pD
          rcases pS with ⟨rdS, rS⟩; rcases pD with ⟨rdD, rD⟩
          simp only [Bool.and_eq_true] at hok
          have ih := checkTwinWords_realizes_eq m aSrc aDst pl hid base k' (off + 8)
            (rRest.drop 8) (sRest.drop 8) hok.2
          rw [m.targetCompat_targetBase hok.1, m.targetCompat_gotSlot hok.1, ih]
      · rename_i pS pD
        rcases pS with ⟨rdS, rS⟩; rcases pD with ⟨rdD, rD⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        have ih := checkTwinWords_realizes_eq m aSrc aDst pl hid base k' (off + 8)
          (rRest.drop 8) (sRest.drop 8) hok.2
        rw [← hok.1.1, m.targetCompat_targetBase hok.1.2, m.targetCompat_gotSlot hok.1.2, ih]
    · rename_i pS pD
      rcases pS with ⟨rdS, rS⟩; rcases pD with ⟨rdD, rD⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      have ih := checkTwinWords_realizes_eq m aSrc aDst pl hid base k' (off + 8)
        (rRest.drop 8) (sRest.drop 8) hok.2
      rw [← hok.1.1.1, ← hok.1.1.2, m.targetCompat_resolveTarget rS.addend hok.1.2, ih]

/-- General twin-atom transfer: if `checkTwinCodeAtom m aSrc aDst = true`, then
`CodeAtomLoaded aSrc pl ⊢ CodeAtomLoaded aDst (m.apply pl)`. -/
theorem codeAtomLoaded_of_checkTwin {m : PlRemap} {aSrc aDst : CodeAtom} {pl : LinkPlacement}
    (hok : checkTwinCodeAtom m aSrc aDst = true) :
    CodeAtomLoaded aSrc pl ⊢ CodeAtomLoaded aDst (m.apply pl) := by
  unfold checkTwinCodeAtom at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨⟨⟨hbytes, halign⟩, hid⟩, hrelDst⟩, hwords⟩
  have haddr := m.apply_idMapsTo_addr (pl := pl) hid
  unfold CodeAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hrealSrc
  have hrealDst : codeAtomRealizesSlice aDst (m.apply pl) slice = true := by
    unfold codeAtomRealizesSlice at hrealSrc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrealSrc ⊢
    rcases hrealSrc with ⟨⟨⟨⟨⟨hm4, hsl⟩, hal⟩, hbnd⟩, _⟩, hwSrc⟩
    have hwDst := hwSrc
    rw [← checkTwinWords_realizes_eq m aSrc aDst pl hid (pl.atomAddr aSrc.id)
      (aSrc.bytes.length / 4) 0 aSrc.bytes slice hwords] at hwDst
    rw [← hbytes] at hrelDst
    rw [haddr, ← hbytes, ← halign]
    exact ⟨⟨⟨⟨⟨hm4, hsl⟩, hal⟩, hbnd⟩, hrelDst⟩, hwDst⟩
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hrealDst Entails.rfl)
    (sepExists_intro (fun s => ⌜codeAtomRealizesSlice aDst (m.apply pl) s = true⌝ ∗
      codeAt ((m.apply pl).atomAddr aDst.id) s) slice)

/-- Convenience wrapper transferring `ctx ⊢ CodeAtomLoaded aSrc pl` directly to
`ctx ⊢ CodeAtomLoaded aDst (m.apply pl)`. -/
theorem ctx_codeAtomLoaded_of_checkTwin {m : PlRemap} {aSrc aDst : CodeAtom}
    {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded aSrc pl) (hok : checkTwinCodeAtom m aSrc aDst = true) :
    ctx ⊢ CodeAtomLoaded aDst (m.apply pl) :=
  Entails.trans hctx (codeAtomLoaded_of_checkTwin hok)

/-! ## 3. Generic `RODataAtomLoaded` Twin-Atom Transfer (`.rodata` & Jump Tables) -/

/-- Structural byte/relocation compatibility check mirroring `dataAtomRealizesBytes`. -/
@[expose] def checkTwinDataBytes (m : PlRemap) (dSrc dDst : ObjDataAtom) : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, off =>
    if off ≥ dSrc.size then true
    else
      match relocSiteAt dSrc.relocs off, relocSiteAt dDst.relocs off with
      | none, none => checkTwinDataBytes m dSrc dDst fuel (off + 1)
      | some rS, some rD =>
        rS.kind == rD.kind && rS.addend == rD.addend && m.targetCompat rD.target rS.target &&
        match rS.kind with
        | .abs64 => checkTwinDataBytes m dSrc dDst fuel (off + 8)
        | .abs32 | .prel32 => checkTwinDataBytes m dSrc dDst fuel (off + 4)
        | _ => false
      | _, _ => false

/-- Computable certificate that `dSrc` under `pl` realizes `dDst` under `m.apply pl`. -/
@[expose] def checkTwinDataAtom (m : PlRemap) (dSrc dDst : ObjDataAtom) : Bool :=
  dSrc.size == dDst.size &&
  dSrc.align == dDst.align &&
  dSrc.bytes == dDst.bytes &&
  m.idMapsTo dDst.id dSrc.id &&
  ((dSrc.relocs.isEmpty && dDst.relocs.isEmpty) || checkTwinDataBytes m dSrc dDst dSrc.size 0)

private theorem relocSiteAt_nil (off : Nat) : relocSiteAt [] off = none := rfl

private theorem dataAtomRealizesBytes_noreloc_eq (dSrc dDst : ObjDataAtom) (pl pl' : LinkPlacement)
    (base : BitVec 64) (hsz : dSrc.size = dDst.size)
    (hrS : dSrc.relocs = []) (hrD : dDst.relocs = []) :
    ∀ (fuel off : Nat) (aRest sRest : List (BitVec 8)),
      dataAtomRealizesBytes dDst pl' base fuel off aRest sRest =
        dataAtomRealizesBytes dSrc pl base fuel off aRest sRest
  | 0, off, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, aRest, sRest => by
    unfold dataAtomRealizesBytes
    rw [← hsz]
    split
    · rfl
    · rw [hrS, hrD, relocSiteAt_nil]
      simp only [dataAtomRealizesBytes_noreloc_eq dSrc dDst pl pl' base hsz hrS hrD fuel (off + 1)]

private theorem checkTwinDataBytes_realizes_eq (m : PlRemap) (dSrc dDst : ObjDataAtom)
    (pl : LinkPlacement) (base : BitVec 64) (hsz : dSrc.size = dDst.size) :
    ∀ (fuel off : Nat) (aRest sRest : List (BitVec 8)),
      checkTwinDataBytes m dSrc dDst fuel off = true →
      dataAtomRealizesBytes dDst (m.apply pl) base fuel off aRest sRest =
        dataAtomRealizesBytes dSrc pl base fuel off aRest sRest
  | 0, off, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, off, aRest, sRest, hok => by
    unfold checkTwinDataBytes at hok
    unfold dataAtomRealizesBytes
    rw [← hsz]
    split
    · rfl
    · rename_i hlt
      simp only [hlt, ↓reduceIte] at hok
      cases hs : relocSiteAt dSrc.relocs off <;> cases hd : relocSiteAt dDst.relocs off <;>
        simp only [hs, hd] at hok ⊢ <;> try contradiction
      · rw [checkTwinDataBytes_realizes_eq m dSrc dDst pl base hsz fuel (off + 1) _ _ hok]
      · rename_i rS rD
        simp only [Bool.and_eq_true, beq_iff_eq] at hok
        rcases hok with ⟨⟨⟨hk, ha⟩, ht⟩, hrest⟩
        have hres := m.targetCompat_resolveTarget (pl := pl) rD.addend ht
        rw [← hk]
        rw [← ha] at hres ⊢
        rw [hres]
        cases hsk : rS.kind with
        | abs64 =>
          simp only [hsk] at hrest ⊢
          rw [checkTwinDataBytes_realizes_eq m dSrc dDst pl base hsz fuel (off + 8) _ _ hrest]
        | abs32 =>
          simp only [hsk] at hrest ⊢
          rw [checkTwinDataBytes_realizes_eq m dSrc dDst pl base hsz fuel (off + 4) _ _ hrest]
        | prel32 =>
          simp only [hsk] at hrest ⊢
          rw [checkTwinDataBytes_realizes_eq m dSrc dDst pl base hsz fuel (off + 4) _ _ hrest]
        | _ => simp only [hsk] at hrest; contradiction

/-- General `.rodata` twin-atom transfer: if `checkTwinDataAtom m dSrc dDst = true`, then
`RODataAtomLoaded dSrc pl ⊢ RODataAtomLoaded dDst (m.apply pl)`. -/
theorem roDataAtomLoaded_of_checkTwin {m : PlRemap} {dSrc dDst : ObjDataAtom} {pl : LinkPlacement}
    (hok : checkTwinDataAtom m dSrc dDst = true) :
    RODataAtomLoaded dSrc pl ⊢ RODataAtomLoaded dDst (m.apply pl) := by
  unfold checkTwinDataAtom at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
  rcases hok with ⟨⟨⟨⟨hsz, halign⟩, hbytes⟩, hid⟩, hrel⟩
  have haddr := m.apply_idMapsTo_addr (pl := pl) hid
  unfold RODataAtomLoaded
  apply sepExists_elim; intro slice
  apply pure_sepConj_elim_left; intro hrealSrc
  have hrealDst : dataAtomRealizesSlice dDst (m.apply pl) slice = true := by
    unfold dataAtomRealizesSlice at hrealSrc ⊢
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrealSrc ⊢
    rcases hrealSrc with ⟨⟨⟨hsl, hal⟩, hbnd⟩, hdSrc⟩
    rw [haddr, ← hsz, ← halign, ← hbytes]
    refine ⟨⟨⟨hsl, hal⟩, hbnd⟩, ?_⟩
    rcases hrel with ⟨hrS, hrD⟩ | hbytesOk
    · rw [dataAtomRealizesBytes_noreloc_eq dSrc dDst pl (m.apply pl) (pl.atomAddr dSrc.id)
        hsz hrS hrD dSrc.size 0 dSrc.bytes slice]
      exact hdSrc
    · rw [checkTwinDataBytes_realizes_eq m dSrc dDst pl (pl.atomAddr dSrc.id) hsz
        dSrc.size 0 dSrc.bytes slice hbytesOk]
      exact hdSrc
  rw [← haddr]
  exact Entails.trans (pure_sepConj_intro_left hrealDst Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice dDst (m.apply pl) s = true⌝ ∗
      ptsTo ((m.apply pl).atomAddr dDst.id) .discarded s) slice)

/-- Convenience wrapper transferring `ctx ⊢ RODataAtomLoaded dSrc pl` directly to
`ctx ⊢ RODataAtomLoaded dDst (m.apply pl)`. -/
theorem ctx_roDataAtomLoaded_of_checkTwin {m : PlRemap} {dSrc dDst : ObjDataAtom}
    {pl : LinkPlacement} {ctx : SepProp}
    (hctx : ctx ⊢ RODataAtomLoaded dSrc pl) (hok : checkTwinDataAtom m dSrc dDst = true) :
    ctx ⊢ RODataAtomLoaded dDst (m.apply pl) :=
  Entails.trans hctx (roDataAtomLoaded_of_checkTwin hok)

/-- Equality transfer for `.data` initializers (`RWDataAtomInit`): if `checkTwinDataAtom m d d = true`,
then `RWDataAtomInit d (m.apply pl) = RWDataAtomInit d pl`. -/
theorem rwDataAtomInit_eq_of_checkTwin {m : PlRemap} {d : ObjDataAtom} {pl : LinkPlacement}
    (hok : checkTwinDataAtom m d d = true) :
    AtomSep.RWDataAtomInit d (m.apply pl) = AtomSep.RWDataAtomInit d pl := by
  unfold checkTwinDataAtom at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at hok
  rcases hok with ⟨⟨⟨⟨_, _⟩, _⟩, hid⟩, hrel⟩
  have haddr := m.apply_idMapsTo_addr (pl := pl) hid
  unfold AtomSep.RWDataAtomInit
  congr 1; funext slice
  have hreal : dataAtomRealizesSlice d (m.apply pl) slice = dataAtomRealizesSlice d pl slice := by
    unfold dataAtomRealizesSlice; rw [haddr]; dsimp only
    rcases hrel with ⟨hr, _⟩ | hbytesOk
    · rw [dataAtomRealizesBytes_noreloc_eq d d pl (m.apply pl) (pl.atomAddr d.id) rfl hr hr d.size 0 d.bytes slice]
    · rw [checkTwinDataBytes_realizes_eq m d d pl (pl.atomAddr d.id) rfl d.size 0 d.bytes slice hbytesOk]
  rw [haddr, hreal]

/-! ## 4. `MallocngIface` Lifting Across `PlRemap` -/

/-- Decidable check that `m` does not override any of the 6 `MallocngIface` allocator symbols. -/
@[expose] def PlRemap.preservesMallocngSyms (m : PlRemap) : Bool :=
  (m.syms.lookup "malloc").isNone &&
  (m.syms.lookup "__libc_malloc_impl").isNone &&
  (m.syms.lookup "realloc").isNone &&
  (m.syms.lookup "__libc_realloc").isNone &&
  (m.syms.lookup "free").isNone &&
  (m.syms.lookup "__libc_free").isNone

/-- Lift a `MallocngIface onExit pl` to `MallocngIface onExit (m.apply pl)` whenever `m` leaves
the 6 allocator symbols unremapped. Term-mode so `.Heap`, `.Block`, `.Ctx`, and stack-need fields
remain definitionally equal to `mi`'s. -/
@[expose] def PlRemap.liftMallocng {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : PlRemap) (mi : MallocngIface onExit pl)
    (h : m.preservesMallocngSyms = true := by decide) :
    MallocngIface onExit (m.apply pl) :=
  { mi with
    malloc_ok := by
      rw [m.apply_symAddr_of_none pl "malloc"
        (by unfold PlRemap.preservesMallocngSyms at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.1.1.1.1)]
      exact mi.malloc_ok
    libc_malloc_impl_ok := by
      rw [m.apply_symAddr_of_none pl "__libc_malloc_impl"
        (by unfold PlRemap.preservesMallocngSyms at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.1.1.1.2)]
      exact mi.libc_malloc_impl_ok
    realloc_null_ok := by
      rw [m.apply_symAddr_of_none pl "realloc"
        (by unfold PlRemap.preservesMallocngSyms at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.1.1.2)]
      exact mi.realloc_null_ok
    libc_realloc_null_ok := by
      rw [m.apply_symAddr_of_none pl "__libc_realloc"
        (by unfold PlRemap.preservesMallocngSyms at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.1.2)]
      exact mi.libc_realloc_null_ok
    realloc_ok := by
      rw [m.apply_symAddr_of_none pl "realloc"
        (by unfold PlRemap.preservesMallocngSyms at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.1.1.2)]
      exact mi.realloc_ok
    libc_realloc_ok := by
      rw [m.apply_symAddr_of_none pl "__libc_realloc"
        (by unfold PlRemap.preservesMallocngSyms at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.1.2)]
      exact mi.libc_realloc_ok
    free_ok := by
      rw [m.apply_symAddr_of_none pl "free"
        (by unfold PlRemap.preservesMallocngSyms at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.1.2)]
      exact mi.free_ok
    libc_free_ok := by
      rw [m.apply_symAddr_of_none pl "__libc_free"
        (by unfold PlRemap.preservesMallocngSyms at h; simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h; exact h.2)]
      exact mi.libc_free_ok }

/-! ## 5. Direct `AbiCallOk` Transfer Entry-Point Helper -/

/-- Rewrite the entry address of an `AbiCallOk` proof from `(m.apply pl).atomAddr aDst.id`
back to `pl.atomAddr aSrc.id` using `m.idMapsTo aDst.id aSrc.id = true`. -/
theorem abiCallOk_of_twin_entry {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} {spec : AbiSpec} {m : PlRemap} {aSrc aDst : CodeAtom}
    (hid : m.idMapsTo aDst.id aSrc.id = true := by decide)
    (hok : AbiCallOk onExit ((m.apply pl).atomAddr aDst.id) ctx spec) :
    AbiCallOk onExit (pl.atomAddr aSrc.id) ctx spec := by
  rwa [m.apply_idMapsTo_addr hid] at hok

end LibsignalBinary.Proofs.Cli.AutoCliTransfer
