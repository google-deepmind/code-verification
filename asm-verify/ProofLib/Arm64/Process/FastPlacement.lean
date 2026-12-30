/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.Process.FastElf
public import ProofLib.Core.Process.FastPlacementCore
public meta import ProofLib.Core.Process.FastPlacementCore

/-!
# Linear-Time AArch64 Placement Congruence & `fast_pl` Tactic (`ProofLib.Process.FastPlacement`)

- **Layer / Role**: Untrusted AArch64 static-linking proof infrastructure (`ProofLib.Process`, 0 TCB).
- **Purpose & Key Exports**:
  1. Re-exports the ISA-agnostic congruence lemmas, `O(L)` MetaM string proof builders, and
     `fast_pl` tactic from `ProofLib.Process.FastPlacementCore`.
  2. Specializes scalar, `.bss`, and `DataRelocsSim` congruence wrappers to AArch64 (`EM_AARCH64`,
     `arm64RelocArch`).
  3. Provides AArch64 code-atom relocation simulation (`CodeRelocsSim`, `CodeRelocsSimAdj`,
     `codeRelocsSim_of_adj`, `fastCodeAtomRealizesSlice_of_sim{,_adj}`,
     `fastCheckCodeAtomWithLoads_of_sim{,_adj}`, `fastCheckPhdrSliceCodeAtom_of_sim{,_adj}`) covering
     direct branches, GOT/TLS-IE relocations, and relaxable 2-instruction pairs.
-/

set_option autoImplicit false

namespace AtomSep.ObjLink

public section

/-! ## 1. AArch64 Scalar, `.bss`, & Data-Atom Congruence Specializations -/

theorem fastPhdrMapsWithLoads_of_addr {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {vaddr v : BitVec 64} {len wantFlags forbidFlags : Nat}
    (haddr : vaddr = v)
    (h : fastPhdrMapsWithLoads loads fileOff v len wantFlags forbidFlags = true) :
    phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true :=
  fastPhdrMapsWithLoadsFor_of_addr hv haddr h

theorem fastPhdrMapsFileSlice_of_addr {hdrBytes : List (BitVec 8)}
    {ePhnum fileOff : Nat} {vaddr v : BitVec 64} {len wantFlags forbidFlags : Nat}
    (haddr : vaddr = v)
    (h : fastPhdrMapsFileSlice hdrBytes ePhnum fileOff v len wantFlags forbidFlags = true) :
    phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true :=
  fastPhdrMapsFileSliceFor_of_addr haddr h

theorem fastCheckBssAtomWithLoads_of_addr {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {atom : ObjDataAtom} {pl : LinkPlacement} {base : BitVec 64}
    (hbase : pl.atomAddr atom.id = base)
    (h : fastCheckBssAtomWithLoads loads { atom with id := ⟨"", 0⟩ }
          { atomAddr := fun _ => base } = true) :
    checkPhdrBssDataAtom hdrBytes atom pl = true :=
  fastCheckBssAtomWithLoadsFor_of_addr (arch := arm64RelocArch) hv hbase h

theorem fastCheckPhdrBssDataAtom_of_addr {hdrBytes : List (BitVec 8)}
    {atom : ObjDataAtom} {pl : LinkPlacement} {base : BitVec 64}
    (hbase : pl.atomAddr atom.id = base)
    (h : fastCheckPhdrBssDataAtom hdrBytes { atom with id := ⟨"", 0⟩ }
          { atomAddr := fun _ => base } = true) :
    checkPhdrBssDataAtom hdrBytes atom pl = true :=
  fastCheckPhdrBssDataAtomFor_of_addr (arch := arm64RelocArch) hbase h

/-- Pointwise relocation-equivalence between `rs₁` under `pl₁` and `rs₂` under `pl₂` for AArch64
    data atoms. -/
abbrev DataRelocsSim (pl₁ pl₂ : LinkPlacement) : List RelocSite → List RelocSite → Prop :=
  DataRelocsSimFor arm64RelocArch pl₁ pl₂

theorem dataAtomRealizesSlice_congr {atom : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : DataRelocsSim pl₁ pl₂ atom.relocs rs₂) :
    dataAtomRealizesSlice atom pl₁ slice =
      dataAtomRealizesSlice { atom with id := id₂, relocs := rs₂ } pl₂ slice := by
  rw [dataAtomRealizesSlice_eq_for, dataAtomRealizesSlice_eq_for]
  exact dataAtomRealizesSliceFor_congr (arch := arm64RelocArch) hbase hrel

theorem fastDataAtomRealizesSlice_of_sim {atom : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : DataRelocsSim pl₁ pl₂ atom.relocs rs₂)
    (h : fastDataAtomRealizesSlice { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    dataAtomRealizesSlice atom pl₁ slice = true := by
  rw [dataAtomRealizesSlice_eq_for]
  exact fastDataAtomRealizesSliceFor_of_sim (arch := arm64RelocArch) hbase hrel h

theorem fastCheckRODataAtomWithLoads_of_sim {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : DataRelocsSim pl₁ pl₂ atom.relocs rs₂)
    (h : fastCheckRODataAtomWithLoads loads fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceRODataAtom hdrBytes fileOff atom pl₁ slice = true :=
  fastCheckRODataAtomWithLoadsFor_of_sim (arch := arm64RelocArch) hv hbase hrel h

theorem fastCheckPhdrSliceRODataAtom_of_sim {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : DataRelocsSim pl₁ pl₂ atom.relocs rs₂)
    (h : fastCheckPhdrSliceRODataAtom hdrBytes fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceRODataAtom hdrBytes fileOff atom pl₁ slice = true :=
  fastCheckPhdrSliceRODataAtomFor_of_sim (arch := arm64RelocArch) hbase hrel h

/-! ## 3. Code-Atom Relocation Simulation & Congruence -/

/-- Whether `k` is a direct 26-bit branch/call relocation (`call26` or `jump26`). -/
@[expose] def isBranch26Kind : Arm64.Obj.RelocKind → Bool
  | .call26 | .jump26 => true
  | _ => false

/-- Whether `k` consults `pl.gotSlot`. -/
@[expose] def isGotRelocKind : Arm64.Obj.RelocKind → Bool
  | .adrGotPage | .ld64GotLo12Nc | .tlsieAdrGottprelPage21 | .tlsieLd64GottprelLo12Nc => true
  | _ => false

/-- Whether `k` can start a relaxable 2-instruction sequence (`ADRP+ADD`, GOT, or TLS IE). -/
@[expose] def isRelaxPairHeadKind : Arm64.Obj.RelocKind → Bool
  | .adrpHi21 | .adrGotPage | .tlsieAdrGottprelPage21 => true
  | _ => false

/-- Target-equality agreement with the immediately following relocation at `r.offset + 4`,
    required only for relaxable 2-instruction pair heads. -/
@[expose] def relaxNextTargetEq (all₁ all₂ : List RelocSite) (r₁ r₂ : RelocSite) : Prop :=
  match isRelaxPairHeadKind r₁.kind, relocSiteAt all₁ (r₁.offset + 4), relocSiteAt all₂ (r₂.offset + 4) with
  | true, some r₁', some r₂' => (r₁.target == r₁'.target) = (r₂.target == r₂'.target)
  | _, _, _ => True

/-- Pointwise relocation-equivalence for code atoms: every relocation site agrees in offset, kind,
    addend, and placement outputs, and every relaxable 2-instruction pair head agrees in target
    equality with its `+4` partner. -/
@[expose] def CodeRelocsSim (id₁ : AtomId) (pl₁ : LinkPlacement)
    (id₂ : AtomId) (pl₂ : LinkPlacement) (all₁ all₂ : List RelocSite) :
    List RelocSite → List RelocSite → Prop
  | [], [] => True
  | r₁ :: rs₁, r₂ :: rs₂ =>
    r₁.offset = r₂.offset ∧
    r₁.kind = r₂.kind ∧
    r₁.addend = r₂.addend ∧
    pl₁.targetBase r₁.target = pl₂.targetBase r₂.target ∧
    (match isBranch26Kind r₁.kind with
     | true => pl₁.isUndefWeakTarget r₁.target = pl₂.isUndefWeakTarget r₂.target
     | false => True) ∧
    (match isGotRelocKind r₁.kind with
     | true => pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target
     | false => True) ∧
    (match isBranch26Kind r₁.kind with
     | true => pl₁.veneerAt id₁ r₁.offset = pl₂.veneerAt id₂ r₂.offset
     | false => True) ∧
    relaxNextTargetEq all₁ all₂ r₁ r₂ ∧
    CodeRelocsSim id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂
  | _, _ => False

private structure CodeRelocSiteMatch (id₁ : AtomId) (pl₁ : LinkPlacement)
    (id₂ : AtomId) (pl₂ : LinkPlacement) (all₁ all₂ : List RelocSite)
    (r₁ r₂ : RelocSite) : Prop where
  offset_eq : r₁.offset = r₂.offset
  kind_eq : r₁.kind = r₂.kind
  addend_eq : r₁.addend = r₂.addend
  targetBase_eq : pl₁.targetBase r₁.target = pl₂.targetBase r₂.target
  undefWeak_eq : isBranch26Kind r₁.kind = true →
    pl₁.isUndefWeakTarget r₁.target = pl₂.isUndefWeakTarget r₂.target
  gotSlot_eq : isGotRelocKind r₁.kind = true →
    pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target
  veneer_eq : isBranch26Kind r₁.kind = true →
    pl₁.veneerAt id₁ r₁.offset = pl₂.veneerAt id₂ r₂.offset
  relaxNext_eq : relaxNextTargetEq all₁ all₂ r₁ r₂

private theorem relocSiteAt_codeRelocsSim {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} {all₁ all₂ : List RelocSite} (off : Nat) :
    ∀ {rs₁ rs₂ : List RelocSite}, CodeRelocsSim id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂ →
      match relocSiteAt rs₁ off, relocSiteAt rs₂ off with
      | none, none => True
      | some r₁, some r₂ =>
        r₁.offset = off ∧ CodeRelocSiteMatch id₁ pl₁ id₂ pl₂ all₁ all₂ r₁ r₂
      | _, _ => False
  | [], [], _ => trivial
  | r₁ :: rs₁, r₂ :: rs₂,
      ⟨hoff, hkind, hadd, htgt, hwk, hgot, hven, hnext, hrest⟩ => by
    unfold relocSiteAt
    simp only [List.find?_cons, hoff]
    cases hbeq : (r₂.offset == off)
    · exact relocSiteAt_codeRelocsSim off hrest
    · have ho : r₁.offset = off := hoff.trans (beq_iff_eq.mp hbeq)
      refine ⟨ho, ⟨hoff, hkind, hadd, htgt, ?_, ?_, ?_, hnext⟩⟩
      · intro hk; rw [hk] at hwk; exact hwk
      · intro hk; rw [hk] at hgot; exact hgot
      · intro hk; rw [hk] at hven; exact hven

private theorem singleRelocRealizesWord_of_match {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} {all₁ all₂ : List RelocSite}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32} {r₁ r₂ : RelocSite}
    (ho : r₁.offset = off)
    (hm : CodeRelocSiteMatch id₁ pl₁ id₂ pl₂ all₁ all₂ r₁ r₂) :
    singleRelocRealizesWord id₁ pl₁ pc off w0 wElf r₁ =
      singleRelocRealizesWord id₂ pl₂ pc off w0 wElf r₂ := by
  unfold singleRelocRealizesWord
  have hres : pl₁.resolveTarget r₁.target r₁.addend = pl₂.resolveTarget r₂.target r₂.addend := by
    unfold LinkPlacement.resolveTarget
    rw [hm.targetBase_eq, hm.addend_eq]
  rw [hres]
  cases hk1 : r₁.kind with
  | call26 =>
    have hk2 : r₂.kind = .call26 := hm.kind_eq.symm.trans hk1
    have hwk := hm.undefWeak_eq (by simp [isBranch26Kind, hk1])
    have hven := hm.veneer_eq (by simp [isBranch26Kind, hk1])
    rw [ho] at hven
    rw [← hm.offset_eq, ho] at hven
    simp only [hk2, hwk, hven]
  | jump26 =>
    have hk2 : r₂.kind = .jump26 := hm.kind_eq.symm.trans hk1
    have hwk := hm.undefWeak_eq (by simp [isBranch26Kind, hk1])
    have hven := hm.veneer_eq (by simp [isBranch26Kind, hk1])
    rw [ho] at hven
    rw [← hm.offset_eq, ho] at hven
    simp only [hk2, hwk, hven]
  | adrGotPage =>
    have hk2 : r₂.kind = .adrGotPage := hm.kind_eq.symm.trans hk1
    have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
    simp only [hk2, hgot]
  | ld64GotLo12Nc =>
    have hk2 : r₂.kind = .ld64GotLo12Nc := hm.kind_eq.symm.trans hk1
    have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
    simp only [hk2, hgot]
  | tlsieAdrGottprelPage21 =>
    have hk2 : r₂.kind = .tlsieAdrGottprelPage21 := hm.kind_eq.symm.trans hk1
    have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
    simp only [hk2, hgot]
  | tlsieLd64GottprelLo12Nc =>
    have hk2 : r₂.kind = .tlsieLd64GottprelLo12Nc := hm.kind_eq.symm.trans hk1
    have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
    simp only [hk2, hgot]
  | _ =>
    rw [← hm.kind_eq, hk1]

private theorem relaxableAdrpAddAt_congr {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} (off : Nat)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂) :
    match relaxableAdrpAddAt atom off,
          relaxableAdrpAddAt { atom with id := id₂, relocs := rs₂ } off with
    | none, none => True
    | some (rd₁, r₁), some (rd₂, r₂) =>
      rd₁ = rd₂ ∧ CodeRelocSiteMatch atom.id pl₁ id₂ pl₂ atom.relocs rs₂ r₁ r₂
    | _, _ => False := by
  unfold relaxableAdrpAddAt
  dsimp only
  have hs1 := relocSiteAt_codeRelocsSim off hrel
  cases h1 : relocSiteAt atom.relocs off with
  | none =>
    cases h2 : relocSiteAt rs₂ off with
    | none => trivial
    | some _ => rw [h1, h2] at hs1; exact False.elim hs1
  | some r₁ =>
    cases h2 : relocSiteAt rs₂ off with
    | none => rw [h1, h2] at hs1; exact False.elim hs1
    | some r₂ =>
      rw [h1, h2] at hs1
      rcases hs1 with ⟨ho1, hm1⟩
      dsimp only
      rw [hm1.kind_eq]
      by_cases hk : r₂.kind != .adrpHi21
      · simp only [hk, ↓reduceIte]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have hk1 : r₁.kind = .adrpHi21 := by
          rw [hm1.kind_eq]; simpa using hk
        have hs2 := relocSiteAt_codeRelocsSim (off + 4) hrel
        cases h1' : relocSiteAt atom.relocs (off + 4) with
        | none =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => trivial
          | some _ => rw [h1', h2'] at hs2; exact False.elim hs2
        | some r₁' =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => rw [h1', h2'] at hs2; exact False.elim hs2
          | some r₂' =>
            rw [h1', h2'] at hs2
            rcases hs2 with ⟨_, hm2⟩
            have hteq : (r₁.target == r₁'.target) = (r₂.target == r₂'.target) := by
              have hn := hm1.relaxNext_eq
              unfold relaxNextTargetEq at hn
              rw [hk1, ho1, ← hm1.offset_eq, ho1] at hn
              simp only [isRelaxPairHeadKind, h1', h2'] at hn
              exact hn
            dsimp only
            simp only [hm2.kind_eq, hteq, hm1.addend_eq, hm2.addend_eq]
            cases hcond : (r₂'.kind == .addLo12 && r₂.target == r₂'.target && r₂.addend == r₂'.addend &&
                isAdrpWord (Arm64.word32OfBytesLE atom.bytes off) &&
                isAdrpWord (0x90000000#32 ||| Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) &&
                isAddImm64Word (Arm64.word32OfBytesLE atom.bytes (off + 4)) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE atom.bytes (off + 4) >>> 5) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) != 0x1f#32)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · exact ⟨rfl, hm1⟩

private theorem relaxableGotPairAt_congr {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} (off : Nat)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂) :
    match relaxableGotPairAt atom off,
          relaxableGotPairAt { atom with id := id₂, relocs := rs₂ } off with
    | none, none => True
    | some (rd₁, r₁), some (rd₂, r₂) =>
      rd₁ = rd₂ ∧ r₁.kind = .adrGotPage ∧
        CodeRelocSiteMatch atom.id pl₁ id₂ pl₂ atom.relocs rs₂ r₁ r₂
    | _, _ => False := by
  unfold relaxableGotPairAt
  dsimp only
  have hs1 := relocSiteAt_codeRelocsSim off hrel
  cases h1 : relocSiteAt atom.relocs off with
  | none =>
    cases h2 : relocSiteAt rs₂ off with
    | none => trivial
    | some _ => rw [h1, h2] at hs1; exact False.elim hs1
  | some r₁ =>
    cases h2 : relocSiteAt rs₂ off with
    | none => rw [h1, h2] at hs1; exact False.elim hs1
    | some r₂ =>
      rw [h1, h2] at hs1
      rcases hs1 with ⟨ho1, hm1⟩
      dsimp only
      rw [hm1.kind_eq, hm1.addend_eq]
      by_cases hk : (r₂.kind != .adrGotPage || r₂.addend != 0)
      · simp only [hk, ↓reduceIte]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have hk1 : r₁.kind = .adrGotPage := by
          rw [hm1.kind_eq]; simp at hk; exact hk.1
        have hs2 := relocSiteAt_codeRelocsSim (off + 4) hrel
        cases h1' : relocSiteAt atom.relocs (off + 4) with
        | none =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => trivial
          | some _ => rw [h1', h2'] at hs2; exact False.elim hs2
        | some r₁' =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => rw [h1', h2'] at hs2; exact False.elim hs2
          | some r₂' =>
            rw [h1', h2'] at hs2
            rcases hs2 with ⟨_, hm2⟩
            have hteq : (r₁.target == r₁'.target) = (r₂.target == r₂'.target) := by
              have hn := hm1.relaxNext_eq
              unfold relaxNextTargetEq at hn
              rw [hk1, ho1, ← hm1.offset_eq, ho1] at hn
              simp only [isRelaxPairHeadKind, h1', h2'] at hn
              exact hn
            dsimp only
            simp only [hm2.kind_eq, hteq, hm2.addend_eq]
            cases hcond : (r₂'.kind == .ld64GotLo12Nc && r₂.target == r₂'.target && r₂'.addend == 0 &&
                isAdrpWord (Arm64.word32OfBytesLE atom.bytes off) &&
                Arm64.Obj.isLdr64UnsignedWord (Arm64.word32OfBytesLE atom.bytes (off + 4)) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE atom.bytes (off + 4) >>> 5) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) != 0x1f#32)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · exact ⟨rfl, hk1, hm1⟩

private theorem relaxableTlsIePairAt_congr {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} (off : Nat)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂) :
    match relaxableTlsIePairAt atom off,
          relaxableTlsIePairAt { atom with id := id₂, relocs := rs₂ } off with
    | none, none => True
    | some (rd₁, r₁), some (rd₂, r₂) =>
      rd₁ = rd₂ ∧ r₁.kind = .tlsieAdrGottprelPage21 ∧
        CodeRelocSiteMatch atom.id pl₁ id₂ pl₂ atom.relocs rs₂ r₁ r₂
    | _, _ => False := by
  unfold relaxableTlsIePairAt
  dsimp only
  have hs1 := relocSiteAt_codeRelocsSim off hrel
  cases h1 : relocSiteAt atom.relocs off with
  | none =>
    cases h2 : relocSiteAt rs₂ off with
    | none => trivial
    | some _ => rw [h1, h2] at hs1; exact False.elim hs1
  | some r₁ =>
    cases h2 : relocSiteAt rs₂ off with
    | none => rw [h1, h2] at hs1; exact False.elim hs1
    | some r₂ =>
      rw [h1, h2] at hs1
      rcases hs1 with ⟨ho1, hm1⟩
      dsimp only
      rw [hm1.kind_eq, hm1.addend_eq]
      by_cases hk : (r₂.kind != .tlsieAdrGottprelPage21 || r₂.addend != 0)
      · simp only [hk, ↓reduceIte]
      · simp only [hk, Bool.false_eq_true, ↓reduceIte]
        have hk1 : r₁.kind = .tlsieAdrGottprelPage21 := by
          rw [hm1.kind_eq]; simp at hk; exact hk.1
        have hs2 := relocSiteAt_codeRelocsSim (off + 4) hrel
        cases h1' : relocSiteAt atom.relocs (off + 4) with
        | none =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => trivial
          | some _ => rw [h1', h2'] at hs2; exact False.elim hs2
        | some r₁' =>
          cases h2' : relocSiteAt rs₂ (off + 4) with
          | none => rw [h1', h2'] at hs2; exact False.elim hs2
          | some r₂' =>
            rw [h1', h2'] at hs2
            rcases hs2 with ⟨_, hm2⟩
            have hteq : (r₁.target == r₁'.target) = (r₂.target == r₂'.target) := by
              have hn := hm1.relaxNext_eq
              unfold relaxNextTargetEq at hn
              rw [hk1, ho1, ← hm1.offset_eq, ho1] at hn
              simp only [isRelaxPairHeadKind, h1', h2'] at hn
              exact hn
            dsimp only
            simp only [hm2.kind_eq, hteq, hm2.addend_eq]
            cases hcond : (r₂'.kind == .tlsieLd64GottprelLo12Nc && r₂.target == r₂'.target && r₂'.addend == 0 &&
                isAdrpWord (Arm64.word32OfBytesLE atom.bytes off) &&
                Arm64.Obj.isLdr64UnsignedWord (Arm64.word32OfBytesLE atom.bytes (off + 4)) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  (Arm64.word32OfBytesLE atom.bytes (off + 4) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) ==
                  ((Arm64.word32OfBytesLE atom.bytes (off + 4) >>> 5) &&& 0x1f#32) &&
                (Arm64.word32OfBytesLE atom.bytes off &&& 0x1f#32) != 0x1f#32)
            · simp only [Bool.false_eq_true, ↓reduceIte]
            · exact ⟨rfl, hk1, hm1⟩

private theorem codeAtomRealizesWords_congr {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {base : BitVec 64}
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂) :
    ∀ (n off : Nat) (ar sr : List (BitVec 8)),
      codeAtomRealizesWords atom pl₁ base n off ar sr =
        codeAtomRealizesWords { atom with id := id₂, relocs := rs₂ } pl₂ base n off ar sr
  | 0, _, _, _ => rfl
  | 1, off, ar, sr => by
    unfold codeAtomRealizesWords
    dsimp only
    have hs := relocSiteAt_codeRelocsSim off hrel
    cases h1 : relocSiteAt atom.relocs off with
    | none =>
      cases h2 : relocSiteAt rs₂ off with
      | none => rfl
      | some _ => rw [h1, h2] at hs; exact False.elim hs
    | some _ =>
      cases h2 : relocSiteAt rs₂ off with
      | none => rw [h1, h2] at hs; exact False.elim hs
      | some _ => rw [h1, h2] at hs; exact singleRelocRealizesWord_of_match hs.1 hs.2
  | k' + 2, off, ar, sr => by
    unfold codeAtomRealizesWords
    dsimp only
    have ha := relaxableAdrpAddAt_congr off hrel
    cases ha1 : relaxableAdrpAddAt atom off with
    | none =>
      cases ha2 : relaxableAdrpAddAt { atom with id := id₂, relocs := rs₂ } off with
      | none =>
        have hg := relaxableGotPairAt_congr off hrel
        cases hg1 : relaxableGotPairAt atom off with
        | none =>
          cases hg2 : relaxableGotPairAt { atom with id := id₂, relocs := rs₂ } off with
          | none =>
            have ht := relaxableTlsIePairAt_congr off hrel
            cases ht1 : relaxableTlsIePairAt atom off with
            | none =>
              cases ht2 : relaxableTlsIePairAt { atom with id := id₂, relocs := rs₂ } off with
              | none =>
                have hs := relocSiteAt_codeRelocsSim off hrel
                have hword :
                    (match relocSiteAt atom.relocs off with
                     | none => Arm64.word32OfBytesLE sr 0 == Arm64.word32OfBytesLE ar 0
                     | some r => singleRelocRealizesWord atom.id pl₁
                         (base + BitVec.ofNat 64 off) off
                         (Arm64.word32OfBytesLE ar 0) (Arm64.word32OfBytesLE sr 0) r) =
                    (match relocSiteAt rs₂ off with
                     | none => Arm64.word32OfBytesLE sr 0 == Arm64.word32OfBytesLE ar 0
                     | some r => singleRelocRealizesWord id₂ pl₂
                         (base + BitVec.ofNat 64 off) off
                         (Arm64.word32OfBytesLE ar 0) (Arm64.word32OfBytesLE sr 0) r) := by
                  cases h1 : relocSiteAt atom.relocs off with
                  | none =>
                    cases h2 : relocSiteAt rs₂ off with
                    | none => rfl
                    | some _ => rw [h1, h2] at hs; exact False.elim hs
                  | some _ =>
                    cases h2 : relocSiteAt rs₂ off with
                    | none => rw [h1, h2] at hs; exact False.elim hs
                    | some _ => rw [h1, h2] at hs; exact singleRelocRealizesWord_of_match hs.1 hs.2
                dsimp only
                congr 1
                exact codeAtomRealizesWords_congr (id₂ := id₂) hrel (k' + 1) (off + 4) (ar.drop 4) (sr.drop 4)
              | some _ => rw [ht1, ht2] at ht; exact False.elim ht
            | some p1 =>
              cases ht2 : relaxableTlsIePairAt { atom with id := id₂, relocs := rs₂ } off with
              | none => rw [ht1, ht2] at ht; exact False.elim ht
              | some p2 =>
                rcases p1 with ⟨rd1, r1⟩; rcases p2 with ⟨rd2, r2⟩
                rw [ht1, ht2] at ht
                rcases ht with ⟨_, hk1, hm⟩
                have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
                dsimp only
                rw [hm.targetBase_eq, hgot,
                  codeAtomRealizesWords_congr (id₂ := id₂) hrel k' (off + 8) (ar.drop 8) (sr.drop 8)]
          | some _ => rw [hg1, hg2] at hg; exact False.elim hg
        | some p1 =>
          cases hg2 : relaxableGotPairAt { atom with id := id₂, relocs := rs₂ } off with
          | none => rw [hg1, hg2] at hg; exact False.elim hg
          | some p2 =>
            rcases p1 with ⟨rd1, r1⟩; rcases p2 with ⟨rd2, r2⟩
            rw [hg1, hg2] at hg
            rcases hg with ⟨hrd, hk1, hm⟩
            have hgot := hm.gotSlot_eq (by simp [isGotRelocKind, hk1])
            dsimp only
            rw [hrd, hm.targetBase_eq, hgot,
              codeAtomRealizesWords_congr (id₂ := id₂) hrel k' (off + 8) (ar.drop 8) (sr.drop 8)]
      | some _ => rw [ha1, ha2] at ha; exact False.elim ha
    | some p1 =>
      cases ha2 : relaxableAdrpAddAt { atom with id := id₂, relocs := rs₂ } off with
      | none => rw [ha1, ha2] at ha; exact False.elim ha
      | some p2 =>
        rcases p1 with ⟨rd1, r1⟩; rcases p2 with ⟨rd2, r2⟩
        rw [ha1, ha2] at ha
        rcases ha with ⟨hrd, hm⟩
        have hres : pl₁.resolveTarget r1.target r1.addend = pl₂.resolveTarget r2.target r2.addend := by
          unfold LinkPlacement.resolveTarget
          rw [hm.targetBase_eq, hm.addend_eq]
        dsimp only
        rw [hrd, hres,
          codeAtomRealizesWords_congr (id₂ := id₂) hrel k' (off + 8) (ar.drop 8) (sr.drop 8)]

private theorem relocs_all_offset_congr {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} {all₁ all₂ : List RelocSite} (len : Nat) :
    ∀ {rs₁ rs₂ : List RelocSite}, CodeRelocsSim id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂ →
      rs₁.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) =
        rs₂.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len))
  | [], [], _ => rfl
  | r₁ :: rs₁, r₂ :: rs₂, ⟨hoff, _, _, _, _, _, _, _, hrest⟩ => by
    simp only [List.all_cons, hoff, relocs_all_offset_congr len hrest]

private theorem relocs_noVeneers_congr {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} {all₁ all₂ : List RelocSite} :
    ∀ {rs₁ rs₂ : List RelocSite}, CodeRelocsSim id₁ pl₁ id₂ pl₂ all₁ all₂ rs₁ rs₂ →
      rs₁.any (fun r =>
        (r.kind == .call26 || r.kind == .jump26) &&
        !pl₁.isUndefWeakTarget r.target &&
        (pl₁.veneerAt id₁ r.offset).isSome) =
      rs₂.any (fun r =>
        (r.kind == .call26 || r.kind == .jump26) &&
        !pl₂.isUndefWeakTarget r.target &&
        (pl₂.veneerAt id₂ r.offset).isSome)
  | [], [], _ => rfl
  | r₁ :: rs₁, r₂ :: rs₂, ⟨hoff, hkind, _, _, hwk, _, hven, _, hrest⟩ => by
    simp only [List.any_cons, relocs_noVeneers_congr hrest]
    congr 1
    rw [← hkind]
    cases hk1 : r₁.kind with
    | call26 =>
      simp only [isBranch26Kind, hk1] at hwk hven
      simp only [← hoff, hwk, hven]
    | jump26 =>
      simp only [isBranch26Kind, hk1] at hwk hven
      simp only [← hoff, hwk, hven]
    | _ =>
      rfl

theorem codeAtomRealizesSlice_congr {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂) :
    codeAtomRealizesSlice atom pl₁ slice =
      codeAtomRealizesSlice { atom with id := id₂, relocs := rs₂ } pl₂ slice := by
  unfold codeAtomRealizesSlice
  dsimp only
  rw [hbase, relocs_all_offset_congr atom.bytes.length hrel,
    codeAtomRealizesWords_congr (id₂ := id₂) hrel]

/-- Transfer `CodeAtomLoaded atom pl₁ = CodeAtomLoaded atom pl₂` directly from address equality and
    `CodeRelocsSim` (zero unfolding of `atom.bytes`). -/
theorem codeAtomLoaded_eq_of_sim {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr atom.id)
    (hrel : CodeRelocsSim atom.id pl₁ atom.id pl₂ atom.relocs atom.relocs atom.relocs atom.relocs) :
    CodeAtomLoaded atom pl₁ = CodeAtomLoaded atom pl₂ := by
  unfold CodeAtomLoaded
  congr 1
  funext slice
  have hreal := codeAtomRealizesSlice_congr (atom := atom) (pl₁ := pl₁) (pl₂ := pl₂)
    (id₂ := atom.id) (rs₂ := atom.relocs) (slice := slice) hbase hrel
  rw [hbase, hreal]

/-- Transfer `CodeAtomLoaded atom pl₁ ⊢ CodeAtomLoaded atom pl₂` via `codeAtomLoaded_eq_of_sim`. -/
theorem codeAtomLoaded_entails_of_sim {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr atom.id)
    (hrel : CodeRelocsSim atom.id pl₁ atom.id pl₂ atom.relocs atom.relocs atom.relocs atom.relocs) :
    CodeAtomLoaded atom pl₁ ⊢ CodeAtomLoaded atom pl₂ :=
  Entails.of_eq (codeAtomLoaded_eq_of_sim hbase hrel)

/-- Transfer `RODataAtomLoaded atom pl₁ = RODataAtomLoaded atom pl₂` from address equality and
    `DataRelocsSim` (zero unfolding of `atom.bytes`). -/
theorem roDataAtomLoaded_eq_of_sim {atom : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr atom.id)
    (hrel : DataRelocsSim pl₁ pl₂ atom.relocs atom.relocs) :
    RODataAtomLoaded atom pl₁ = RODataAtomLoaded atom pl₂ := by
  unfold RODataAtomLoaded
  congr 1
  funext slice
  have hreal := dataAtomRealizesSlice_congr (atom := atom) (pl₁ := pl₁) (pl₂ := pl₂)
    (id₂ := atom.id) (rs₂ := atom.relocs) (slice := slice) hbase hrel
  rw [hbase, hreal]

/-- Transfer `RODataAtomLoaded atom pl₁ ⊢ RODataAtomLoaded atom pl₂` via `roDataAtomLoaded_eq_of_sim`. -/
theorem roDataAtomLoaded_entails_of_sim {atom : ObjDataAtom} {pl₁ pl₂ : LinkPlacement}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr atom.id)
    (hrel : DataRelocsSim pl₁ pl₂ atom.relocs atom.relocs) :
    RODataAtomLoaded atom pl₁ ⊢ RODataAtomLoaded atom pl₂ :=
  Entails.of_eq (roDataAtomLoaded_eq_of_sim hbase hrel)

/-- `relaxNextTargetEq` is reflexive whenever the two relocation lists and sites coincide. -/
theorem relaxNextTargetEq_refl (all : List RelocSite) (r : RelocSite) :
    relaxNextTargetEq all all r r := by
  unfold relaxNextTargetEq
  cases isRelaxPairHeadKind r.kind
  · trivial
  · cases relocSiteAt all (r.offset + 4)
    · trivial
    · rfl

theorem fastCodeAtomRealizesSlice_of_sim {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂)
    (h : fastCodeAtomRealizesSlice { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    codeAtomRealizesSlice atom pl₁ slice = true := by
  rw [codeAtomRealizesSlice_congr hbase hrel]
  exact fastCodeAtomRealizesSlice_sound h

theorem fastCheckCodeAtomWithLoads_of_sim {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂)
    (h : fastCheckCodeAtomWithLoads loads fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl₁ slice = true := by
  have h2 := fastCheckCodeAtomWithLoads_sound hv h
  unfold checkPhdrSliceCodeAtom at h2 ⊢
  dsimp only at h2 ⊢
  rw [hbase, relocs_noVeneers_congr hrel, codeAtomRealizesSlice_congr hbase hrel]
  exact h2

theorem fastCheckPhdrSliceCodeAtom_of_sim {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hrel : CodeRelocsSim atom.id pl₁ id₂ pl₂ atom.relocs rs₂ atom.relocs rs₂)
    (h : fastCheckPhdrSliceCodeAtom hdrBytes fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl₁ slice = true := by
  have h2 := fastCheckPhdrSliceCodeAtom_sound h
  unfold checkPhdrSliceCodeAtom at h2 ⊢
  dsimp only at h2 ⊢
  rw [hbase, relocs_noVeneers_congr hrel, codeAtomRealizesSlice_congr hbase hrel]
  exact h2

/-! ### `O(R)` Adjacent-Pair Simulation for Offset-Sorted Code Relocations -/

/-- Check that every consecutive pair of relocations is strictly ascending with gap `≥ 4`. -/
@[expose] def relocsStrictAsc4 : List RelocSite → Bool
  | [] => true
  | [_] => true
  | r₁ :: r₂ :: rs => Nat.ble (r₁.offset + 4) r₂.offset && relocsStrictAsc4 (r₂ :: rs)

/-- `O(1)`-per-relocation variant of `CodeRelocsSim` for strictly-ascending (`relocsStrictAsc4`)
    relocation lists: checks target agreement of a relaxable 2-instruction pair head only against
    the immediately following list element (`rs₁.head?` / `rs₂.head?`), avoiding `O(R²)`
    `relocSiteAt` scans during elaboration on functions with hundreds or thousands of relocations. -/
@[expose] def CodeRelocsSimAdj (id₁ : AtomId) (pl₁ : LinkPlacement)
    (id₂ : AtomId) (pl₂ : LinkPlacement) :
    List RelocSite → List RelocSite → Prop
  | [], [] => True
  | r₁ :: rs₁, r₂ :: rs₂ =>
    r₁.offset = r₂.offset ∧
    r₁.kind = r₂.kind ∧
    r₁.addend = r₂.addend ∧
    pl₁.targetBase r₁.target = pl₂.targetBase r₂.target ∧
    (match isBranch26Kind r₁.kind with
     | true => pl₁.isUndefWeakTarget r₁.target = pl₂.isUndefWeakTarget r₂.target
     | false => True) ∧
    (match isGotRelocKind r₁.kind with
     | true => pl₁.gotSlot r₁.target = pl₂.gotSlot r₂.target
     | false => True) ∧
    (match isBranch26Kind r₁.kind with
     | true => pl₁.veneerAt id₁ r₁.offset = pl₂.veneerAt id₂ r₂.offset
     | false => True) ∧
    (match isRelaxPairHeadKind r₁.kind, rs₁, rs₂ with
     | true, r₁' :: _, r₂' :: _ =>
       match Nat.beq r₂'.offset (r₂.offset + 4) with
       | true => (r₁.target == r₁'.target) = (r₂.target == r₂'.target)
       | false => True
     | _, _, _ => True) ∧
    CodeRelocsSimAdj id₁ pl₁ id₂ pl₂ rs₁ rs₂
  | _, _ => False

private theorem relocsStrictAsc4_of_sim_adj {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} :
    ∀ {rs₁ rs₂ : List RelocSite},
      CodeRelocsSimAdj id₁ pl₁ id₂ pl₂ rs₁ rs₂ →
      relocsStrictAsc4 rs₂ = true →
      relocsStrictAsc4 rs₁ = true
  | [], [], _, _ => rfl
  | [_], [_], _, _ => rfl
  | r₁ :: r₁' :: t₁, r₂ :: r₂' :: t₂,
      ⟨hoff, _, _, _, _, _, _, _, hrest⟩, hsort => by
    simp only [relocsStrictAsc4, Bool.and_eq_true] at hsort ⊢
    have hoff' : r₁'.offset = r₂'.offset := hrest.1
    refine ⟨by rw [hoff, hoff']; exact hsort.1, relocsStrictAsc4_of_sim_adj hrest hsort.2⟩
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h
  | [_], _ :: _ :: _, ⟨_, _, _, _, _, _, _, _, h⟩, _ => False.elim h
  | _ :: _ :: _, [_], ⟨_, _, _, _, _, _, _, _, h⟩, _ => False.elim h

private theorem relocSiteAt_eq_none_of_lt {off : Nat} :
    ∀ {rs : List RelocSite}, relocsStrictAsc4 rs = true →
      (∀ r, rs.head? = some r → off < r.offset) →
      relocSiteAt rs off = none
  | [], _, _ => rfl
  | [r], _, hlt => by
    unfold relocSiteAt
    have h : off < r.offset := hlt r rfl
    have hne : (r.offset == off) = false := beq_false_of_ne (by omega)
    simp [hne]
  | r₁ :: r₂ :: rs, hsort, hlt => by
    simp only [relocsStrictAsc4, Bool.and_eq_true, Nat.ble_eq] at hsort
    have h1 : off < r₁.offset := hlt r₁ rfl
    have hne : (r₁.offset == off) = false := beq_false_of_ne (by omega)
    unfold relocSiteAt
    simp only [List.find?_cons, hne]
    exact relocSiteAt_eq_none_of_lt hsort.2 (fun r hr => by
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      omega)

private theorem relocSiteAt_append_of_pfx_lt {off : Nat} :
    ∀ {pfx suf : List RelocSite}, (∀ r ∈ pfx, r.offset < off) →
      relocSiteAt (pfx ++ suf) off = relocSiteAt suf off
  | [], _, _ => rfl
  | r :: pfx, suf, hlt => by
    have hr : r.offset < off := hlt r (List.mem_cons_self ..)
    have hne : (r.offset == off) = false := beq_false_of_ne (by omega)
    unfold relocSiteAt
    simp only [List.cons_append, List.find?_cons, hne]
    exact relocSiteAt_append_of_pfx_lt (fun x hx => hlt x (List.mem_cons_of_mem _ hx))

private theorem relocsStrictAsc4_head_lt_mem :
    ∀ {r : RelocSite} {t : List RelocSite},
      relocsStrictAsc4 (r :: t) = true → ∀ s ∈ t, r.offset < s.offset
  | _, [], _, _, hmem => nomatch hmem
  | r₁, r₂ :: t, hsort, s, hmem => by
    simp only [relocsStrictAsc4, Bool.and_eq_true, Nat.ble_eq] at hsort
    cases List.mem_cons.mp hmem with
    | inl heq => subst heq; omega
    | inr htail =>
      have h2 := relocsStrictAsc4_head_lt_mem hsort.2 s htail
      omega

private theorem codeRelocsSim_of_adj_aux {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} :
    ∀ {pfx₁ suf₁ pfx₂ suf₂ : List RelocSite},
      (∀ r ∈ pfx₁, ∀ s ∈ suf₁, r.offset < s.offset) →
      (∀ r ∈ pfx₂, ∀ s ∈ suf₂, r.offset < s.offset) →
      relocsStrictAsc4 suf₂ = true →
      CodeRelocsSimAdj id₁ pl₁ id₂ pl₂ suf₁ suf₂ →
      CodeRelocsSim id₁ pl₁ id₂ pl₂ (pfx₁ ++ suf₁) (pfx₂ ++ suf₂) suf₁ suf₂
  | _, [], _, [], _, _, _, _ => trivial
  | _, [], _, _ :: _, _, _, _, h => False.elim h
  | _, _ :: _, _, [], _, _, _, h => False.elim h
  | pfx₁, r₁ :: t₁, pfx₂, r₂ :: t₂, hpfx₁, hpfx₂, hsort₂, hadj => by
    have hsort₁ : relocsStrictAsc4 (r₁ :: t₁) = true :=
      relocsStrictAsc4_of_sim_adj hadj hsort₂
    rcases hadj with ⟨hoff, hkind, hadd, htgt, hwk, hgot, hven, hnext, hrest⟩
    have hrelNext : relaxNextTargetEq (pfx₁ ++ r₁ :: t₁) (pfx₂ ++ r₂ :: t₂) r₁ r₂ := by
      unfold relaxNextTargetEq
      have hp1 : relocSiteAt (pfx₁ ++ r₁ :: t₁) (r₁.offset + 4) = relocSiteAt t₁ (r₁.offset + 4) := by
        rw [relocSiteAt_append_of_pfx_lt (fun x hx => by
          have := hpfx₁ x hx r₁ (List.mem_cons_self ..); omega)]
        unfold relocSiteAt
        have hne : (r₁.offset == r₁.offset + 4) = false := beq_false_of_ne (by omega)
        simp [hne]
      have hp2 : relocSiteAt (pfx₂ ++ r₂ :: t₂) (r₂.offset + 4) = relocSiteAt t₂ (r₂.offset + 4) := by
        rw [relocSiteAt_append_of_pfx_lt (fun x hx => by
          have := hpfx₂ x hx r₂ (List.mem_cons_self ..); omega)]
        unfold relocSiteAt
        have hne : (r₂.offset == r₂.offset + 4) = false := beq_false_of_ne (by omega)
        simp [hne]
      rw [hp1, hp2]
      cases hk : isRelaxPairHeadKind r₁.kind
      · trivial
      · cases t₁ with
        | nil =>
          cases t₂ with
          | nil => trivial
          | cons _ _ => exact False.elim hrest
        | cons r₁' u₁ =>
          cases t₂ with
          | nil => exact False.elim hrest
          | cons r₂' u₂ =>
            simp only [relocsStrictAsc4, Bool.and_eq_true, Nat.ble_eq] at hsort₁ hsort₂
            have hoff' : r₁'.offset = r₂'.offset := hrest.1
            cases hbeq : Nat.beq r₂'.offset (r₂.offset + 4)
            · have hne2 : r₂'.offset ≠ r₂.offset + 4 := by
                intro heq; rw [heq, Nat.beq_refl] at hbeq; cases hbeq
              have hnone1 : relocSiteAt (r₁' :: u₁) (r₁.offset + 4) = none :=
                relocSiteAt_eq_none_of_lt hsort₁.2 (fun r hr => by
                  simp only [List.head?_cons, Option.some.injEq] at hr; subst hr; omega)
              have hnone2 : relocSiteAt (r₂' :: u₂) (r₂.offset + 4) = none :=
                relocSiteAt_eq_none_of_lt hsort₂.2 (fun r hr => by
                  simp only [List.head?_cons, Option.some.injEq] at hr; subst hr; omega)
              simp only [hnone1, hnone2]
            · have heq2 : r₂'.offset = r₂.offset + 4 := Nat.eq_of_beq_eq_true hbeq
              have heq1 : r₁'.offset = r₁.offset + 4 := by omega
              have hsome1 : relocSiteAt (r₁' :: u₁) (r₁.offset + 4) = some r₁' := by
                unfold relocSiteAt; simp [heq1]
              have hsome2 : relocSiteAt (r₂' :: u₂) (r₂.offset + 4) = some r₂' := by
                unfold relocSiteAt; simp [heq2]
              simp only [hsome1, hsome2]
              simp only [hk, hbeq] at hnext
              exact hnext
    have hsort₂_tail : relocsStrictAsc4 t₂ = true := by
      cases t₂ with
      | nil => rfl
      | cons r₂' u₂ =>
        simp only [relocsStrictAsc4, Bool.and_eq_true] at hsort₂
        exact hsort₂.2
    have hrec := codeRelocsSim_of_adj_aux
      (pfx₁ := pfx₁ ++ [r₁]) (suf₁ := t₁) (pfx₂ := pfx₂ ++ [r₂]) (suf₂ := t₂)
      (fun x hx s hs => by
        cases List.mem_append.mp hx with
        | inl h1 => exact hpfx₁ x h1 s (List.mem_cons_of_mem _ hs)
        | inr h2 =>
          simp only [List.mem_singleton] at h2; subst h2
          exact relocsStrictAsc4_head_lt_mem hsort₁ s hs)
      (fun x hx s hs => by
        cases List.mem_append.mp hx with
        | inl h1 => exact hpfx₂ x h1 s (List.mem_cons_of_mem _ hs)
        | inr h2 =>
          simp only [List.mem_singleton] at h2; subst h2
          exact relocsStrictAsc4_head_lt_mem hsort₂ s hs)
      hsort₂_tail hrest
    simp only [List.append_assoc, List.singleton_append] at hrec
    exact ⟨hoff, hkind, hadd, htgt, hwk, hgot, hven, hrelNext, hrec⟩

theorem codeRelocsSim_of_adj {id₁ : AtomId} {pl₁ : LinkPlacement}
    {id₂ : AtomId} {pl₂ : LinkPlacement} {rs₁ rs₂ : List RelocSite}
    (hsort : relocsStrictAsc4 rs₂ = true)
    (hadj : CodeRelocsSimAdj id₁ pl₁ id₂ pl₂ rs₁ rs₂) :
    CodeRelocsSim id₁ pl₁ id₂ pl₂ rs₁ rs₂ rs₁ rs₂ :=
  codeRelocsSim_of_adj_aux (pfx₁ := []) (pfx₂ := [])
    (fun _ h => nomatch h) (fun _ h => nomatch h) hsort hadj

theorem fastCodeAtomRealizesSlice_of_sim_adj {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hsort : relocsStrictAsc4 rs₂ = true)
    (hrel : CodeRelocsSimAdj atom.id pl₁ id₂ pl₂ atom.relocs rs₂)
    (h : fastCodeAtomRealizesSlice { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    codeAtomRealizesSlice atom pl₁ slice = true :=
  fastCodeAtomRealizesSlice_of_sim hbase (codeRelocsSim_of_adj hsort hrel) h

theorem fastCheckCodeAtomWithLoads_of_sim_adj {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hsort : relocsStrictAsc4 rs₂ = true)
    (hrel : CodeRelocsSimAdj atom.id pl₁ id₂ pl₂ atom.relocs rs₂)
    (h : fastCheckCodeAtomWithLoads loads fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl₁ slice = true :=
  fastCheckCodeAtomWithLoads_of_sim hv hbase (codeRelocsSim_of_adj hsort hrel) h

theorem fastCheckPhdrSliceCodeAtom_of_sim_adj {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl₁ pl₂ : LinkPlacement}
    {id₂ : AtomId} {rs₂ : List RelocSite} {slice : List (BitVec 8)}
    (hbase : pl₁.atomAddr atom.id = pl₂.atomAddr id₂)
    (hsort : relocsStrictAsc4 rs₂ = true)
    (hrel : CodeRelocsSimAdj atom.id pl₁ id₂ pl₂ atom.relocs rs₂)
    (h : fastCheckPhdrSliceCodeAtom hdrBytes fileOff
          { atom with id := id₂, relocs := rs₂ } pl₂ slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl₁ slice = true :=
  fastCheckPhdrSliceCodeAtom_of_sim hbase (codeRelocsSim_of_adj hsort hrel) h


/-! ## 4. `noDeadSymTarget` / `noDeadSymRelocs` Backward-Compatible Lemmas -/

theorem noDeadSymTarget_sym_of_bytes {dead : List String} {deadBytes : List (List UInt8)}
    {s : String} {bs : List UInt8} {weak : Bool}
    (hdead : StrBytesListEq dead deadBytes)
    (hs : s.toByteArray.data.toList = bs)
    (hnot : u8BytesListContains bs deadBytes = false) :
    noDeadSymTarget dead (.sym s weak) = true := by
  unfold noDeadSymTarget
  dsimp only
  rw [list_contains_str_of_bytes hs hdead, hnot]
  rfl

theorem noDeadSymRelocs_nil (dead : List String) : noDeadSymRelocs dead [] = true :=
  noDeadSymRelocsFor_nil arm64RelocArch dead

theorem noDeadSymRelocs_cons {dead : List String} {r : RelocSite} {rs : List RelocSite}
    (hr : noDeadSymTarget dead r.target = true)
    (hrs : noDeadSymRelocs dead rs = true) :
    noDeadSymRelocs dead (r :: rs) = true :=
  noDeadSymRelocsFor_cons hr hrs

/-! ## 5. Direct Resolved-Relocation Verification (Zero Synthetic `_pl` / `_rs`) -/

/-! ### 5.1 Compact Target-Base & Equality Bridge Lemmas -/

/-- Direct `targetBase` bridge for `.atom id 0` from a cached `pl.atomAddr id = v` lemma. -/
theorem targetBase_atom0_eq {pl : LinkPlacement} {id : AtomId} {v : BitVec 64}
    (h : pl.atomAddr id = v) :
    pl.targetBase (.atom id 0) = v := by
  simp [LinkPlacement.targetBase, h]

/-- Direct `targetBase` bridge for `.atom id secOff` (`secOff ≠ 0`) from a cached `pl.atomAddr`
    lemma and a `rfl` address sum. -/
theorem targetBase_atom_off_eq {pl : LinkPlacement} {id : AtomId} {secOff : Nat} {v w : BitVec 64}
    (h : pl.atomAddr id = v) (hadd : v + BitVec.ofNat 64 secOff = w) :
    pl.targetBase (.atom id secOff) = w := by
  rw [LinkPlacement.targetBase, h, hadd]

/-- Close `(t₁ == t₂) = true` from structural equality `t₁ = t₂` (`rfl` on identical targets,
    avoiding `String.toByteArray` reduction on long symbol names). -/
theorem targetRef_beq_of_eq {t₁ t₂ : TargetRef} (h : t₁ = t₂) : (t₁ == t₂) = true := by
  rw [h]; exact beq_self_eq_true t₂

/-! ### 5.2 Direct Resolved Data-Atom Checker (`DataRelocsResolved`) -/

/-- Pointwise proof that each data relocation in `rs` resolves its target base address to the
    corresponding 64-bit address in `bases` under `pl`. -/
inductive DataRelocsResolved (pl : LinkPlacement) : List RelocSite → List (BitVec 64) → Prop where
  | nil : DataRelocsResolved pl [] []
  | cons {r : RelocSite} {rs : List RelocSite} {b : BitVec 64} {bs : List (BitVec 64)}
      (hb : pl.targetBase r.target = b) (hrest : DataRelocsResolved pl rs bs) :
      DataRelocsResolved pl (r :: rs) (b :: bs)

/-- Step result for block-strided sorted-relocation resolved data verification. -/
inductive DataRelocResResolved where
  | fail
  | done
  | more (cur : List RelocSite) (bs : List (BitVec 64)) (off : Nat) (ar sr : List (BitVec 8))

noncomputable section ResolvedCheckers

open AtomSep.Process (withNat withNat_eq withList withList_eq withBV64 withBV64_eq
  fastLenBytes fastLenBytes_eq_length drop4B drop4B_eq_drop drop8B drop8B_eq_drop
  fastMatchBytes)

@[expose] def matchLE32AndContResResolved (wVal : Nat) (sr : List (BitVec 8))
    (k : List (BitVec 8) → DataRelocResResolved) : DataRelocResResolved :=
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b0 r1 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b1 r2 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b2 r3 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b3 sr4 _ =>
    @Bool.rec (fun _ => DataRelocResResolved) DataRelocResResolved.fail (k sr4)
      (Nat.beq
        (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val)))
        wVal))
  r3) r2) r1) sr

@[expose] def matchLE64AndContResResolved (wVal : Nat) (sr : List (BitVec 8))
    (k : List (BitVec 8) → DataRelocResResolved) : DataRelocResResolved :=
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b0 r1 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b1 r2 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b2 r3 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b3 r4 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b4 r5 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b5 r6 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b6 r7 _ =>
  @List.rec (BitVec 8) (fun _ => DataRelocResResolved) DataRelocResResolved.fail (fun b7 sr8 _ =>
    @Bool.rec (fun _ => DataRelocResResolved) DataRelocResResolved.fail (k sr8)
      (Nat.beq
        (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * (b3.toFin.val +
         256 * (b4.toFin.val + 256 * (b5.toFin.val + 256 * (b6.toFin.val + 256 * b7.toFin.val)))))))
        wVal))
  r7) r6) r5) r4) r3) r2) r1) sr

@[expose] def fastDataBytesSortedRawResolved (atomSize : Nat) (base : BitVec 64) :
    List RelocSite → List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 8) → Bool :=
  @List.rec RelocSite (fun _ => List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 8) → Bool)
    (fun _ _ ar sr => (fastMatchBytes sr ar).isSome)
    (fun r _ ih bs off ar sr =>
      @List.rec (BitVec 64) (fun _ => Bool) false
        (fun b brest _ =>
          withNat r.offset fun roff =>
          @Bool.rec (fun _ => Bool)
            (@Bool.rec (fun _ => Bool)
              (withNat (roff - off) fun gap =>
               @MatchNRes.rec (fun _ => Bool) false
                 (fun ar' sr' =>
                   match arm64RelocArch.dataRelocClass r.kind with
                   | .abs64 =>
                     @Bool.rec (fun _ => Bool) false
                       (withNat (b + BitVec.ofInt 64 r.addend).toFin.val fun tv =>
                        matchLE64AndCont tv sr' fun sr8 =>
                        withList (drop8B ar') fun ar8 =>
                        withNat (roff + 8) fun off8 =>
                        ih brest off8 ar8 sr8)
                       (Nat.ble (roff + 8) atomSize)
                   | .abs32 =>
                     @Bool.rec (fun _ => Bool) false
                       (withNat ((b + BitVec.ofInt 64 r.addend).toFin.val % 4294967296) fun tv =>
                        matchLE32AndCont tv sr' fun sr4 =>
                        withList (drop4B ar') fun ar4 =>
                        withNat (roff + 4) fun off4 =>
                        ih brest off4 ar4 sr4)
                       (Nat.ble (roff + 4) atomSize)
                   | .prel32 =>
                     @Bool.rec (fun _ => Bool) false
                       (withBV64 (b + BitVec.ofInt 64 r.addend) fun t =>
                        withBV64 (base + BitVec.ofNat 64 roff) fun pc =>
                        @Bool.rec (fun _ => Bool) false
                          (withNat ((t - pc).setWidth 32).toFin.val fun tv =>
                           matchLE32AndCont tv sr' fun sr4 =>
                           withList (drop4B ar') fun ar4 =>
                           withNat (roff + 4) fun off4 =>
                           ih brest off4 ar4 sr4)
                          (prel32InRangeBV pc t))
                       (Nat.ble (roff + 4) atomSize)
                   | .none => false)
                 (fastMatchN gap ar sr))
              ((fastMatchBytes sr ar).isSome)
              (Nat.ble atomSize roff))
            (ih brest off ar sr)
            (Nat.blt roff off))
        bs)

@[expose] def fastDataRelocStep1Resolved (atomSize : Nat) (base : BitVec 64)
    (cur : List RelocSite) (bs : List (BitVec 64)) (off : Nat)
    (ar sr : List (BitVec 8)) : DataRelocResResolved :=
  @List.rec RelocSite (fun _ => DataRelocResResolved)
    (@Bool.rec (fun _ => DataRelocResResolved) DataRelocResResolved.fail DataRelocResResolved.done
      (fastMatchBytes sr ar).isSome)
    (fun r rest _ =>
      @List.rec (BitVec 64) (fun _ => DataRelocResResolved) DataRelocResResolved.fail
        (fun b brest _ =>
          withNat r.offset fun roff =>
          @Bool.rec (fun _ => DataRelocResResolved)
            (@Bool.rec (fun _ => DataRelocResResolved)
              (withNat (roff - off) fun gap =>
               @MatchNRes.rec (fun _ => DataRelocResResolved) DataRelocResResolved.fail
                 (fun ar' sr' =>
                   match arm64RelocArch.dataRelocClass r.kind with
                   | .abs64 =>
                     @Bool.rec (fun _ => DataRelocResResolved) DataRelocResResolved.fail
                       (withNat (b + BitVec.ofInt 64 r.addend).toFin.val fun tv =>
                        matchLE64AndContResResolved tv sr' fun sr8 =>
                        withList (drop8B ar') fun ar8 =>
                        withNat (roff + 8) fun off8 =>
                        DataRelocResResolved.more rest brest off8 ar8 sr8)
                       (Nat.ble (roff + 8) atomSize)
                   | .abs32 =>
                     @Bool.rec (fun _ => DataRelocResResolved) DataRelocResResolved.fail
                       (withNat ((b + BitVec.ofInt 64 r.addend).toFin.val % 4294967296) fun tv =>
                        matchLE32AndContResResolved tv sr' fun sr4 =>
                        withList (drop4B ar') fun ar4 =>
                        withNat (roff + 4) fun off4 =>
                        DataRelocResResolved.more rest brest off4 ar4 sr4)
                       (Nat.ble (roff + 4) atomSize)
                   | .prel32 =>
                     @Bool.rec (fun _ => DataRelocResResolved) DataRelocResResolved.fail
                       (withBV64 (b + BitVec.ofInt 64 r.addend) fun t =>
                        withBV64 (base + BitVec.ofNat 64 roff) fun pc =>
                        @Bool.rec (fun _ => DataRelocResResolved) DataRelocResResolved.fail
                          (withNat ((t - pc).setWidth 32).toFin.val fun tv =>
                           matchLE32AndContResResolved tv sr' fun sr4 =>
                           withList (drop4B ar') fun ar4 =>
                           withNat (roff + 4) fun off4 =>
                           DataRelocResResolved.more rest brest off4 ar4 sr4)
                          (prel32InRangeBV pc t))
                       (Nat.ble (roff + 4) atomSize)
                   | .none => DataRelocResResolved.fail)
                 (fastMatchN gap ar sr))
              (@Bool.rec (fun _ => DataRelocResResolved) DataRelocResResolved.fail DataRelocResResolved.done
                (fastMatchBytes sr ar).isSome)
              (Nat.ble atomSize roff))
            (DataRelocResResolved.more rest brest off ar sr)
            (Nat.blt roff off))
        bs)
    cur

@[expose] def pairDataRelocResolved
    (step : List RelocSite → List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResResolved)
    (cur : List RelocSite) (bs : List (BitVec 64)) (off : Nat)
    (ar sr : List (BitVec 8)) : DataRelocResResolved :=
  @DataRelocResResolved.rec (fun _ => DataRelocResResolved)
    DataRelocResResolved.fail
    DataRelocResResolved.done
    (fun cur' bs' off' ar' sr' => step cur' bs' off' ar' sr')
    (step cur bs off ar sr)

@[expose] def dataReloc2Resolved     (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (fastDataRelocStep1Resolved a b) c bs o ar sr
@[expose] def dataReloc4Resolved     (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc2Resolved a b) c bs o ar sr
@[expose] def dataReloc8Resolved     (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc4Resolved a b) c bs o ar sr
@[expose] def dataReloc16Resolved    (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc8Resolved a b) c bs o ar sr
@[expose] def dataReloc32Resolved    (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc16Resolved a b) c bs o ar sr
@[expose] def dataReloc64Resolved    (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc32Resolved a b) c bs o ar sr
@[expose] def dataReloc128Resolved   (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc64Resolved a b) c bs o ar sr
@[expose] def dataReloc256Resolved   (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc128Resolved a b) c bs o ar sr
@[expose] def dataReloc512Resolved   (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc256Resolved a b) c bs o ar sr
@[expose] def dataReloc1024Resolved  (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc512Resolved a b) c bs o ar sr
@[expose] def dataReloc2048Resolved  (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc1024Resolved a b) c bs o ar sr
@[expose] def dataReloc4096Resolved  (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc2048Resolved a b) c bs o ar sr
@[expose] def dataReloc8192Resolved  (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc4096Resolved a b) c bs o ar sr
@[expose] def dataReloc16384Resolved (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc8192Resolved a b) c bs o ar sr
@[expose] def dataReloc32768Resolved (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc16384Resolved a b) c bs o ar sr
@[expose] def dataReloc65536Resolved (a : Nat) (b : BitVec 64) (c : List RelocSite) (bs : List (BitVec 64)) (o : Nat) (ar sr : List (BitVec 8)) : DataRelocResResolved := pairDataRelocResolved (dataReloc32768Resolved a b) c bs o ar sr

@[expose] def iterDataRelocResolved
    (step : List RelocSite → List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResResolved) :
    Nat → List RelocSite → List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResResolved :=
  @Nat.rec (fun _ => List RelocSite → List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResResolved)
    (fun cur bs off ar sr => DataRelocResResolved.more cur bs off ar sr)
    (fun _ ih cur bs off ar sr =>
      @DataRelocResResolved.rec (fun _ => DataRelocResResolved)
        DataRelocResResolved.fail
        DataRelocResResolved.done
        (fun cur' bs' off' ar' sr' => ih cur' bs' off' ar' sr')
        (step cur bs off ar sr))

/-- Bounded-depth block-strided `O(|atom| + |relocs|)` resolved sorted-relocation data verifier. -/
@[expose] def fastDataBytesSortedResolved (atomSize : Nat) (base : BitVec 64)
    (relocs : List RelocSite) (bs : List (BitVec 64)) (off : Nat)
    (ar sr : List (BitVec 8)) : Bool :=
  @DataRelocResResolved.rec (fun _ => Bool) false true
    (fun cur' bs' off' ar' sr' => fastDataBytesSortedRawResolved atomSize base cur' bs' off' ar' sr')
    (@DataRelocResResolved.rec (fun _ => DataRelocResResolved)
      DataRelocResResolved.fail DataRelocResResolved.done
      (fun cur1 bs1 off1 ar1 sr1 =>
        @DataRelocResResolved.rec (fun _ => DataRelocResResolved)
          DataRelocResResolved.fail DataRelocResResolved.done
          (fun cur2 bs2 off2 ar2 sr2 =>
            @DataRelocResResolved.rec (fun _ => DataRelocResResolved)
              DataRelocResResolved.fail DataRelocResResolved.done
              (fun cur3 bs3 off3 ar3 sr3 =>
                iterDataRelocResolved (dataReloc65536Resolved atomSize base) 256 cur3 bs3 off3 ar3 sr3)
              (dataReloc4096Resolved atomSize base cur2 bs2 off2 ar2 sr2))
          (dataReloc256Resolved atomSize base cur1 bs1 off1 ar1 sr1))
      (dataReloc16Resolved atomSize base relocs bs off ar sr))

@[expose] def dropDataRelocsBeforeResolved (minOff : Nat) :
    List RelocSite → List (BitVec 64) → List RelocSite × List (BitVec 64) :=
  @List.rec RelocSite (fun _ => List (BitVec 64) → List RelocSite × List (BitVec 64))
    (fun bs => ([], bs))
    (fun r rs ih bs =>
      @List.rec (BitVec 64) (fun _ => List RelocSite × List (BitVec 64)) (r :: rs, [])
        (fun b brest _ =>
          @Bool.rec (fun _ => List RelocSite × List (BitVec 64))
            (r :: rs, b :: brest)
            (ih brest)
            (Nat.blt r.offset minOff))
        bs)

@[expose] def findDataRelocResolvedAt (off : Nat) :
    List RelocSite → List (BitVec 64) → Option (RelocSite × BitVec 64) :=
  @List.rec RelocSite (fun _ => List (BitVec 64) → Option (RelocSite × BitVec 64))
    (fun _ => none)
    (fun r _ ih bs =>
      @List.rec (BitVec 64) (fun _ => Option (RelocSite × BitVec 64)) none
        (fun b brest _ =>
          @Bool.rec (fun _ => Option (RelocSite × BitVec 64))
            (ih brest)
            (some (r, b))
            (Nat.beq r.offset off))
        bs)

@[expose] def fastDataBytesLoopStepResolved (atomSize : Nat) (base : BitVec 64)
    (ih : Nat → List RelocSite → List (BitVec 64) → List (BitVec 8) → List (BitVec 8) → Bool)
    (off : Nat) (cur : List RelocSite) (bs : List (BitVec 64))
    (atomRest sliceRest : List (BitVec 8)) : Bool :=
  @Bool.rec (fun _ => Bool)
    (let trimmed := dropDataRelocsBeforeResolved off cur bs
     let cur' := trimmed.1
     let bs' := trimmed.2
     @Option.rec (RelocSite × BitVec 64) (fun _ => Bool)
       (sliceRest.headD 0#8 == atomRest.headD 0#8 &&
         withList (drop1B atomRest) fun ar1 =>
         withList (drop1B sliceRest) fun sr1 =>
         withNat (off + 1) fun off1 =>
         ih off1 cur' bs' ar1 sr1)
       (fun p =>
         let r := p.1
         let b := p.2
         match arm64RelocArch.dataRelocClass r.kind with
         | .abs64 =>
           withBV64 (b + BitVec.ofInt 64 r.addend) fun t =>
           decide (off + 8 ≤ atomSize) &&
           sliceRest.take 8 == AsmCore.leBytes64 t &&
           withList (drop8B atomRest) fun ar8 =>
           withList (drop8B sliceRest) fun sr8 =>
           withNat (off + 8) fun off8 =>
           ih off8 cur' bs' ar8 sr8
         | .abs32 =>
           withBV64 (b + BitVec.ofInt 64 r.addend) fun t =>
           decide (off + 4 ≤ atomSize) &&
           sliceRest.take 4 == AsmCore.leBytes32 (t.setWidth 32) &&
           withList (drop4B atomRest) fun ar4 =>
           withList (drop4B sliceRest) fun sr4 =>
           withNat (off + 4) fun off4 =>
           ih off4 cur' bs' ar4 sr4
         | .prel32 =>
           withBV64 (b + BitVec.ofInt 64 r.addend) fun t =>
           withBV64 (base + BitVec.ofNat 64 off) fun pc =>
           decide (off + 4 ≤ atomSize) &&
           prel32InRangeBV pc t &&
           sliceRest.take 4 == AsmCore.leBytes32 ((t - pc).setWidth 32) &&
           withList (drop4B atomRest) fun ar4 =>
           withList (drop4B sliceRest) fun sr4 =>
           withNat (off + 4) fun off4 =>
           ih off4 cur' bs' ar4 sr4
         | .none => false)
       (findDataRelocResolvedAt off cur' bs'))
    true
    (Nat.ble atomSize off)

@[expose] def fastDataBytesLoopResolved (atomSize : Nat) (base : BitVec 64) :
    Nat → Nat → List RelocSite → List (BitVec 64) → List (BitVec 8) → List (BitVec 8) → Bool :=
  @Nat.rec (fun _ => Nat → List RelocSite → List (BitVec 64) → List (BitVec 8) → List (BitVec 8) → Bool)
    (fun off _ _ _ _ => Nat.ble atomSize off)
    (fun _ ih => fastDataBytesLoopStepResolved atomSize base ih)

/-- Direct resolved-relocation data-atom realization checker (zero `LinkPlacement` lookups). -/
@[expose] def fastDataAtomRealizesSliceResolved (base : BitVec 64) (atom : ObjDataAtom)
    (bases : List (BitVec 64)) (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes slice) fun sLen =>
  let align := Nat.max atom.align 1
  sLen == atom.size &&
  base.toNat % align == 0 &&
  decide (base.toNat + atom.size ≤ 2 ^ 48) &&
  (bif Nat.beq (fastLenBytes atom.bytes) atom.size &&
       fastRelocsNonDec atom.relocs then
     fastDataBytesSortedResolved atom.size base atom.relocs bases 0 atom.bytes slice
   else
     fastDataBytesLoopResolved atom.size base atom.size 0 atom.relocs bases atom.bytes slice)

/-- Direct resolved-relocation `PT_LOAD`-witnessed ROData checker. -/
@[expose] def fastCheckRODataAtomWithLoadsResolved (loads : List ParsedPtLoad) (fileOff : Nat)
    (base : BitVec 64) (atom : ObjDataAtom) (bases : List (BitVec 64))
    (slice : List (BitVec 8)) : Bool :=
  atom.kind.isReadOnly &&
  loads.any (parsedEntryMapsFileSlice fileOff base atom.size 4 2) &&
  fastDataAtomRealizesSliceResolved base atom bases slice

/-- Direct resolved-relocation header-scanning ROData checker. -/
@[expose] def fastCheckPhdrSliceRODataAtomResolved (hdrBytes : List (BitVec 8)) (fileOff : Nat)
    (base : BitVec 64) (atom : ObjDataAtom) (bases : List (BitVec 64))
    (slice : List (BitVec 8)) : Bool :=
  withNat (Arm64.Process.listReadU16LE hdrBytes 56) fun ePhnum =>
  atom.kind.isReadOnly &&
  fastPhdrMapsFileSlice hdrBytes ePhnum fileOff base atom.size 4 2 &&
  fastDataAtomRealizesSliceResolved base atom bases slice

private theorem fastDataBytesSortedRawResolved_eq (atomSize : Nat) (pl : LinkPlacement)
    (base : BitVec 64) :
    ∀ {cur : List RelocSite} {bs : List (BitVec 64)},
      DataRelocsResolved pl cur bs →
      ∀ (off : Nat) (ar sr : List (BitVec 8)),
        fastDataBytesSortedRawResolved atomSize base cur bs off ar sr =
          fastDataBytesSortedRaw atomSize pl base cur off ar sr
  | [], [], .nil, _, _, _ => rfl
  | r :: rest, b :: brest, .cons hb hrest, off, ar, sr => by
    have hres : b + BitVec.ofInt 64 r.addend = pl.resolveTarget r.target r.addend := by
      unfold LinkPlacement.resolveTarget; rw [hb]
    unfold fastDataBytesSortedRawResolved fastDataBytesSortedRaw fastDataBytesSortedRawFor
    dsimp only
    conv => lhs; rw [withNat_eq]
    conv => rhs; rw [withNat_eq]
    cases Nat.blt r.offset off
    · dsimp only
      cases Nat.ble atomSize r.offset
      · dsimp only
        conv => lhs; rw [withNat_eq]
        conv => rhs; rw [withNat_eq]
        cases fastMatchN (r.offset - off) ar sr with
        | fail => rfl
        | ok ar' sr' =>
          dsimp only
          cases r.kind with
          | abs64 =>
            cases Nat.ble (r.offset + 8) atomSize
            · rfl
            · dsimp only
              conv => lhs; rw [withNat_eq, hres]
              conv => rhs; rw [withNat_eq]
              congr 1; funext sr8
              conv => lhs; rw [withList_eq, withNat_eq]
              conv => rhs; rw [withList_eq, withNat_eq]
              exact fastDataBytesSortedRawResolved_eq atomSize pl base hrest (r.offset + 8) (drop8B ar') sr8
          | abs32 =>
            cases Nat.ble (r.offset + 4) atomSize
            · rfl
            · dsimp only
              conv => lhs; rw [withNat_eq, hres]
              conv => rhs; rw [withNat_eq]
              congr 1; funext sr4
              conv => lhs; rw [withList_eq, withNat_eq]
              conv => rhs; rw [withList_eq, withNat_eq]
              exact fastDataBytesSortedRawResolved_eq atomSize pl base hrest (r.offset + 4) (drop4B ar') sr4
          | prel32 =>
            cases Nat.ble (r.offset + 4) atomSize
            · rfl
            · dsimp only
              conv => lhs; rw [withBV64_eq, withBV64_eq, hres]
              conv => rhs; rw [withBV64_eq, withBV64_eq]
              cases prel32InRangeBV (base + BitVec.ofNat 64 r.offset) (pl.resolveTarget r.target r.addend)
              · rfl
              · dsimp only
                conv => lhs; rw [withNat_eq]
                conv => rhs; rw [withNat_eq]
                congr 1; funext sr4
                conv => lhs; rw [withList_eq, withNat_eq]
                conv => rhs; rw [withList_eq, withNat_eq]
                exact fastDataBytesSortedRawResolved_eq atomSize pl base hrest (r.offset + 4) (drop4B ar') sr4
          | _ => rfl
      · rfl
    · exact fastDataBytesSortedRawResolved_eq atomSize pl base hrest off ar sr

private def DataRelocResRel (pl : LinkPlacement) : DataRelocResResolved → DataRelocRes → Prop
  | .fail, .fail => True
  | .done, .done => True
  | .more cur1 bs1 off1 ar1 sr1, .more cur2 off2 ar2 sr2 =>
    cur1 = cur2 ∧ off1 = off2 ∧ ar1 = ar2 ∧ sr1 = sr2 ∧ DataRelocsResolved pl cur1 bs1
  | _, _ => False

private theorem matchLE32AndContResResolved_rel {pl : LinkPlacement} (wVal : Nat)
    (sr : List (BitVec 8))
    (k₁ : List (BitVec 8) → DataRelocResResolved) (k₂ : List (BitVec 8) → DataRelocRes)
    (hk : ∀ s, DataRelocResRel pl (k₁ s) (k₂ s)) :
    DataRelocResRel pl (matchLE32AndContResResolved wVal sr k₁)
      (matchLE32AndContResFor wVal sr k₂) := by
  rcases sr with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, sr4⟩⟩⟩⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · unfold matchLE32AndContResResolved matchLE32AndContResFor
    dsimp only
    cases Nat.beq (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * b3.toFin.val))) wVal
    · trivial
    · exact hk sr4

private theorem matchLE64AndContResResolved_rel {pl : LinkPlacement} (wVal : Nat)
    (sr : List (BitVec 8))
    (k₁ : List (BitVec 8) → DataRelocResResolved) (k₂ : List (BitVec 8) → DataRelocRes)
    (hk : ∀ s, DataRelocResRel pl (k₁ s) (k₂ s)) :
    DataRelocResRel pl (matchLE64AndContResResolved wVal sr k₁)
      (matchLE64AndContResFor wVal sr k₂) := by
  rcases sr with
    _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, sr8⟩⟩⟩⟩⟩⟩⟩⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · unfold matchLE64AndContResResolved matchLE64AndContResFor
    dsimp only
    cases Nat.beq
      (b0.toFin.val + 256 * (b1.toFin.val + 256 * (b2.toFin.val + 256 * (b3.toFin.val +
       256 * (b4.toFin.val + 256 * (b5.toFin.val + 256 * (b6.toFin.val + 256 * b7.toFin.val)))))))
      wVal
    · trivial
    · exact hk sr8

private theorem fastDataRelocStep1Resolved_rel (atomSize : Nat) (pl : LinkPlacement)
    (base : BitVec 64) {cur : List RelocSite} {bs : List (BitVec 64)}
    (hrel : DataRelocsResolved pl cur bs) (off : Nat) (ar sr : List (BitVec 8)) :
    DataRelocResRel pl (fastDataRelocStep1Resolved atomSize base cur bs off ar sr)
      (fastDataRelocStep1For arm64RelocArch atomSize pl base cur off ar sr) := by
  cases hrel with
  | nil =>
    unfold fastDataRelocStep1Resolved fastDataRelocStep1For
    dsimp only
    cases (fastMatchBytes sr ar).isSome <;> trivial
  | @cons r rest b brest hb hrest =>
    have hres : b + BitVec.ofInt 64 r.addend = pl.resolveTarget r.target r.addend := by
      unfold LinkPlacement.resolveTarget; rw [hb]
    unfold fastDataRelocStep1Resolved fastDataRelocStep1For
    dsimp only
    simp only [withNat_eq, withList_eq, withBV64_eq]
    cases Nat.blt r.offset off
    · dsimp only
      cases Nat.ble atomSize r.offset
      · dsimp only
        cases fastMatchN (r.offset - off) ar sr with
        | fail => trivial
        | ok ar' sr' =>
          dsimp only
          rw [hres]
          cases r.kind with
          | abs64 =>
            cases Nat.ble (r.offset + 8) atomSize
            · trivial
            · exact matchLE64AndContResResolved_rel _ sr' _ _ fun _ =>
                ⟨rfl, rfl, rfl, rfl, hrest⟩
          | abs32 =>
            cases Nat.ble (r.offset + 4) atomSize
            · trivial
            · exact matchLE32AndContResResolved_rel _ sr' _ _ fun _ =>
                ⟨rfl, rfl, rfl, rfl, hrest⟩
          | prel32 =>
            cases Nat.ble (r.offset + 4) atomSize
            · trivial
            · dsimp only
              cases prel32InRangeBV (base + BitVec.ofNat 64 r.offset) (pl.resolveTarget r.target r.addend)
              · trivial
              · exact matchLE32AndContResResolved_rel _ sr' _ _ fun _ =>
                  ⟨rfl, rfl, rfl, rfl, hrest⟩
          | _ => trivial
      · dsimp only
        cases (fastMatchBytes sr ar).isSome <;> trivial
    · exact ⟨rfl, rfl, rfl, rfl, hrest⟩

private theorem pairDataRelocResolved_rel {pl : LinkPlacement}
    {s₁ : List RelocSite → List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResResolved}
    {s₂ : List RelocSite → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocRes}
    (hs : ∀ cur bs, DataRelocsResolved pl cur bs → ∀ off ar sr,
      DataRelocResRel pl (s₁ cur bs off ar sr) (s₂ cur off ar sr))
    {cur : List RelocSite} {bs : List (BitVec 64)}
    (hrel : DataRelocsResolved pl cur bs) (off : Nat) (ar sr : List (BitVec 8)) :
    DataRelocResRel pl (pairDataRelocResolved s₁ cur bs off ar sr)
      (pairDataRelocFor s₂ cur off ar sr) := by
  unfold pairDataRelocResolved pairDataRelocFor
  have h1 := hs cur bs hrel off ar sr
  cases h₁ : s₁ cur bs off ar sr <;> cases h₂ : s₂ cur off ar sr <;>
    rw [h₁, h₂] at h1
  all_goals try exact False.elim h1
  all_goals try trivial
  rcases h1 with ⟨rfl, rfl, rfl, rfl, hrel'⟩
  exact hs _ _ hrel' _ _ _

private theorem dataReloc2Resolved_rel     (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc2Resolved a b c bs o ar sr)     (dataReloc2For arm64RelocArch a pl b c o ar sr)     := pairDataRelocResolved_rel (fun cur bs' h' => fastDataRelocStep1Resolved_rel a pl b (cur := cur) (bs := bs') h') h o ar sr
private theorem dataReloc4Resolved_rel     (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc4Resolved a b c bs o ar sr)     (dataReloc4For arm64RelocArch a pl b c o ar sr)     := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc2Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc8Resolved_rel     (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc8Resolved a b c bs o ar sr)     (dataReloc8For arm64RelocArch a pl b c o ar sr)     := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc4Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc16Resolved_rel    (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc16Resolved a b c bs o ar sr)    (dataReloc16For arm64RelocArch a pl b c o ar sr)    := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc8Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc32Resolved_rel    (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc32Resolved a b c bs o ar sr)    (dataReloc32For arm64RelocArch a pl b c o ar sr)    := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc16Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc64Resolved_rel    (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc64Resolved a b c bs o ar sr)    (dataReloc64For arm64RelocArch a pl b c o ar sr)    := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc32Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc128Resolved_rel   (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc128Resolved a b c bs o ar sr)   (dataReloc128For arm64RelocArch a pl b c o ar sr)   := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc64Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc256Resolved_rel   (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc256Resolved a b c bs o ar sr)   (dataReloc256For arm64RelocArch a pl b c o ar sr)   := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc128Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc512Resolved_rel   (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc512Resolved a b c bs o ar sr)   (dataReloc512For arm64RelocArch a pl b c o ar sr)   := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc256Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc1024Resolved_rel  (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc1024Resolved a b c bs o ar sr)  (dataReloc1024For arm64RelocArch a pl b c o ar sr)  := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc512Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc2048Resolved_rel  (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc2048Resolved a b c bs o ar sr)  (dataReloc2048For arm64RelocArch a pl b c o ar sr)  := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc1024Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc4096Resolved_rel  (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc4096Resolved a b c bs o ar sr)  (dataReloc4096For arm64RelocArch a pl b c o ar sr)  := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc2048Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc8192Resolved_rel  (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc8192Resolved a b c bs o ar sr)  (dataReloc8192For arm64RelocArch a pl b c o ar sr)  := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc4096Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc16384Resolved_rel (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc16384Resolved a b c bs o ar sr) (dataReloc16384For arm64RelocArch a pl b c o ar sr) := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc8192Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc32768Resolved_rel (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc32768Resolved a b c bs o ar sr) (dataReloc32768For arm64RelocArch a pl b c o ar sr) := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc16384Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr
private theorem dataReloc65536Resolved_rel (a : Nat) (pl : LinkPlacement) (b : BitVec 64) {c bs} (h : DataRelocsResolved pl c bs) o ar sr : DataRelocResRel pl (dataReloc65536Resolved a b c bs o ar sr) (dataReloc65536For arm64RelocArch a pl b c o ar sr) := pairDataRelocResolved_rel (fun cur bs' h' => dataReloc32768Resolved_rel a pl b (c := cur) (bs := bs') h') h o ar sr

private theorem iterDataRelocResolved_rel {pl : LinkPlacement}
    {s₁ : List RelocSite → List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResResolved}
    {s₂ : List RelocSite → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocRes}
    (hs : ∀ cur bs, DataRelocsResolved pl cur bs → ∀ off ar sr,
      DataRelocResRel pl (s₁ cur bs off ar sr) (s₂ cur off ar sr)) :
    ∀ (n : Nat) {cur : List RelocSite} {bs : List (BitVec 64)},
      DataRelocsResolved pl cur bs → ∀ (off : Nat) (ar sr : List (BitVec 8)),
        DataRelocResRel pl (iterDataRelocResolved s₁ n cur bs off ar sr)
          (iterDataRelocFor s₂ n cur off ar sr)
  | 0, _, _, hrel, _, _, _ => ⟨rfl, rfl, rfl, rfl, hrel⟩
  | n + 1, cur, bs, hrel, off, ar, sr => by
    change DataRelocResRel pl
      (@DataRelocResResolved.rec (fun _ => DataRelocResResolved)
        DataRelocResResolved.fail DataRelocResResolved.done
        (fun c' b' o' a' s' => iterDataRelocResolved s₁ n c' b' o' a' s')
        (s₁ cur bs off ar sr))
      (@DataRelocResFor.rec RelocSite (fun _ => DataRelocRes)
        DataRelocResFor.fail DataRelocResFor.done
        (fun c' o' a' s' => iterDataRelocFor s₂ n c' o' a' s')
        (s₂ cur off ar sr))
    have h1 := hs cur bs hrel off ar sr
    cases h₁ : s₁ cur bs off ar sr <;> cases h₂ : s₂ cur off ar sr <;> rw [h₁, h₂] at h1
    all_goals try exact False.elim h1
    all_goals try trivial
    rcases h1 with ⟨rfl, rfl, rfl, rfl, hrel'⟩
    exact iterDataRelocResolved_rel hs n hrel' _ _ _

private theorem bindDataRelocResRel {pl : LinkPlacement}
    {r₁ : DataRelocResResolved} {r₂ : DataRelocRes}
    {k₁ : List RelocSite → List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocResResolved}
    {k₂ : List RelocSite → Nat → List (BitVec 8) → List (BitVec 8) → DataRelocRes}
    (hr : DataRelocResRel pl r₁ r₂)
    (hk : ∀ c bs, DataRelocsResolved pl c bs → ∀ o a s, DataRelocResRel pl (k₁ c bs o a s) (k₂ c o a s)) :
    DataRelocResRel pl
      (@DataRelocResResolved.rec (fun _ => DataRelocResResolved)
        DataRelocResResolved.fail DataRelocResResolved.done k₁ r₁)
      (@DataRelocResFor.rec RelocSite (fun _ => DataRelocRes)
        DataRelocResFor.fail DataRelocResFor.done k₂ r₂) := by
  cases r₁ <;> cases r₂ <;> first | exact False.elim hr | trivial | (rcases hr with ⟨rfl, rfl, rfl, rfl, h'⟩; exact hk _ _ h' _ _ _)

private theorem finishDataRelocResRel {pl : LinkPlacement}
    {r₁ : DataRelocResResolved} {r₂ : DataRelocRes}
    {k₁ : List RelocSite → List (BitVec 64) → Nat → List (BitVec 8) → List (BitVec 8) → Bool}
    {k₂ : List RelocSite → Nat → List (BitVec 8) → List (BitVec 8) → Bool}
    (hr : DataRelocResRel pl r₁ r₂)
    (hk : ∀ c bs, DataRelocsResolved pl c bs → ∀ o a s, k₁ c bs o a s = k₂ c o a s) :
    @DataRelocResResolved.rec (fun _ => Bool) false true k₁ r₁ =
      @DataRelocResFor.rec RelocSite (fun _ => Bool) false true k₂ r₂ := by
  cases r₁ <;> cases r₂ <;> first | exact False.elim hr | rfl | (rcases hr with ⟨rfl, rfl, rfl, rfl, h'⟩; exact hk _ _ h' _ _ _)

private theorem fastDataBytesSortedResolved_eq (atomSize : Nat) (pl : LinkPlacement)
    (base : BitVec 64) {relocs : List RelocSite} {bs : List (BitVec 64)}
    (hrel : DataRelocsResolved pl relocs bs) (off : Nat) (ar sr : List (BitVec 8)) :
    fastDataBytesSortedResolved atomSize base relocs bs off ar sr =
      fastDataBytesSorted atomSize pl base relocs off ar sr := by
  unfold fastDataBytesSortedResolved fastDataBytesSorted fastDataBytesSortedFor
  refine finishDataRelocResRel ?_ (fun _ _ h' => fastDataBytesSortedRawResolved_eq atomSize pl base h')
  refine bindDataRelocResRel (dataReloc16Resolved_rel atomSize pl base hrel off ar sr) fun _ _ h1 _ _ _ => ?_
  refine bindDataRelocResRel (dataReloc256Resolved_rel atomSize pl base h1 _ _ _) fun _ _ h2 _ _ _ => ?_
  refine bindDataRelocResRel (dataReloc4096Resolved_rel atomSize pl base h2 _ _ _) fun _ _ h3 _ _ _ => ?_
  exact iterDataRelocResolved_rel
    (fun cur bs' h' => dataReloc65536Resolved_rel atomSize pl base (c := cur) (bs := bs') h')
    256 h3 _ _ _

private theorem dropDataRelocsBeforeResolved_eq (pl : LinkPlacement) (minOff : Nat) :
    ∀ {cur : List RelocSite} {bs : List (BitVec 64)},
      DataRelocsResolved pl cur bs →
      (dropDataRelocsBeforeResolved minOff cur bs).1 = dropRelocsBefore minOff cur ∧
      DataRelocsResolved pl (dropDataRelocsBeforeResolved minOff cur bs).1
        (dropDataRelocsBeforeResolved minOff cur bs).2
  | [], [], .nil => ⟨rfl, .nil⟩
  | r :: rs, b :: brest, .cons hb hrest => by
    change (@Bool.rec (fun _ => List RelocSite × List (BitVec 64))
        (r :: rs, b :: brest) (dropDataRelocsBeforeResolved minOff rs brest) (Nat.blt r.offset minOff)).1 =
      @Bool.rec (fun _ => List RelocSite) (r :: rs) (dropRelocsBefore minOff rs) (Nat.blt r.offset minOff) ∧
      DataRelocsResolved pl
        (@Bool.rec (fun _ => List RelocSite × List (BitVec 64))
          (r :: rs, b :: brest) (dropDataRelocsBeforeResolved minOff rs brest) (Nat.blt r.offset minOff)).1
        (@Bool.rec (fun _ => List RelocSite × List (BitVec 64))
          (r :: rs, b :: brest) (dropDataRelocsBeforeResolved minOff rs brest) (Nat.blt r.offset minOff)).2
    cases Nat.blt r.offset minOff
    · exact ⟨rfl, .cons hb hrest⟩
    · exact dropDataRelocsBeforeResolved_eq pl minOff hrest

private theorem findDataRelocResolvedAt_eq (pl : LinkPlacement) (off : Nat) :
    ∀ {cur : List RelocSite} {bs : List (BitVec 64)},
      DataRelocsResolved pl cur bs →
      match findDataRelocResolvedAt off cur bs, relocSiteAt cur off with
      | none, none => True
      | some (r₁, b), some r₂ => r₁ = r₂ ∧ pl.targetBase r₂.target = b
      | _, _ => False
  | [], [], .nil => trivial
  | r :: rs, b :: brest, .cons hb hrest => by
    change match @Bool.rec (fun _ => Option (RelocSite × BitVec 64))
        (findDataRelocResolvedAt off rs brest) (some (r, b)) (Nat.beq r.offset off),
        relocSiteAt (r :: rs) off with
      | none, none => True
      | some (r₁, b), some r₂ => r₁ = r₂ ∧ pl.targetBase r₂.target = b
      | _, _ => False
    unfold relocSiteAt
    simp only [List.find?_cons]
    have hbeq : (r.offset == off) = Nat.beq r.offset off := rfl
    rw [hbeq]
    cases Nat.beq r.offset off
    · exact findDataRelocResolvedAt_eq pl off hrest
    · exact ⟨rfl, hb⟩

private theorem fastDataBytesLoopResolved_eq (atomSize : Nat) (pl : LinkPlacement)
    (base : BitVec 64) :
    ∀ (fuel off : Nat) {cur : List RelocSite} {bs : List (BitVec 64)}
      (ar sr : List (BitVec 8)),
      DataRelocsResolved pl cur bs →
      fastDataBytesLoopResolved atomSize base fuel off cur bs ar sr =
        fastDataBytesLoop atomSize pl base fuel off cur ar sr
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, off, cur, bs, ar, sr, hrel => by
    change fastDataBytesLoopStepResolved atomSize base
      (fastDataBytesLoopResolved atomSize base fuel) off cur bs ar sr =
      fastDataBytesLoopStep atomSize pl base
      (fastDataBytesLoop atomSize pl base fuel) off cur ar sr
    unfold fastDataBytesLoopStepResolved fastDataBytesLoopStep fastDataBytesLoopStepFor
    cases Nat.ble atomSize off
    · dsimp only
      simp only [withList_eq, withNat_eq, withBV64_eq]
      obtain ⟨hdrop_eq, hdrop_rel⟩ := dropDataRelocsBeforeResolved_eq pl off hrel
      have hfind := findDataRelocResolvedAt_eq pl off hdrop_rel
      rw [hdrop_eq] at hdrop_rel hfind ⊢
      change match findDataRelocResolvedAt off (dropRelocsBefore off cur)
          (dropDataRelocsBeforeResolved off cur bs).2,
          relocSiteAtFor arm64RelocArch (dropRelocsBeforeFor arm64RelocArch off cur) off with
        | none, none => True
        | some (r₁, b), some r₂ => r₁ = r₂ ∧ pl.targetBase r₂.target = b
        | _, _ => False at hfind
      cases hf1 : findDataRelocResolvedAt off (dropRelocsBefore off cur)
          (dropDataRelocsBeforeResolved off cur bs).2 with
      | none =>
        cases hf2 : relocSiteAtFor arm64RelocArch (dropRelocsBeforeFor arm64RelocArch off cur) off with
        | none =>
          dsimp only
          congr 1
          exact fastDataBytesLoopResolved_eq atomSize pl base fuel (off + 1) _ _ hdrop_rel
        | some _ => rw [hf1, hf2] at hfind; exact False.elim hfind
      | some p =>
        cases hf2 : relocSiteAtFor arm64RelocArch (dropRelocsBeforeFor arm64RelocArch off cur) off with
        | none => rw [hf1, hf2] at hfind; exact False.elim hfind
        | some r₂ =>
          rw [hf1, hf2] at hfind
          rcases p with ⟨r₁, b⟩
          rcases hfind with ⟨rfl, hb⟩
          have hres : b + BitVec.ofInt 64 r₁.addend = pl.resolveTarget r₁.target r₁.addend := by
            unfold LinkPlacement.resolveTarget; rw [hb]
          dsimp only
          rw [hres]
          cases r₁.kind with
          | abs64 =>
            dsimp only
            rw [fastDataBytesLoopResolved_eq atomSize pl base fuel (off + 8) _ _ hdrop_rel]
          | abs32 =>
            dsimp only
            rw [fastDataBytesLoopResolved_eq atomSize pl base fuel (off + 4) _ _ hdrop_rel]
          | prel32 =>
            dsimp only
            rw [fastDataBytesLoopResolved_eq atomSize pl base fuel (off + 4) _ _ hdrop_rel]
          | _ => rfl
    · rfl

private theorem fastDataAtomRealizesSliceResolved_eq {atom : ObjDataAtom} {pl : LinkPlacement}
    {base : BitVec 64} {bases : List (BitVec 64)} {slice : List (BitVec 8)}
    (hbase : pl.atomAddr atom.id = base)
    (hrel : DataRelocsResolved pl atom.relocs bases) :
    fastDataAtomRealizesSliceResolved base atom bases slice =
      fastDataAtomRealizesSlice atom pl slice := by
  unfold fastDataAtomRealizesSliceResolved fastDataAtomRealizesSlice
    fastDataAtomRealizesSliceFor fastDataAtomRealizesSliceWithBaseFor
  simp only [withBV64_eq, withNat_eq]
  change _ = _
  rw [hbase]
  cases Nat.beq (fastLenBytes atom.bytes) atom.size && fastRelocsNonDec atom.relocs
  · simp only [Bool.cond_false]
    rw [fastDataBytesLoopResolved_eq atom.size pl base atom.size 0 atom.bytes slice hrel]
  · simp only [Bool.cond_true]
    rw [fastDataBytesSortedResolved_eq atom.size pl base hrel 0 atom.bytes slice]

/-- Soundness of direct resolved data-atom checking (`dataAtomRealizesSlice`). -/
theorem fastDataAtomRealizesSlice_of_resolved {atom : ObjDataAtom} {pl : LinkPlacement}
    {base : BitVec 64} {bases : List (BitVec 64)} {slice : List (BitVec 8)}
    (hbase : pl.atomAddr atom.id = base)
    (hrel : DataRelocsResolved pl atom.relocs bases)
    (h : fastDataAtomRealizesSliceResolved base atom bases slice = true) :
    dataAtomRealizesSlice atom pl slice = true := by
  rw [fastDataAtomRealizesSliceResolved_eq hbase hrel] at h
  exact fastDataAtomRealizesSlice_sound h

/-- Soundness of direct resolved `PT_LOAD`-witnessed ROData checking. -/
theorem fastCheckRODataAtomWithLoads_of_resolved {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : ObjDataAtom} {pl : LinkPlacement}
    {base : BitVec 64} {bases : List (BitVec 64)} {slice : List (BitVec 8)}
    (hbase : pl.atomAddr atom.id = base)
    (hrel : DataRelocsResolved pl atom.relocs bases)
    (h : fastCheckRODataAtomWithLoadsResolved loads fileOff base atom bases slice = true) :
    checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true := by
  have h1 : fastCheckRODataAtomWithLoads loads fileOff atom pl slice = true := by
    unfold fastCheckRODataAtomWithLoads fastCheckRODataAtomWithLoadsFor
    unfold fastCheckRODataAtomWithLoadsResolved at h
    simp only [withBV64_eq]
    rw [hbase]
    have heq := fastDataAtomRealizesSliceResolved_eq (slice := slice) hbase hrel
    unfold fastDataAtomRealizesSlice fastDataAtomRealizesSliceFor at heq
    simp only [withBV64_eq] at heq
    rw [hbase] at heq
    rw [← heq]
    exact h
  exact fastCheckRODataAtomWithLoads_sound hv h1

/-- Soundness of direct resolved header-scanning ROData checking. -/
theorem fastCheckPhdrSliceRODataAtom_of_resolved {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    {base : BitVec 64} {bases : List (BitVec 64)} {slice : List (BitVec 8)}
    (hbase : pl.atomAddr atom.id = base)
    (hrel : DataRelocsResolved pl atom.relocs bases)
    (h : fastCheckPhdrSliceRODataAtomResolved hdrBytes fileOff base atom bases slice = true) :
    checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true := by
  have h1 : fastCheckPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true := by
    unfold fastCheckPhdrSliceRODataAtom fastCheckPhdrSliceRODataAtomFor
    unfold fastCheckPhdrSliceRODataAtomResolved at h
    simp only [withNat_eq, withBV64_eq] at h ⊢
    rw [hbase]
    have heq := fastDataAtomRealizesSliceResolved_eq (slice := slice) hbase hrel
    unfold fastDataAtomRealizesSlice fastDataAtomRealizesSliceFor at heq
    simp only [withBV64_eq] at heq
    rw [hbase] at heq
    rw [← heq]
    exact h
  exact fastCheckPhdrSliceRODataAtom_sound h1

/-! ### 5.3 Direct Resolved Code-Atom Checker (`ResolvedCodeReloc` & `CodeRelocsResolvedAdj`) -/

/-- Whether `k` is a plain direct code relocation (not a branch26, GOT/TLS-IE, or relaxable
    2-instruction pair head). -/
@[expose] def isPlainCodeReloc (k : Arm64.Obj.RelocKind) : Bool :=
  !(isBranch26Kind k || isGotRelocKind k || isRelaxPairHeadKind k)

/-- Whether the immediately following relocation in `rs` sits at `off + 4`. -/
@[expose] def hasAdjPartner (off : Nat) : List RelocSite → Bool
  | [] => false
  | r' :: _ => Nat.beq r'.offset (off + 4)

/-- Target-equality obligation between a relaxable pair head `r` and its `+4` successor in `rs`. -/
@[expose] def adjTargetEqOk (r : RelocSite) (rs : List RelocSite) (sn : Bool) : Prop :=
  match isRelaxPairHeadKind r.kind, rs with
  | true, r' :: _ =>
    match Nat.beq r'.offset (r.offset + 4) with
    | true => (r.target == r'.target) = sn
    | false => True
  | _, _ => True

/-- Compact per-site pre-resolved placement data for an AArch64 code relocation. -/
inductive ResolvedCodeReloc where
  /-- Non-weak, non-veneered, non-GOT relocation with `sameNext = false` (covers `addLo12`,
      `ldst*Lo12`, defined non-veneered `call26`/`jump26`, unpaired or differing-target `adrpHi21`,
      and all other direct relocations). -/
  | plain (targetBase : BitVec 64)
  /-- Relaxable `adrpHi21` whose `+4` partner targets the same `TargetRef` (`sameNext = true`). -/
  | relaxSame (targetBase : BitVec 64)
  /-- Direct branch (`call26`/`jump26`) with explicit `undefWeak` or `veneer`. -/
  | branch (targetBase : BitVec 64) (undefWeak : Bool) (veneer : Option (BitVec 64))
  /-- GOT or TLS-IE relocation with explicit `gotSlot` and `sameNext`. -/
  | got (targetBase : BitVec 64) (gotSlot : BitVec 64) (sameNext : Bool)

@[expose] def ResolvedCodeReloc.targetBase : ResolvedCodeReloc → BitVec 64
  | .plain b => b
  | .relaxSame b => b
  | .branch b _ _ => b
  | .got b _ _ => b

@[expose] def ResolvedCodeReloc.undefWeak : ResolvedCodeReloc → Bool
  | .branch _ uw _ => uw
  | _ => false

@[expose] def ResolvedCodeReloc.veneer : ResolvedCodeReloc → Option (BitVec 64)
  | .branch _ _ v => v
  | _ => none

@[expose] def ResolvedCodeReloc.gotSlot : ResolvedCodeReloc → BitVec 64
  | .got _ g _ => g
  | _ => 0#64

@[expose] def ResolvedCodeReloc.sameNext : ResolvedCodeReloc → Bool
  | .relaxSame _ => true
  | .got _ _ sn => sn
  | _ => false

@[expose] def ResolvedCodeReloc.hasActiveVeneer : ResolvedCodeReloc → Bool
  | .branch _ false (some _) => true
  | _ => false

/-- Compact inductive proof that every relocation site in `rs` agrees with its pre-resolved
    entry in `ms` under `pl` (for strictly-ascending `relocsStrictAsc4` code relocations). -/
inductive CodeRelocsResolvedAdj (id : AtomId) (pl : LinkPlacement) :
    List RelocSite → List ResolvedCodeReloc → Prop where
  | nil : CodeRelocsResolvedAdj id pl [] []
  | plain {r : RelocSite} {rs : List RelocSite} {b : BitVec 64} {ms : List ResolvedCodeReloc}
      (hk : isPlainCodeReloc r.kind = true)
      (htgt : pl.targetBase r.target = b)
      (hrest : CodeRelocsResolvedAdj id pl rs ms) :
      CodeRelocsResolvedAdj id pl (r :: rs) (.plain b :: ms)
  | callDef {r : RelocSite} {rs : List RelocSite} {b : BitVec 64} {ms : List ResolvedCodeReloc}
      (hk : isBranch26Kind r.kind = true)
      (htgt : pl.targetBase r.target = b)
      (hwk : pl.isUndefWeakTarget r.target = false)
      (hven : pl.veneerAt id r.offset = none)
      (hrest : CodeRelocsResolvedAdj id pl rs ms) :
      CodeRelocsResolvedAdj id pl (r :: rs) (.plain b :: ms)
  | branch {r : RelocSite} {rs : List RelocSite} {b : BitVec 64}
      {uw : Bool} {ven : Option (BitVec 64)} {ms : List ResolvedCodeReloc}
      (hk : isBranch26Kind r.kind = true)
      (htgt : pl.targetBase r.target = b)
      (hwk : pl.isUndefWeakTarget r.target = uw)
      (hven : pl.veneerAt id r.offset = ven)
      (hrest : CodeRelocsResolvedAdj id pl rs ms) :
      CodeRelocsResolvedAdj id pl (r :: rs) (.branch b uw ven :: ms)
  | adrpSame {r r' : RelocSite} {rs : List RelocSite} {b : BitVec 64}
      {m' : ResolvedCodeReloc} {ms : List ResolvedCodeReloc}
      (hk : r.kind = .adrpHi21)
      (htgt : pl.targetBase r.target = b)
      (heq : r.target = r'.target)
      (hrest : CodeRelocsResolvedAdj id pl (r' :: rs) (m' :: ms)) :
      CodeRelocsResolvedAdj id pl (r :: r' :: rs) (.relaxSame b :: m' :: ms)
  | adrpNoPair {r : RelocSite} {rs : List RelocSite} {b : BitVec 64} {ms : List ResolvedCodeReloc}
      (hk : r.kind = .adrpHi21)
      (htgt : pl.targetBase r.target = b)
      (hno : hasAdjPartner r.offset rs = false)
      (hrest : CodeRelocsResolvedAdj id pl rs ms) :
      CodeRelocsResolvedAdj id pl (r :: rs) (.plain b :: ms)
  | adrpDiff {r r' : RelocSite} {rs : List RelocSite} {b : BitVec 64}
      {m' : ResolvedCodeReloc} {ms : List ResolvedCodeReloc}
      (hk : r.kind = .adrpHi21)
      (htgt : pl.targetBase r.target = b)
      (hne : (r.target == r'.target) = false)
      (hrest : CodeRelocsResolvedAdj id pl (r' :: rs) (m' :: ms)) :
      CodeRelocsResolvedAdj id pl (r :: r' :: rs) (.plain b :: m' :: ms)
  | got {r : RelocSite} {rs : List RelocSite} {b g : BitVec 64} {sn : Bool}
      {ms : List ResolvedCodeReloc}
      (hk : isGotRelocKind r.kind = true)
      (htgt : pl.targetBase r.target = b)
      (hgot : pl.gotSlot r.target = g)
      (hnext : adjTargetEqOk r rs sn)
      (hrest : CodeRelocsResolvedAdj id pl rs ms) :
      CodeRelocsResolvedAdj id pl (r :: rs) (.got b g sn :: ms)

@[expose] def fastSingleRelocRealizesWordResolved (pc : BitVec 64) (w0 wElf : BitVec 32)
    (r : RelocSite) (m : ResolvedCodeReloc) : Bool :=
  match r.kind with
  | .call26 | .jump26 =>
    if m.undefWeak then
      wElf == Arm64.Obj.branchWord w0 pc (pc + 4#64) || wElf == nopWord
    else
      withBV64 (m.veneer.getD (m.targetBase + BitVec.ofInt 64 r.addend)) fun dest =>
      branchInRangeBV pc dest && wElf == Arm64.Obj.branchWord w0 pc dest
  | .adrpHi21 =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    adrpInRangeBV pc t && wElf == Arm64.Obj.adrpWord w0 pc t
  | .adrpHi21Nc =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    wElf == Arm64.Obj.adrpWord w0 pc t
  | .addLo12 | .ldst8Lo12 =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    wElf == Arm64.Obj.lo12Word 0 w0 t
  | .ldst16Lo12 =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    lo12AlignedBV 1 t && wElf == Arm64.Obj.lo12Word 1 w0 t
  | .ldst32Lo12 =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    lo12AlignedBV 2 t && wElf == Arm64.Obj.lo12Word 2 w0 t
  | .ldst64Lo12 =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    lo12AlignedBV 3 t && wElf == Arm64.Obj.lo12Word 3 w0 t
  | .ldst128Lo12 =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    lo12AlignedBV 4 t && wElf == Arm64.Obj.lo12Word 4 w0 t
  | .condbr19 | .ldPrelLo19 =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    imm19InRangeBV pc t && wElf == Arm64.Obj.imm19Word w0 pc t
  | .tstbr14 =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    tstbr14InRangeBV pc t && wElf == Arm64.Obj.tstbr14Word w0 pc t
  | .adrPrelLo21 =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    adrInRangeBV pc t && wElf == Arm64.Obj.adrWord w0 pc t
  | .prel32 =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    prel32InRangeBV pc t && wElf == (t - pc).setWidth 32
  | .adrGotPage =>
    withBV64 m.gotSlot fun g =>
    adrpInRangeBV pc g && wElf == Arm64.Obj.adrpWord w0 pc g
  | .ld64GotLo12Nc =>
    withBV64 m.gotSlot fun g =>
    lo12AlignedBV 3 g && wElf == Arm64.Obj.lo12Word 3 w0 g
  | .tlsieAdrGottprelPage21 =>
    withBV64 m.gotSlot fun g =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    (g != 0#64 && adrpInRangeBV pc g && wElf == Arm64.Obj.adrpWord w0 pc g) ||
      (tlsIeInRangeBV t && wElf == Arm64.Obj.tlsieMovzWord w0 t)
  | .tlsieLd64GottprelLo12Nc =>
    withBV64 m.gotSlot fun g =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    (g != 0#64 && lo12AlignedBV 3 g && wElf == Arm64.Obj.lo12Word 3 w0 g) ||
      (tlsIeInRangeBV t && wElf == Arm64.Obj.tlsieMovkWord w0 t)
  | .abs64 | .abs32 =>
    false
  | other =>
    withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
    wElf == patchRelocWord other w0 pc t

@[expose] def stepRelocPairResolved (pc : BitVec 64)
    (w0 wElf0 w1 wElf1 : BitVec 32) (r : RelocSite) (m : ResolvedCodeReloc)
    (r2Opt : Option RelocSite) (on8 : Unit → Bool) (on4 : Unit → Bool) : Bool :=
  @Bool.rec (fun _ => Bool)
    (@Bool.rec (fun _ => Bool) false (on4 ()) (fastSingleRelocRealizesWordResolved pc w0 wElf0 r m))
    (@Option.rec RelocSite (fun _ => Bool)
      (@Bool.rec (fun _ => Bool) false (on4 ()) (fastSingleRelocRealizesWordResolved pc w0 wElf0 r m))
      (fun r2 =>
        let rd := w0 &&& 0x1f#32
        match r.kind with
        | .adrpHi21 =>
          if r2.kind == .addLo12 &&
             r.addend == r2.addend &&
             isAdrpWord w0 &&
             isAdrpWord (0x90000000#32 ||| rd) &&
             isAddImm64Word w1 &&
             rd == (w1 &&& 0x1f#32) &&
             rd == ((w1 >>> 5) &&& 0x1f#32) &&
             rd != 0x1f#32 then
            withBV64 (m.targetBase + BitVec.ofInt 64 r.addend) fun t =>
            let unrelaxed :=
              adrpInRangeBV pc t &&
              wElf0 == Arm64.Obj.adrpWord w0 pc t &&
              wElf1 == Arm64.Obj.lo12Word 0 w1 t
            let relaxed :=
              adrInRangeBV (pc + 4#64) t &&
              wElf0 == nopWord &&
              wElf1 == Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) t
            @Bool.rec (fun _ => Bool) false (on8 ()) (unrelaxed || relaxed)
          else
            @Bool.rec (fun _ => Bool) false (on4 ()) (fastSingleRelocRealizesWordResolved pc w0 wElf0 r m)
        | .adrGotPage =>
          if r.addend == 0 &&
             r2.kind == .ld64GotLo12Nc &&
             r2.addend == 0 &&
             isAdrpWord w0 &&
             Arm64.Obj.isLdr64UnsignedWord w1 &&
             rd == (w1 &&& 0x1f#32) &&
             rd == ((w1 >>> 5) &&& 0x1f#32) &&
             rd != 0x1f#32 then
            let unrelaxedGot :=
              withBV64 m.gotSlot fun g =>
              adrpInRangeBV pc g &&
              lo12AlignedBV 3 g &&
              wElf0 == Arm64.Obj.adrpWord w0 pc g &&
              wElf1 == Arm64.Obj.lo12Word 3 w1 g
            let relaxedGot :=
              withBV64 m.targetBase fun s =>
              (adrpInRangeBV pc s &&
                wElf0 == Arm64.Obj.adrpWord w0 pc s &&
                wElf1 == Arm64.Obj.lo12Word 0 (Arm64.Obj.ldrToAddWord w1) s) ||
              (adrInRangeBV (pc + 4#64) s &&
                wElf0 == nopWord &&
                wElf1 == Arm64.Obj.adrWord (adrTemplate rd) (pc + 4#64) s)
            @Bool.rec (fun _ => Bool) false (on8 ()) (unrelaxedGot || relaxedGot)
          else
            @Bool.rec (fun _ => Bool) false (on4 ()) (fastSingleRelocRealizesWordResolved pc w0 wElf0 r m)
        | .tlsieAdrGottprelPage21 =>
          if r.addend == 0 &&
             r2.kind == .tlsieLd64GottprelLo12Nc &&
             r2.addend == 0 &&
             isAdrpWord w0 &&
             Arm64.Obj.isLdr64UnsignedWord w1 &&
             rd == (w1 &&& 0x1f#32) &&
             rd == ((w1 >>> 5) &&& 0x1f#32) &&
             rd != 0x1f#32 then
            let unrelaxedTlsIe :=
              withBV64 m.gotSlot fun g =>
              g != 0#64 &&
              adrpInRangeBV pc g &&
              lo12AlignedBV 3 g &&
              wElf0 == Arm64.Obj.adrpWord w0 pc g &&
              wElf1 == Arm64.Obj.lo12Word 3 w1 g
            let relaxedTlsIe :=
              withBV64 m.targetBase fun s =>
              tlsIeInRangeBV s &&
              wElf0 == Arm64.Obj.tlsieMovzWord w0 s &&
              wElf1 == Arm64.Obj.tlsieMovkWord w1 s
            @Bool.rec (fun _ => Bool) false (on8 ()) (unrelaxedTlsIe || relaxedTlsIe)
          else
            @Bool.rec (fun _ => Bool) false (on4 ()) (fastSingleRelocRealizesWordResolved pc w0 wElf0 r m)
        | _ =>
          @Bool.rec (fun _ => Bool) false (on4 ()) (fastSingleRelocRealizesWordResolved pc w0 wElf0 r m))
      r2Opt)
    m.sameNext

@[expose] def processCodeRelocAtResolved (base : BitVec 64)
    (ih : Nat → Nat → List RelocSite → List ResolvedCodeReloc →
          List (BitVec 8) → List (BitVec 8) → Bool)
    (m off : Nat) (r : RelocSite) (rest : List RelocSite)
    (mr : ResolvedCodeReloc) (mrest : List ResolvedCodeReloc)
    (cs es : List (BitVec 8)) : Bool :=
  @Nat.rec (fun _ => Bool)
    (withBV64 (base + BitVec.ofNat 64 off) fun pc =>
     withBV32 (headWord4 cs) fun w0 =>
     withBV32 (headWord4 es) fun wElf0 =>
     fastSingleRelocRealizesWordResolved pc w0 wElf0 r mr)
    (fun k' _ =>
      withBV64 (base + BitVec.ofNat 64 off) fun pc =>
      withList (drop4B cs) fun cs4 =>
      withList (drop4B es) fun es4 =>
      withNat (off + 4) fun off4 =>
      withBV32 (headWord4 cs) fun w0 =>
      withBV32 (headWord4 es) fun wElf0 =>
      withBV32 (headWord4 cs4) fun w1 =>
      withBV32 (headWord4 es4) fun wElf1 =>
      stepRelocPairResolved pc w0 wElf0 w1 wElf1 r mr (headRelocAt off4 rest)
        (fun () =>
          withList (drop4B cs4) fun cs8 =>
          withList (drop4B es4) fun es8 =>
          withNat (off + 8) fun off8 =>
          ih k' off8 (drop1 rest) (drop1 mrest) cs8 es8)
        (fun () => ih (k' + 1) off4 rest mrest cs4 es4))
    m

@[expose] def fastCodeWordsSortedResolvedStep (base : BitVec 64)
    (ih : Nat → Nat → List RelocSite → List ResolvedCodeReloc →
          List (BitVec 8) → List (BitVec 8) → Bool)
    (wordsRem off : Nat) (cur : List RelocSite) (res : List ResolvedCodeReloc)
    (cs es : List (BitVec 8)) : Bool :=
  @Nat.rec (fun _ => Bool) true
    (fun m _ =>
      @List.rec RelocSite (fun _ => Bool)
        (fastMatchBytes es cs).isSome
        (fun r rest _ =>
          @List.rec ResolvedCodeReloc (fun _ => Bool)
            false
            (fun mr mrest _ =>
              withNat r.offset fun roff =>
              @Bool.rec (fun _ => Bool)
                (withNat (roff - off) fun gap =>
                  @MatchNRes.rec (fun _ => Bool) false
                    (fun cs' es' =>
                      withNat (m - gap / 4) fun m' =>
                      processCodeRelocAtResolved base ih m' roff r rest mr mrest cs' es')
                    (fastMatchN gap cs es))
                (processCodeRelocAtResolved base ih m off r rest mr mrest cs es)
                (Nat.beq roff off))
            res)
        cur)
    wordsRem

/-- Sorted-relocation `O(|atom| + |relocs|)` gap-jumping resolved code-word checker compiled
    directly to `Nat.rec` + `List.rec` + `Bool.rec` + `fastMatchN` (`O(|relocs|)` outer steps,
    zero `LinkPlacement` lookups, zero `TargetRef` BEq). -/
@[expose] def fastCodeWordsSortedResolved (base : BitVec 64) :
    Nat → Nat → Nat → List RelocSite → List ResolvedCodeReloc →
    List (BitVec 8) → List (BitVec 8) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → List RelocSite → List ResolvedCodeReloc →
      List (BitVec 8) → List (BitVec 8) → Bool)
    (fun wordsRem _ _ _ _ _ => Nat.beq wordsRem 0)
    (fun _ ih => fastCodeWordsSortedResolvedStep base ih)

@[expose] def fastCodeAtomRealizesSliceResolvedWithBaseAndLen (base : BitVec 64) (cLen : Nat)
    (atom : CodeAtom) (res : List ResolvedCodeReloc) (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes slice) fun sLen =>
  withNat (cLen / 4) fun nWords =>
  let align := Nat.max atom.align 4
  cLen % 4 == 0 &&
  sLen == cLen &&
  base.toNat % align == 0 &&
  decide (base.toNat + cLen ≤ 2 ^ 48) &&
  atom.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ cLen)) &&
  relocsStrictAsc4 atom.relocs &&
  fastCodeWordsSortedResolved base nWords nWords 0 atom.relocs res atom.bytes slice

/-- Direct resolved-relocation code-atom realization checker. -/
@[expose] def fastCodeAtomRealizesSliceResolved (base : BitVec 64) (atom : CodeAtom)
    (res : List ResolvedCodeReloc) (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes atom.bytes) fun cLen =>
  fastCodeAtomRealizesSliceResolvedWithBaseAndLen base cLen atom res slice

/-- Direct resolved-relocation `PT_LOAD`-witnessed code-atom checker. -/
@[expose] def fastCheckCodeAtomWithLoadsResolved (loads : List ParsedPtLoad) (fileOff : Nat)
    (base : BitVec 64) (atom : CodeAtom) (res : List ResolvedCodeReloc)
    (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes atom.bytes) fun cLen =>
  !res.any ResolvedCodeReloc.hasActiveVeneer &&
  loads.any (parsedEntryMapsFileSlice fileOff base cLen 5 2) &&
  fastCodeAtomRealizesSliceResolvedWithBaseAndLen base cLen atom res slice

/-- Direct resolved-relocation header-scanning code-atom checker. -/
@[expose] def fastCheckPhdrSliceCodeAtomResolved (hdrBytes : List (BitVec 8)) (fileOff : Nat)
    (base : BitVec 64) (atom : CodeAtom) (res : List ResolvedCodeReloc)
    (slice : List (BitVec 8)) : Bool :=
  withNat (Arm64.Process.listReadU16LE hdrBytes 56) fun ePhnum =>
  withNat (fastLenBytes atom.bytes) fun cLen =>
  !res.any ResolvedCodeReloc.hasActiveVeneer &&
  fastPhdrMapsFileSlice hdrBytes ePhnum fileOff base cLen 5 2 &&
  fastCodeAtomRealizesSliceResolvedWithBaseAndLen base cLen atom res slice

private structure ResolvedSiteAgree (atomId : AtomId) (pl : LinkPlacement)
    (r : RelocSite) (rs : List RelocSite) (m : ResolvedCodeReloc) : Prop where
  targetBase_eq : pl.targetBase r.target = m.targetBase
  undefWeak_eq : isBranch26Kind r.kind = true → pl.isUndefWeakTarget r.target = m.undefWeak
  veneer_eq : isBranch26Kind r.kind = true → pl.veneerAt atomId r.offset = m.veneer
  gotSlot_eq : isGotRelocKind r.kind = true → pl.gotSlot r.target = m.gotSlot
  sameNext_eq : adjTargetEqOk r rs m.sameNext

private theorem codeRelocsResolvedAdj_head {atomId : AtomId} {pl : LinkPlacement}
    {r : RelocSite} {rs : List RelocSite} {m : ResolvedCodeReloc} {ms : List ResolvedCodeReloc}
    (h : CodeRelocsResolvedAdj atomId pl (r :: rs) (m :: ms)) :
    ResolvedSiteAgree atomId pl r rs m ∧ CodeRelocsResolvedAdj atomId pl rs ms := by
  cases h with
  | plain hk htgt hrest =>
    refine ⟨⟨htgt, ?_, ?_, ?_, ?_⟩, hrest⟩
    · intro hb; simp [isPlainCodeReloc, hb] at hk
    · intro hb; simp [isPlainCodeReloc, hb] at hk
    · intro hg; simp [isPlainCodeReloc, hg] at hk
    · unfold adjTargetEqOk
      have hnr : isRelaxPairHeadKind r.kind = false := by
        cases h' : isRelaxPairHeadKind r.kind
        · rfl
        · simp [isPlainCodeReloc, h'] at hk
      simp [hnr]
  | callDef hk htgt hwk hven hrest =>
    refine ⟨⟨htgt, fun _ => hwk, fun _ => hven, ?_, ?_⟩, hrest⟩
    · intro hg; cases hrk : r.kind <;> simp [isBranch26Kind, isGotRelocKind, hrk] at hk hg
    · unfold adjTargetEqOk
      have hnr : isRelaxPairHeadKind r.kind = false := by
        cases hrk : r.kind <;> simp [isBranch26Kind, isRelaxPairHeadKind, hrk] at hk ⊢
      simp [hnr]
  | branch hk htgt hwk hven hrest =>
    refine ⟨⟨htgt, fun _ => hwk, fun _ => hven, ?_, ?_⟩, hrest⟩
    · intro hg; cases hrk : r.kind <;> simp [isBranch26Kind, isGotRelocKind, hrk] at hk hg
    · unfold adjTargetEqOk
      have hnr : isRelaxPairHeadKind r.kind = false := by
        cases hrk : r.kind <;> simp [isBranch26Kind, isRelaxPairHeadKind, hrk] at hk ⊢
      simp [hnr]
  | adrpSame hk htgt heq hrest =>
    refine ⟨⟨htgt, ?_, ?_, ?_, ?_⟩, hrest⟩
    · intro hb; simp [isBranch26Kind, hk] at hb
    · intro hb; simp [isBranch26Kind, hk] at hb
    · intro hg; simp [isGotRelocKind, hk] at hg
    · unfold adjTargetEqOk
      simp only [hk, isRelaxPairHeadKind, ResolvedCodeReloc.sameNext]
      cases Nat.beq _ (r.offset + 4)
      · trivial
      · exact targetRef_beq_of_eq heq
  | adrpNoPair hk htgt hno hrest =>
    refine ⟨⟨htgt, ?_, ?_, ?_, ?_⟩, hrest⟩
    · intro hb; simp [isBranch26Kind, hk] at hb
    · intro hb; simp [isBranch26Kind, hk] at hb
    · intro hg; simp [isGotRelocKind, hk] at hg
    · unfold adjTargetEqOk
      simp only [hk, isRelaxPairHeadKind]
      cases rs with
      | nil => trivial
      | cons r' rs' =>
        simp only [hasAdjPartner] at hno
        simp [hno]
  | adrpDiff hk htgt hne hrest =>
    refine ⟨⟨htgt, ?_, ?_, ?_, ?_⟩, hrest⟩
    · intro hb; simp [isBranch26Kind, hk] at hb
    · intro hb; simp [isBranch26Kind, hk] at hb
    · intro hg; simp [isGotRelocKind, hk] at hg
    · unfold adjTargetEqOk
      simp only [hk, isRelaxPairHeadKind, ResolvedCodeReloc.sameNext]
      cases Nat.beq _ (r.offset + 4)
      · trivial
      · exact hne
  | got hk htgt hgot hnext hrest =>
    refine ⟨⟨htgt, ?_, ?_, fun _ => hgot, hnext⟩, hrest⟩
    · intro hb; cases hrk : r.kind <;> simp [isBranch26Kind, isGotRelocKind, hrk] at hk hb
    · intro hb; cases hrk : r.kind <;> simp [isBranch26Kind, isGotRelocKind, hrk] at hk hb

private theorem codeRelocsResolvedAdj_nil_right {atomId : AtomId} {pl : LinkPlacement}
    {r : RelocSite} {rs : List RelocSite}
    (h : CodeRelocsResolvedAdj atomId pl (r :: rs) []) : False := by
  cases h

private theorem fastSingleRelocRealizesWordResolved_eq {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf : BitVec 32}
    {r : RelocSite} {rs : List RelocSite} {m : ResolvedCodeReloc}
    (hoff : r.offset = off) (ha : ResolvedSiteAgree atomId pl r rs m) :
    fastSingleRelocRealizesWordResolved pc w0 wElf r m =
      fastSingleRelocRealizesWord atomId pl pc off w0 wElf r := by
  have hres : m.targetBase + BitVec.ofInt 64 r.addend = pl.resolveTarget r.target r.addend := by
    unfold LinkPlacement.resolveTarget; rw [ha.targetBase_eq]
  unfold fastSingleRelocRealizesWordResolved fastSingleRelocRealizesWord
  cases hk : r.kind with
  | call26 =>
    have hwk := ha.undefWeak_eq (by simp [isBranch26Kind, hk])
    have hven := ha.veneer_eq (by simp [isBranch26Kind, hk])
    rw [hoff] at hven
    simp only [hwk, hven, hres]
  | jump26 =>
    have hwk := ha.undefWeak_eq (by simp [isBranch26Kind, hk])
    have hven := ha.veneer_eq (by simp [isBranch26Kind, hk])
    rw [hoff] at hven
    simp only [hwk, hven, hres]
  | adrGotPage =>
    have hgot := ha.gotSlot_eq (by simp [isGotRelocKind, hk])
    simp only [hgot]
  | ld64GotLo12Nc =>
    have hgot := ha.gotSlot_eq (by simp [isGotRelocKind, hk])
    simp only [hgot]
  | tlsieAdrGottprelPage21 =>
    have hgot := ha.gotSlot_eq (by simp [isGotRelocKind, hk])
    simp only [hgot, hres]
  | tlsieLd64GottprelLo12Nc =>
    have hgot := ha.gotSlot_eq (by simp [isGotRelocKind, hk])
    simp only [hgot, hres]
  | abs64 | abs32 => rfl
  | _ => simp only [hres]

private theorem stepRelocPairResolved_eq {atomId : AtomId} {pl : LinkPlacement}
    {pc : BitVec 64} {off : Nat} {w0 wElf0 w1 wElf1 : BitVec 32}
    {r : RelocSite} {rest : List RelocSite} {m : ResolvedCodeReloc}
    {on8₁ on4₁ on8₂ on4₂ : Unit → Bool}
    (hoff : r.offset = off)
    (ha : ResolvedSiteAgree atomId pl r rest m)
    (h8 : headRelocAt (off + 4) rest ≠ none → on8₁ () = on8₂ ())
    (h4 : on4₁ () = on4₂ ()) :
    stepRelocPairResolved pc w0 wElf0 w1 wElf1 r m (headRelocAt (off + 4) rest) on8₁ on4₁ =
      stepRelocPair atomId pl pc off w0 wElf0 w1 wElf1 (some r) (headRelocAt (off + 4) rest) on8₂ on4₂ := by
  have hsingle := fastSingleRelocRealizesWordResolved_eq (pc := pc) (w0 := w0) (wElf := wElf0) hoff ha
  have hres : m.targetBase + BitVec.ofInt 64 r.addend = pl.resolveTarget r.target r.addend := by
    unfold LinkPlacement.resolveTarget; rw [ha.targetBase_eq]
  cases hr2 : headRelocAt (off + 4) rest with
  | none =>
    unfold stepRelocPairResolved stepRelocPair
      fastRelaxableAdrpAddOpt fastRelaxableGotPairOpt fastRelaxableTlsIePairOpt
    dsimp only
    cases m.sameNext
    · dsimp only; rw [hsingle, h4]
      cases hk : r.kind <;> simp []
    · dsimp only; rw [hsingle, h4]
      cases hk : r.kind <;> simp []
  | some r2 =>
    have h8eq : on8₁ () = on8₂ () := h8 (by rw [hr2]; simp)
    have hr2_head : ∃ rest2, rest = r2 :: rest2 ∧ Nat.beq r2.offset (r.offset + 4) = true := by
      cases rest with
      | nil => simp [headRelocAt, headRelocAtFor] at hr2
      | cons r2' rest2 =>
        change @Bool.rec (fun _ => Option RelocSite) none (some r2') (Nat.beq r2'.offset (off + 4)) = some r2 at hr2
        cases hbeq : Nat.beq r2'.offset (off + 4)
        · rw [hbeq] at hr2; cases hr2
        · rw [hbeq] at hr2; cases hr2; exact ⟨rest2, rfl, by rw [hoff]; exact hbeq⟩
    rcases hr2_head with ⟨rest2, rfl, hbeq2⟩
    have hsame : isRelaxPairHeadKind r.kind = true → (r.target == r2.target) = m.sameNext := by
      intro hhead
      have hn := ha.sameNext_eq
      unfold adjTargetEqOk at hn
      simp only [hhead, hbeq2] at hn
      exact hn
    unfold stepRelocPairResolved stepRelocPair
      fastRelaxableAdrpAddOpt fastRelaxableGotPairOpt fastRelaxableTlsIePairOpt
    dsimp only
    cases hk : r.kind with
    | adrpHi21 =>
      have hteq : (r.target == r2.target) = m.sameNext := hsame (by simp [isRelaxPairHeadKind, hk])
      cases hsn : m.sameNext
      · rw [hsn] at hteq
        simp [hteq, hsingle, h4]
      · rw [hsn] at hteq
        simp only [hteq, Bool.and_true, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false,
          show (Arm64.Obj.RelocKind.adrpHi21 != .adrGotPage) = true from rfl,
          show (Arm64.Obj.RelocKind.adrpHi21 != .tlsieAdrGottprelPage21) = true from rfl,
          Bool.true_or, hres, hsingle, h4, h8eq]
        split <;> rfl
    | adrGotPage =>
      have hteq : (r.target == r2.target) = m.sameNext := hsame (by simp [isRelaxPairHeadKind, hk])
      have hgot := ha.gotSlot_eq (by simp [isGotRelocKind, hk])
      cases hsn : m.sameNext
      · rw [hsn] at hteq
        simp [hteq, hsingle, h4]
      · rw [hsn] at hteq
        cases hadd0 : (r.addend == 0)
        · have hne0 : (r.addend != 0) = true := by simp [bne, hadd0]
          simp [hne0, hsingle, h4]
        · have heq0 : (r.addend != 0) = false := by simp [bne, hadd0]
          simp only [hteq, heq0, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            bne_self_eq_false, Bool.false_or,
            show (Arm64.Obj.RelocKind.adrGotPage != .adrpHi21) = true from rfl,
            show (Arm64.Obj.RelocKind.adrGotPage != .tlsieAdrGottprelPage21) = true from rfl,
            Bool.true_or, hsingle, h4, h8eq]
          split
          · simp only [hgot, ha.targetBase_eq]
          · rfl
    | tlsieAdrGottprelPage21 =>
      have hteq : (r.target == r2.target) = m.sameNext := hsame (by simp [isRelaxPairHeadKind, hk])
      have hgot := ha.gotSlot_eq (by simp [isGotRelocKind, hk])
      cases hsn : m.sameNext
      · rw [hsn] at hteq
        simp [hteq, hsingle, h4]
      · rw [hsn] at hteq
        cases hadd0 : (r.addend == 0)
        · have hne0 : (r.addend != 0) = true := by simp [bne, hadd0]
          simp [hne0, hsingle, h4]
        · have heq0 : (r.addend != 0) = false := by simp [bne, hadd0]
          simp only [hteq, heq0, Bool.and_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            bne_self_eq_false, Bool.false_or,
            show (Arm64.Obj.RelocKind.tlsieAdrGottprelPage21 != .adrpHi21) = true from rfl,
            show (Arm64.Obj.RelocKind.tlsieAdrGottprelPage21 != .adrGotPage) = true from rfl,
            Bool.true_or, hsingle, h4, h8eq]
          split
          · simp only [hgot, ha.targetBase_eq]
          · rfl
    | _ =>
      cases m.sameNext <;> simp [hsingle, h4]

private theorem dropRelocsBefore_self_of_ge {minOff : Nat} :
    ∀ {rs : List RelocSite}, (∀ r ∈ rs, minOff ≤ r.offset) →
      dropRelocsBefore minOff rs = rs
  | [], _ => rfl
  | r :: rs, hge => by
    have hr : minOff ≤ r.offset := hge r List.mem_cons_self
    have hblt : Nat.blt r.offset minOff = false := by
      cases h : Nat.blt r.offset minOff
      · rfl
      · have := nat_lt_of_blt_eq_true h; omega
    change @Bool.rec (fun _ => List RelocSite) (r :: rs) (dropRelocsBefore minOff rs)
      (Nat.blt r.offset minOff) = r :: rs
    rw [hblt]

private theorem relocsStrictAsc4_tail :
    ∀ {r : RelocSite} {rs : List RelocSite},
      relocsStrictAsc4 (r :: rs) = true → relocsStrictAsc4 rs = true
  | _, [], _ => rfl
  | _, _ :: _, h => by simp only [relocsStrictAsc4, Bool.and_eq_true] at h; exact h.2

private theorem relocsStrictAsc4_head_add4_le :
    ∀ {r : RelocSite} {rs : List RelocSite},
      relocsStrictAsc4 (r :: rs) = true → ∀ s ∈ rs, r.offset + 4 ≤ s.offset
  | _, [], _, _, hmem => nomatch hmem
  | r₁, r₂ :: t, hsort, s, hmem => by
    simp only [relocsStrictAsc4, Bool.and_eq_true, Nat.ble_eq] at hsort
    cases List.mem_cons.mp hmem with
    | inl heq => subst heq; exact hsort.1
    | inr htail =>
      have h2 := relocsStrictAsc4_head_add4_le hsort.2 s htail
      omega

private theorem relocsNonDec_of_strictAsc4 :
    ∀ {rs : List RelocSite}, relocsStrictAsc4 rs = true → relocsNonDec rs = true
  | [], _ => rfl
  | [_], _ => rfl
  | r₁ :: r₂ :: rs, h => by
    simp only [relocsStrictAsc4, Bool.and_eq_true, Nat.ble_eq] at h
    have hle : Nat.ble r₁.offset r₂.offset = true := Nat.ble_eq_true_of_le (by omega)
    change @Bool.rec (fun _ => Bool) false (relocsNonDec (r₂ :: rs))
      (Nat.ble r₁.offset r₂.offset) = true
    rw [hle]
    exact relocsNonDec_of_strictAsc4 h.2

private theorem withBV32_eq' {α : Type} (x : BitVec 32) (k : BitVec 32 → α) :
    withBV32 x k = k x := by
  simp [withBV32]

private theorem fastCodeWordsSortedResolved_eq
    (atomId : AtomId) (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (fuel wordsRem off : Nat) (cur : List RelocSite) (res : List ResolvedCodeReloc)
      (cs es : List (BitVec 8)),
      relocsStrictAsc4 cur = true →
      CodeRelocsResolvedAdj atomId pl cur res →
      fastCodeWordsSortedResolved base fuel wordsRem off cur res cs es =
        fastCodeWordsSorted atomId pl base fuel wordsRem off cur cs es
  | 0, _, _, _, _, _, _, _, _ => rfl
  | _ + 1, 0, _, _, _, _, _, _, _ => rfl
  | fuel + 1, m + 1, off, cur, res, cs, es, hsort, hrel => by
    change fastCodeWordsSortedResolvedStep base (fastCodeWordsSortedResolved base fuel)
        (m + 1) off cur res cs es =
      fastCodeWordsSortedStep atomId pl base (fastCodeWordsSorted atomId pl base fuel)
        (m + 1) off cur cs es
    unfold fastCodeWordsSortedResolvedStep fastCodeWordsSortedStep
    dsimp only
    cases cur with
    | nil => rfl
    | cons r rest =>
      cases res with
      | nil => exact False.elim (codeRelocsResolvedAdj_nil_right hrel)
      | cons mr mrest =>
        obtain ⟨hagree, hrel_rest⟩ := codeRelocsResolvedAdj_head hrel
        have hsort_rest : relocsStrictAsc4 rest = true := relocsStrictAsc4_tail hsort
        have hprocess :
            ∀ (m1 roff : Nat) (cs' es' : List (BitVec 8)), r.offset = roff →
              processCodeRelocAtResolved base (fastCodeWordsSortedResolved base fuel)
                m1 roff r rest mr mrest cs' es' =
              processCodeRelocAt atomId pl base (fastCodeWordsSorted atomId pl base fuel)
                m1 roff r (r :: rest) cs' es' := by
          intro m1 roff cs' es' hoff_eq
          unfold processCodeRelocAtResolved processCodeRelocAt
          cases m1 with
          | zero =>
            dsimp only
            simp only [withBV64_eq, withBV32_eq']
            exact fastSingleRelocRealizesWordResolved_eq hoff_eq hagree
          | succ k' =>
            dsimp only
            simp only [withBV64_eq, withBV32_eq', withList_eq, withNat_eq]
            have hge4_rest : ∀ q ∈ rest, roff + 4 ≤ q.offset := fun q hq => by
              have := relocsStrictAsc4_head_add4_le hsort q hq
              omega
            have hdrop4 : dropRelocsBefore (roff + 4) (r :: rest) = rest := by
              have hblt : Nat.blt r.offset (roff + 4) = true := nat_blt_eq_true_of_lt (by omega)
              change @Bool.rec (fun _ => List RelocSite) (r :: rest) (dropRelocsBefore (roff + 4) rest)
                (Nat.blt r.offset (roff + 4)) = rest
              rw [hblt]
              exact dropRelocsBefore_self_of_ge hge4_rest
            rw [hdrop4]
            refine stepRelocPairResolved_eq hoff_eq hagree ?_ ?_
            · intro hne
              cases rest with
              | nil => simp [headRelocAt, headRelocAtFor] at hne
              | cons r2 rest2 =>
                cases mrest with
                | nil => exact False.elim (codeRelocsResolvedAdj_nil_right hrel_rest)
                | cons mr2 mrest2 =>
                  obtain ⟨_, hrel_rest2⟩ := codeRelocsResolvedAdj_head hrel_rest
                  have hr2_off : r2.offset = roff + 4 := by
                    change @Bool.rec (fun _ => Option RelocSite) none (some r2)
                      (Nat.beq r2.offset (roff + 4)) ≠ none at hne
                    cases h2 : Nat.beq r2.offset (roff + 4)
                    · rw [h2] at hne; exact absurd rfl hne
                    · exact Nat.eq_of_beq_eq_true h2
                  have hge8_rest2 : ∀ q ∈ rest2, roff + 8 ≤ q.offset := fun q hq => by
                    have := relocsStrictAsc4_head_add4_le hsort_rest q hq
                    omega
                  have hdrop8 : dropRelocsBefore (roff + 8) (r2 :: rest2) = rest2 := by
                    have hblt : Nat.blt r2.offset (roff + 8) = true := nat_blt_eq_true_of_lt (by omega)
                    change @Bool.rec (fun _ => List RelocSite) (r2 :: rest2)
                      (dropRelocsBefore (roff + 8) rest2) (Nat.blt r2.offset (roff + 8)) = rest2
                    rw [hblt]
                    exact dropRelocsBefore_self_of_ge hge8_rest2
                  simp only [hdrop8, drop1_eq_tail, List.tail_cons]
                  exact fastCodeWordsSortedResolved_eq atomId pl base fuel k' (roff + 8)
                    rest2 mrest2 _ _ (relocsStrictAsc4_tail hsort_rest) hrel_rest2
            · exact fastCodeWordsSortedResolved_eq atomId pl base fuel (k' + 1) (roff + 4)
                rest mrest _ _ hsort_rest hrel_rest
        dsimp only
        simp only [withNat_eq]
        cases hbeq : Nat.beq r.offset off
        · dsimp only
          cases fastMatchN (r.offset - off) cs es with
          | fail => rfl
          | ok cs' es' =>
            dsimp only
            exact hprocess (m - (r.offset - off) / 4) r.offset cs' es' rfl
        · dsimp only
          exact hprocess m off cs es (Nat.eq_of_beq_eq_true hbeq)

private theorem noVeneersResolved_eq {atomId : AtomId} {pl : LinkPlacement} :
    ∀ {rs : List RelocSite} {res : List ResolvedCodeReloc},
      CodeRelocsResolvedAdj atomId pl rs res →
      res.any ResolvedCodeReloc.hasActiveVeneer =
        rs.any (fun r =>
          (r.kind == .call26 || r.kind == .jump26) &&
          (pl.veneerAt atomId r.offset).isSome &&
          !pl.isUndefWeakTarget r.target)
  | [], [], .nil => rfl
  | r :: rs, m :: ms, h => by
    obtain ⟨ha, hrest⟩ := codeRelocsResolvedAdj_head h
    simp only [List.any_cons, noVeneersResolved_eq hrest]
    congr 1
    cases hbr : isBranch26Kind r.kind
    · have hcj : (r.kind == .call26 || r.kind == .jump26) = false := by
        cases hrk : r.kind <;> simp [isBranch26Kind, hrk] at hbr ⊢
      have hnv : m.hasActiveVeneer = false := by
        cases h with
        | plain _ _ _ => rfl
        | callDef hk _ _ _ _ => rw [hk] at hbr; cases hbr
        | branch hk _ _ _ _ => rw [hk] at hbr; cases hbr
        | adrpSame _ _ _ _ => rfl
        | adrpNoPair _ _ _ _ => rfl
        | adrpDiff _ _ _ _ => rfl
        | got _ _ _ _ _ => rfl
      simp [hcj, hnv]
    · have hcj : (r.kind == .call26 || r.kind == .jump26) = true := by
        cases hrk : r.kind <;> simp [isBranch26Kind, hrk] at hbr ⊢
      have hwk := ha.undefWeak_eq hbr
      have hven := ha.veneer_eq hbr
      rw [hcj, hwk, hven, Bool.true_and]
      cases h with
      | plain hk _ _ => simp [isPlainCodeReloc, hbr] at hk
      | callDef _ _ _ _ _ => rfl
      | @branch _ _ _ uw ven _ _ _ _ _ _ =>
        cases uw <;> cases ven <;> rfl
      | adrpSame hk _ _ _ => simp [isBranch26Kind, hk] at hbr
      | adrpNoPair hk _ _ _ => simp [isBranch26Kind, hk] at hbr
      | adrpDiff hk _ _ _ => simp [isBranch26Kind, hk] at hbr
      | got hk _ _ _ _ => cases hrk : r.kind <;> simp [isBranch26Kind, isGotRelocKind, hrk] at hbr hk

private theorem fastCodeAtomRealizesSliceWithBaseAndLen_of_resolved
    {atom : CodeAtom} {pl : LinkPlacement}
    {base : BitVec 64} {cLen : Nat} {res : List ResolvedCodeReloc} {slice : List (BitVec 8)}
    (hrel : CodeRelocsResolvedAdj atom.id pl atom.relocs res)
    (h : fastCodeAtomRealizesSliceResolvedWithBaseAndLen base cLen atom res slice = true) :
    fastCodeAtomRealizesSliceWithBaseAndLen base cLen atom pl slice = true := by
  unfold fastCodeAtomRealizesSliceResolvedWithBaseAndLen at h
  unfold fastCodeAtomRealizesSliceWithBaseAndLen
  simp only [withNat_eq, Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨hmod, hslen⟩, halign⟩, hhi⟩, hall⟩, hsort⟩, hwords⟩
  have hnd : relocsNonDec atom.relocs = true := relocsNonDec_of_strictAsc4 hsort
  have hdrop0 : dropRelocsBefore 0 atom.relocs = atom.relocs :=
    dropRelocsBefore_self_of_ge (fun _ _ => Nat.zero_le _)
  refine ⟨⟨⟨⟨⟨hmod, hslen⟩, halign⟩, hhi⟩, hall⟩, ?_⟩
  rw [hnd]
  simp only [Bool.cond_true, hdrop0]
  rw [← fastCodeWordsSortedResolved_eq atom.id pl base (cLen / 4) (cLen / 4) 0
    atom.relocs res atom.bytes slice hsort hrel]
  exact hwords

/-- Soundness of direct resolved code-atom realization checking (`codeAtomRealizesSlice`). -/
theorem fastCodeAtomRealizesSlice_of_resolved_adj {atom : CodeAtom} {pl : LinkPlacement}
    {base : BitVec 64} {res : List ResolvedCodeReloc} {slice : List (BitVec 8)}
    (hbase : pl.atomAddr atom.id = base)
    (hrel : CodeRelocsResolvedAdj atom.id pl atom.relocs res)
    (h : fastCodeAtomRealizesSliceResolved base atom res slice = true) :
    codeAtomRealizesSlice atom pl slice = true := by
  have h1 : fastCodeAtomRealizesSlice atom pl slice = true := by
    unfold fastCodeAtomRealizesSlice
    unfold fastCodeAtomRealizesSliceResolved at h
    simp only [withNat_eq, withBV64_eq] at h ⊢
    rw [hbase]
    exact fastCodeAtomRealizesSliceWithBaseAndLen_of_resolved hrel h
  exact fastCodeAtomRealizesSlice_sound h1

/-- Soundness of direct resolved `PT_LOAD`-witnessed code-atom checking. -/
theorem fastCheckCodeAtomWithLoads_of_resolved_adj {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : CodeAtom} {pl : LinkPlacement}
    {base : BitVec 64} {res : List ResolvedCodeReloc} {slice : List (BitVec 8)}
    (hbase : pl.atomAddr atom.id = base)
    (hrel : CodeRelocsResolvedAdj atom.id pl atom.relocs res)
    (h : fastCheckCodeAtomWithLoadsResolved loads fileOff base atom res slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true := by
  have h1 : fastCheckCodeAtomWithLoads loads fileOff atom pl slice = true := by
    unfold fastCheckCodeAtomWithLoads
    unfold fastCheckCodeAtomWithLoadsResolved at h
    simp only [withNat_eq, withBV64_eq, Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨hnv, hphdr⟩, hwords⟩
    rw [hbase, ← noVeneersResolved_eq hrel]
    exact ⟨⟨hnv, hphdr⟩, fastCodeAtomRealizesSliceWithBaseAndLen_of_resolved hrel hwords⟩
  exact fastCheckCodeAtomWithLoads_sound hv h1

/-- Soundness of direct resolved header-scanning code-atom checking. -/
theorem fastCheckPhdrSliceCodeAtom_of_resolved_adj {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement}
    {base : BitVec 64} {res : List ResolvedCodeReloc} {slice : List (BitVec 8)}
    (hbase : pl.atomAddr atom.id = base)
    (hrel : CodeRelocsResolvedAdj atom.id pl atom.relocs res)
    (h : fastCheckPhdrSliceCodeAtomResolved hdrBytes fileOff base atom res slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true := by
  have h1 : fastCheckPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true := by
    unfold fastCheckPhdrSliceCodeAtom
    unfold fastCheckPhdrSliceCodeAtomResolved at h
    simp only [withNat_eq, withBV64_eq, Bool.and_eq_true] at h ⊢
    rcases h with ⟨⟨hnv, hphdr⟩, hwords⟩
    rw [hbase, ← noVeneersResolved_eq hrel]
    exact ⟨⟨hnv, hphdr⟩, fastCodeAtomRealizesSliceWithBaseAndLen_of_resolved hrel hwords⟩
  exact fastCheckPhdrSliceCodeAtom_sound h1

end ResolvedCheckers

end

end AtomSep.ObjLink
