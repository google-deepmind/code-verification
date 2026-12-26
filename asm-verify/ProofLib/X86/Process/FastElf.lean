/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Object.Atoms
public import ProofLib.Core.Process.FastElfCore
public import ProofLib.Core.Process.FastElfRelocCore
public import X86.Trusted.Process.Loader
public meta import ProofLib.Core.Process.FastElfCore
public meta import Lean

/-!
# Kernel-Speed x86-64 ELF64 Loader & Object-Atom Slice Checkers (`ProofLib.X86.Process.FastElf`)

- **Layer / Role**: Untrusted whole-binary static linking infrastructure (`ProofLib.X86.Process`,
  instantiating `ProofLib.Process.FastElfCore` and `ProofLib.Process.FastElfRelocCore` on
  `X86.Process.x86ElfCfg` and `X86.ObjLink.x86RelocArch` with zero `Iris` imports).
- **Purpose & Key Exports**:
  1. Re-exports the ISA-agnostic pure ELF64 core (`ProofLib.Process.FastElfCore`) under
     `X86.Process`, provides the `exact_refl_true` tactic, and instantiates descriptor-level
     ELF64 helpers at `X86.Process.x86ElfCfg` (`fastRegionAlignedValidDesc`,
     `fastRegionsDisjointDesc`, `fastEntryInExecDesc`, `fastWellFormedDesc`,
     `fastParseProgramHeader`, `fastParseProgramHeaders`, `fastParseDesc`,
     `fastCheckElfParse`, `exists_parse_of_fastCheckDesc`, `exists_parse_of_fastCheck`).
  2. Instantiates WHNF-guarded `PT_LOAD`, pre-parsed load-table (`ParsedPtLoad`,
     `ParsedPhdrValid`), data-atom, and `.bss` checkers under `X86.ObjLink` via
     `ProofLib.Process.FastElfRelocCore` at `x86RelocArch` (`EM_X86_64 = 62`).
  3. Provides strided, WHNF-guarded x86-64 code-atom slice realization checkers
     (`fastCodeAtomRealizesBytes`, `fastCodeAtomRealizesSlice`, `fastCheckPhdrSliceCodeAtom`,
     `fastCheckCodeAtomWithLoads`) and soundness theorems against
     `X86.ObjLink.codeAtomRealizesSlice` and `X86.ObjLink.checkPhdrSliceCodeAtom`.
-/

set_option autoImplicit false

public noncomputable section

namespace X86.Process

open AsmCore AsmCore.Process FastElfCore

/-! ## 1. ISA-Agnostic `FastElfCore` Re-Exports & `x86ElfCfg` Instantiations -/

/-- Close a boolean equality goal definitionally equal to `true = true` by assigning
    `@Eq.refl Bool true` directly, deferring reduction to Lean's parallel C++ kernel. -/
syntax (name := exactReflTrueTac) "exact_refl_true" : tactic

@[tactic exactReflTrueTac]
meta def evalExactReflTrue : Lean.Elab.Tactic.Tactic := FastElfCore.evalExactReflTrue

export FastElfCore (
  withNat withNat_eq withList withList_eq withBV64 withBV64_eq
  drop4Raw pairStep
  drop8StepRaw drop16Raw drop32Raw drop64Raw drop128Raw drop256Raw drop512Raw
  drop1024Raw drop2048Raw drop4096Raw drop8192Raw drop16384Raw drop32768Raw drop65536Raw
  drop64Raw_eq iterDropRaw fastDrop fastDrop_eq_drop
  countBlocks fastLen fastLen_eq_length fastLenAndDrop fastLenAndDrop_eq
  drop4B drop8B drop32B seqB drop16B drop24B
  d64B d128B d256B d512B d1024B d2048B d4096B d8192B d16384B d32768B d65536B
  drop4B_eq_drop drop8B_eq_drop drop16B_eq_drop drop24B_eq_drop d64B_eq
  drop1IterB fastDropBytes fastDropBytes_eq_drop
  fastLenBytes fastLenBytes_eq_length fastLenAndDropBytes fastLenAndDropBytes_eq
  fastTakeAux fastTake fastTake_eq_take
  fastBytesEq fastBytesEq_iff fastBytesEq_sound
  fastGet? fastGet?_eq_getElem? fastGet?_mem
  ByteTree
  FastSegDesc FastElfDesc insertSegDescSorted
  drop8Raw drop24Raw drop2B drop3B appBytesBool headU16NonZeroB headU32B
  fastSymStepB fastCheckSymtabEntries fastFindSymtabShdr fastCheckSymAndStrSlice
  fastCheckSymtabWithSh
  fastSegListEq fastSegmentsMatch hdr_eq_of_fastBytesEq
  skipBytes skipBytes_eq skipBytes_sound
  matchPrefixAt matchPrefixAt_of_prefix matchPrefixAt_sound
  scanSubslices checkSortedSubslices checkSortedSubslices_mem_sound checkSortedSubslices_get?_sound
  matchSegSliceAt scanSegDescSubslices checkSegDescSubslices
  checkSortedSubslices_of_checkSegDescSubslices
  SliceTree MatchStepRes
  fastMatchBytesRaw match16B pairMatch
  match32B match64B match128B match256B match512B match1024B match2048B match4096B
  match8192B match16384B match32768B match65536B match131072B match262144B
  iterMatch fastMatchBytes fastMatchBytes_sound fastMatchBytes_of_prefix
  fastMatchBytes_isSome_eq_beq
  scanSliceTreeCPS checkSliceTree checkSliceTree_sound
)

namespace ByteTree
export FastElfCore.ByteTree (
  leaf node size toList WF toList_length extractSlice extractSlice_eq_drop_take
  getByte readU16LE readU32LE readU64LE
)
end ByteTree

namespace FastSegDesc
export FastElfCore.FastSegDesc (
  mk start perm regionSize fileStart fileLen padLen nonAnonLen
  toBytes toRegion ValidFor toBytes_length toBytes_eq_append beq
)
end FastSegDesc

namespace FastElfDesc
export FastElfCore.FastElfDesc (
  mk entry phdrVaddr phent phnum segments brkStart toElfImage beq
)
end FastElfDesc

namespace SliceTree
export FastElfCore.SliceTree (empty leaf node)
end SliceTree

namespace MatchStepRes
export FastElfCore.MatchStepRes (fail done more)
end MatchStepRes

/-- `O(1)` x86-64 descriptor mirror of `regionAlignedValidFor x86ElfCfg`. -/
abbrev fastRegionAlignedValidDesc (d : FastSegDesc) : Bool :=
  FastElfCore.fastRegionAlignedValidDescFor x86ElfCfg d

abbrev fastRegionsDisjointDesc (ds : List FastSegDesc) : Bool :=
  FastElfCore.fastRegionsDisjointDescFor x86ElfCfg ds

abbrev fastEntryInExecDesc (entry : BitVec 64) (segs : List FastSegDesc) : Bool :=
  FastElfCore.fastEntryInExecDescFor x86ElfCfg entry segs

/-- `O(|segments|)` x86-64 descriptor mirror of `imageWellFormed`. -/
abbrev fastWellFormedDesc (desc : FastElfDesc) : Bool :=
  FastElfCore.fastWellFormedDescFor x86ElfCfg desc

theorem fastWellFormedDesc_eq {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (hv : ∀ d ∈ desc.segments, d.ValidFor bytes.length) :
    fastWellFormedDesc desc = imageWellFormed (desc.toElfImage bytes) :=
  FastElfCore.fastWellFormedDescFor_eq x86ElfCfg hv

/-- Parse and validate a single 56-byte x86-64 program header into a scalar `FastSegDesc`. -/
abbrev fastParseProgramHeader (fileSize : Nat) (ph : List (BitVec 8))
    (ePhoff ePhBytes : Nat) (accSegs : List FastSegDesc) (accPhdrVaddr : BitVec 64)
    (accMaxEnd : Nat) : Option (List FastSegDesc × BitVec 64 × Nat) :=
  FastElfCore.fastParseProgramHeaderFor x86ElfCfg fileSize ph ePhoff ePhBytes
    accSegs accPhdrVaddr accMaxEnd

/-- Tail-recursively parse `ePhnum` 56-byte x86-64 program headers into `FastSegDesc` records. -/
abbrev fastParseProgramHeaders (fileSize ePhoff ePhBytes : Nat)
    (n : Nat) (phTable : List (BitVec 8)) (segs : List FastSegDesc) (phdr : BitVec 64)
    (mx : Nat) : Option (List FastSegDesc × BitVec 64 × Nat) :=
  FastElfCore.fastParseProgramHeadersFor x86ElfCfg fileSize ePhoff ePhBytes n phTable segs phdr mx

/-- Parse and validate `bytes` into an x86-64 scalar `FastElfDesc`. -/
abbrev fastParseDesc (bytes : List (BitVec 8)) : Option FastElfDesc :=
  FastElfCore.fastParseDescFor x86ElfCfg bytes

theorem exists_parse_of_fastCheckDesc
    {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (h : FastElfCore.fastCheckElfDescFor x86ElfCfg bytes desc = true) :
    ∃ syms : List (String × BitVec 64),
      parseElf bytes = .ok { desc.toElfImage bytes with symbols := syms } :=
  FastElfCore.exists_parseFor_of_fastCheckDesc h

/-- Every segment descriptor in `desc.segments` satisfies `d.ValidFor bytes.length` once
    `fastCheckElfDescFor x86ElfCfg bytes desc = true`. -/
theorem FastSegDesc.validFor_of_fastCheckDesc
    {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (hp : FastElfCore.fastCheckElfDescFor x86ElfCfg bytes desc = true)
    {d : FastSegDesc} (hmem : d ∈ desc.segments) :
    d.ValidFor bytes.length :=
  FastElfCore.FastSegDesc.validFor_of_fastCheckDescFor hp hmem

/-- Indexed variant of `FastSegDesc.validFor_of_fastCheckDesc`. -/
theorem FastSegDesc.validFor_of_fastCheckDesc_get?
    {bytes : List (BitVec 8)} {desc : FastElfDesc} {segIdx : Nat} {d : FastSegDesc}
    (hp : FastElfCore.fastCheckElfDescFor x86ElfCfg bytes desc = true)
    (hseg : fastGet? desc.segments segIdx = some d) :
    d.ValidFor bytes.length :=
  FastElfCore.FastSegDesc.validFor_of_fastCheckDescFor_get? hp hseg

/-- Tail-recursive boolean checker verifying that `parseElf bytes` succeeds and equals
    `{ imgBase with symbols := syms }` for some `.symtab` list `syms`. -/
abbrev fastCheckElfParse (bytes : List (BitVec 8)) (imgBase : ElfImage) : Bool :=
  FastElfCore.fastCheckElfParseFor x86ElfCfg bytes imgBase

theorem fastCheckElfParse_of_fastCheckDesc
    {bytes : List (BitVec 8)} {desc : FastElfDesc}
    (h : FastElfCore.fastCheckElfDescFor x86ElfCfg bytes desc = true) :
    fastCheckElfParse bytes (desc.toElfImage bytes) = true :=
  FastElfCore.fastCheckElfParseFor_of_fastCheckDesc h

theorem exists_parse_of_fastCheck
    {bytes : List (BitVec 8)} {imgBase : ElfImage}
    (h : fastCheckElfParse bytes imgBase = true) :
    ∃ syms : List (String × BitVec 64),
      parseElf bytes = .ok { imgBase with symbols := syms } :=
  FastElfCore.exists_parseFor_of_fastCheck h

end X86.Process

/-! ## 2. x86-64 `ObjLink` Realization & `PT_LOAD` Witness Checkers -/

namespace X86.ObjLink

open FastElfCore (withNat withNat_eq withList withList_eq withBV64 withBV64_eq
  fastLenBytes fastLenBytes_eq_length fastMatchBytes fastMatchBytes_isSome_eq_beq)
open AtomSep.ObjLink (MatchNRes fastMatchN fastMatchN_eq matchN1Iter)

export FastElfCore (
  withBV64 withBV64_eq
  fastAnyProgramHeaderStep fastAnyProgramHeader
  ParsedPtLoad parsePtLoads parsedEntryMapsFileSlice parsedEntryMapsBssRange
  parsedPtLoadEq parsedPtLoadsEq parsedPtLoadEq_eq_true parsedPtLoadsEq_eq_true
  fastPhdrMapsWithLoads
)

namespace ParsedPtLoad
export FastElfCore.ParsedPtLoad (mk pFlags pOffset pVaddr pFilesz pMemsz)
end ParsedPtLoad

export AtomSep.ObjLink (
  findById forall_of_findById mem_of_findById AtomIdTree forall_of_atomIdTree
)

/-! ### Relocation-List Ordering & Bounded-Length Helpers -/

/-- Check whether x86-64 `relocs` is sorted in non-decreasing byte-offset order. -/
abbrev relocsNonDec : List RelocSite → Bool :=
  AtomSep.ObjLink.relocsNonDecFor x86RelocArch

abbrev fastRelocsNonDec (relocs : List RelocSite) : Bool :=
  AtomSep.ObjLink.fastRelocsNonDecFor x86RelocArch relocs

abbrev dropRelocsBefore (minOff : Nat) : List RelocSite → List RelocSite :=
  AtomSep.ObjLink.dropRelocsBeforeFor x86RelocArch minOff

abbrev headRelocAt (off : Nat) : List RelocSite → Option RelocSite :=
  AtomSep.ObjLink.headRelocAtFor x86RelocArch off

/-- `O(n)` length lower-bound test avoiding full tail traversal on large byte lists. -/
@[expose] def hasAtLeast {α : Type} : Nat → List α → Bool
  | 0, _ => true
  | _ + 1, [] => false
  | n + 1, _ :: xs => hasAtLeast n xs

private theorem hasAtLeast_eq {α : Type} : ∀ (n : Nat) (xs : List α),
    hasAtLeast n xs = decide (n ≤ xs.length)
  | 0, _ => by simp [hasAtLeast]
  | _ + 1, [] => by simp [hasAtLeast]
  | n + 1, _ :: xs => by
    simp only [hasAtLeast, hasAtLeast_eq n xs, List.length_cons, Nat.add_le_add_iff_right]

private theorem hasAtLeast_pair_eq {α β : Type} (n : Nat) (xs : List α) (ys : List β) :
    (hasAtLeast n xs && hasAtLeast n ys) = decide (n ≤ xs.length ∧ n ≤ ys.length) := by
  rw [hasAtLeast_eq, hasAtLeast_eq, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]

private theorem matchN1Iter_eq_matchVerbatimGap :
    ∀ (n : Nat) (a s : List (BitVec 8)),
      (match matchN1Iter n a s with
       | .fail => none
       | .ok a' s' => some (a', s')) = matchVerbatimGap n a s
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | _ + 1, _ :: _, [] => rfl
  | n + 1, a0 :: as, s0 :: ss => by
    change (match @Bool.rec (fun _ => MatchNRes) MatchNRes.fail (matchN1Iter n as ss)
        (Nat.beq s0.toFin.val a0.toFin.val) with
      | .fail => none
      | .ok a' s' => some (a', s')) =
      if a0 == s0 then matchVerbatimGap n as ss else none
    have hEq : Nat.beq s0.toFin.val a0.toFin.val = (a0 == s0) := by
      rw [Bool.eq_iff_iff]
      simp only [Nat.beq_eq, beq_iff_eq, BitVec.val_toFin, BitVec.toNat_eq]
      exact eq_comm
    rw [hEq]
    cases (a0 == s0)
    · rfl
    · exact matchN1Iter_eq_matchVerbatimGap n as ss

private theorem fastMatchN_eq_matchVerbatimGap (n : Nat) (a s : List (BitVec 8)) :
    (match fastMatchN n a s with
     | .fail => none
     | .ok a' s' => some (a', s')) = matchVerbatimGap n a s := by
  rw [fastMatchN_eq]
  exact matchN1Iter_eq_matchVerbatimGap n a s

private theorem matchVerbatimGap_length_eq :
    ∀ {n : Nat} {a s a' s' : List (BitVec 8)},
      a.length = s.length →
      matchVerbatimGap n a s = some (a', s') →
      a'.length = s'.length
  | 0, _, _, _, _, hlen, h => by
    simp only [matchVerbatimGap, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact hlen
  | _ + 1, [], _, _, _, _, h => by simp [matchVerbatimGap] at h
  | _ + 1, _ :: _, [], _, _, _, h => by simp [matchVerbatimGap] at h
  | n + 1, a0 :: as, s0 :: ss, a', s', hlen, h => by
    simp only [matchVerbatimGap] at h
    split at h
    · exact matchVerbatimGap_length_eq (by simpa using hlen) h
    · cases h

/-! ### Strided, WHNF-Guarded x86-64 Code-Atom Realization Checkers -/

/-- WHNF-guarded, strided mirror of `codeAtomRealizesBytes` using `fastMatchN` on verbatim byte
    gaps, `fastMatchBytes` on relocation-free tails, and `hasAtLeast` for `O(1)` window bounds. -/
@[expose] def fastCodeAtomRealizesBytes (pl : LinkPlacement) (base : BitVec 64) :
    Nat → List (BitVec 8) → List (BitVec 8) → List RelocSite → Bool
  | _, atomRest, sliceRest, [] => (fastMatchBytes atomRest sliceRest).isSome
  | pos, atomRest, sliceRest, r :: rs =>
    withNat r.offset fun off =>
    withBV64 (base + BitVec.ofNat 64 off) fun pc =>
    withBV64 (pl.codeTargetBase r.target) fun sBase =>
    if r.kind.isGotPcRel then
      if decide (off ≥ 3 ∧ pos ≤ off - 3) then
        match fastMatchN ((off - 3) - pos) atomRest sliceRest with
        | .ok (a0 :: a1 :: a2 :: _ :: _ :: _ :: _ :: aNext)
              (s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext) =>
          withBV64 (pl.gotSlot r.target) fun gAddr =>
          checkGotWindow7 r.kind pc sBase gAddr r.addend
            a0 a1 a2 s0 s1 s2 s3 s4 s5 s6 &&
          fastCodeAtomRealizesBytes pl base (off + 4) aNext sNext rs
        | _ => false
      else if decide (off ≥ 2 ∧ pos = off - 2) then
        match atomRest, sliceRest with
        | a1 :: a2 :: _ :: _ :: _ :: _ :: aNext,
          s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: sNext =>
          withBV64 (pl.gotSlot r.target) fun gAddr =>
          checkGotWindow6 r.kind pc sBase gAddr r.addend
            a1 a2 s1 s2 s3 s4 s5 s6 &&
          fastCodeAtomRealizesBytes pl base (off + 4) aNext sNext rs
        | _, _ => false
      else if decide (pos ≤ off) then
        match fastMatchN (off - pos) atomRest sliceRest with
        | .ok (_ :: _ :: _ :: _ :: aNext) (s3 :: s4 :: s5 :: s6 :: sNext) =>
          withBV64 (pl.gotSlot r.target) fun gAddr =>
          checkGotWindow4 r.kind pc gAddr r.addend s3 s4 s5 s6 &&
          fastCodeAtomRealizesBytes pl base (off + 4) aNext sNext rs
        | _ => false
      else
        false
    else if r.kind == .tlsgd then
      match rs with
      | r2 :: rs' =>
        if isTlsGetAddrCallReloc r2 && r2.offset == off + 8 &&
            decide (off ≥ 4 ∧ pos ≤ off - 4) then
          match fastMatchN ((off - 4) - pos) atomRest sliceRest with
          | .ok aWin sWin =>
            if hasAtLeast 16 aWin && hasAtLeast 16 sWin then
              checkTlsGdWindow16 r r2 sBase aWin sWin &&
              withList (aWin.drop 16) fun aNext =>
              withList (sWin.drop 16) fun sNext =>
              fastCodeAtomRealizesBytes pl base (off + 12) aNext sNext rs'
            else
              false
          | .fail => false
        else
          false
      | [] => false
    else if r.kind == .tlsld then
      match rs with
      | r2 :: rs' =>
        if isTlsGetAddrCallReloc r2 && decide (off ≥ 3 ∧ pos ≤ off - 3) then
          match fastMatchN ((off - 3) - pos) atomRest sliceRest with
          | .ok aWin sWin =>
            if r2.offset == off + 5 && r2.kind == .plt32 &&
                hasAtLeast 12 aWin && hasAtLeast 12 sWin then
              checkTlsLdWindow12 aWin sWin &&
              withList (aWin.drop 12) fun aNext =>
              withList (sWin.drop 12) fun sNext =>
              fastCodeAtomRealizesBytes pl base (off + 9) aNext sNext rs'
            else if r2.offset == off + 6 &&
                hasAtLeast 13 aWin && hasAtLeast 13 sWin then
              checkTlsLdWindow13 r2 aWin sWin &&
              withList (aWin.drop 13) fun aNext =>
              withList (sWin.drop 13) fun sNext =>
              fastCodeAtomRealizesBytes pl base (off + 10) aNext sNext rs'
            else
              false
          | .fail => false
        else
          false
      | [] => false
    else
      withNat (relocWidth r.kind) fun w =>
      if decide (pos ≤ off) then
        match fastMatchN (off - pos) atomRest sliceRest with
        | .ok aAt sAt =>
          if hasAtLeast w aAt && hasAtLeast w sAt then
            X86.Obj.relocInRange r.kind pc sBase r.addend &&
            sAt.take w == patchCodeRelocBytes r.kind pc sBase r.addend &&
            withList (aAt.drop w) fun aNext =>
            withList (sAt.drop w) fun sNext =>
            fastCodeAtomRealizesBytes pl base (off + w) aNext sNext rs
          else
            false
        | .fail => false
      else
        false

private theorem fastCodeAtomRealizesBytes_eq (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (pos : Nat) (atomRest sliceRest : List (BitVec 8)) (rs : List RelocSite),
      atomRest.length = sliceRest.length →
      fastCodeAtomRealizesBytes pl base pos atomRest sliceRest rs =
        codeAtomRealizesBytes pl base pos atomRest sliceRest rs
  | _, atomRest, sliceRest, [], hlen => by
    simpa [fastCodeAtomRealizesBytes, codeAtomRealizesBytes] using
      fastMatchBytes_isSome_eq_beq hlen
  | pos, atomRest, sliceRest, r :: rs, hlen => by
    unfold fastCodeAtomRealizesBytes codeAtomRealizesBytes
    simp only [withNat_eq, withBV64_eq]
    cases hgot : r.kind.isGotPcRel
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hgd : (r.kind == .tlsgd)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hld : (r.kind == .tlsld)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hle : decide (pos ≤ r.offset)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
            have hm := fastMatchN_eq_matchVerbatimGap (r.offset - pos) atomRest sliceRest
            cases hfn : fastMatchN (r.offset - pos) atomRest sliceRest with
            | fail =>
              rw [hfn] at hm
              rw [← hm]
            | ok aAt sAt =>
              rw [hfn] at hm
              rw [← hm]
              have hwinLen := matchVerbatimGap_length_eq hlen hm.symm
              simp only [hasAtLeast_pair_eq, withList_eq]
              split
              · congr 1
                exact fastCodeAtomRealizesBytes_eq pl base (r.offset + relocWidth r.kind)
                  (aAt.drop (relocWidth r.kind)) (sAt.drop (relocWidth r.kind)) rs
                  (by simp [hwinLen])
              · rfl
        · simp only [↓reduceIte]
          cases rs with
          | nil => rfl
          | cons r2 rs' =>
            by_cases hcond : (isTlsGetAddrCallReloc r2 && decide (r.offset ≥ 3 ∧ pos ≤ r.offset - 3)) = true
            · simp only [hcond, ↓reduceIte]
              have hm := fastMatchN_eq_matchVerbatimGap ((r.offset - 3) - pos) atomRest sliceRest
              cases hfn : fastMatchN ((r.offset - 3) - pos) atomRest sliceRest with
              | fail =>
                rw [hfn] at hm
                rw [← hm]
              | ok aWin sWin =>
                rw [hfn] at hm
                rw [← hm]
                have hwinLen := matchVerbatimGap_length_eq hlen hm.symm
                simp only [Bool.and_assoc, hasAtLeast_pair_eq, withList_eq]
                split
                · congr 1
                  exact fastCodeAtomRealizesBytes_eq pl base (r.offset + 9) (aWin.drop 12) (sWin.drop 12) rs'
                    (by simp [hwinLen])
                · split
                  · congr 1
                    exact fastCodeAtomRealizesBytes_eq pl base (r.offset + 10) (aWin.drop 13) (sWin.drop 13) rs'
                      (by simp [hwinLen])
                  · rfl
            · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      · simp only [↓reduceIte]
        cases rs with
        | nil => rfl
        | cons r2 rs' =>
          by_cases hcond : (isTlsGetAddrCallReloc r2 && r2.offset == r.offset + 8 &&
              decide (r.offset ≥ 4 ∧ pos ≤ r.offset - 4)) = true
          · simp only [hcond, ↓reduceIte]
            have hm := fastMatchN_eq_matchVerbatimGap ((r.offset - 4) - pos) atomRest sliceRest
            cases hfn : fastMatchN ((r.offset - 4) - pos) atomRest sliceRest with
            | fail =>
              rw [hfn] at hm
              rw [← hm]
            | ok aWin sWin =>
              rw [hfn] at hm
              rw [← hm]
              have hwinLen := matchVerbatimGap_length_eq hlen hm.symm
              simp only [hasAtLeast_pair_eq, withList_eq]
              split
              · congr 1
                exact fastCodeAtomRealizesBytes_eq pl base (r.offset + 12) (aWin.drop 16) (sWin.drop 16) rs'
                  (by simp [hwinLen])
              · rfl
          · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
      cases h3 : decide (r.offset ≥ 3 ∧ pos ≤ r.offset - 3)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases h2 : decide (r.offset ≥ 2 ∧ pos = r.offset - 2)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases hle : decide (pos ≤ r.offset)
          · simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
            have hm := fastMatchN_eq_matchVerbatimGap (r.offset - pos) atomRest sliceRest
            cases hfn : fastMatchN (r.offset - pos) atomRest sliceRest with
            | fail =>
              rw [hfn] at hm
              rw [← hm]
            | ok aWin sWin =>
              rw [hfn] at hm
              rw [← hm]
              have hwinLen := matchVerbatimGap_length_eq hlen hm.symm
              rcases aWin with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, aNext⟩⟩⟩⟩ <;>
              rcases sWin with _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩ <;>
              try rfl
              exact congrArg (_ && ·)
                (fastCodeAtomRealizesBytes_eq pl base (r.offset + 4) aNext sNext rs (by simpa using hwinLen))
        · simp only [↓reduceIte]
          rcases atomRest with _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, aNext⟩⟩⟩⟩⟩⟩ <;>
          rcases sliceRest with _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩ <;>
          try rfl
          exact congrArg (_ && ·)
            (fastCodeAtomRealizesBytes_eq pl base (r.offset + 4) aNext sNext rs (by simpa using hlen))
      · simp only [↓reduceIte]
        have hm := fastMatchN_eq_matchVerbatimGap ((r.offset - 3) - pos) atomRest sliceRest
        cases hfn : fastMatchN ((r.offset - 3) - pos) atomRest sliceRest with
        | fail =>
          rw [hfn] at hm
          rw [← hm]
        | ok aWin sWin =>
          rw [hfn] at hm
          rw [← hm]
          have hwinLen := matchVerbatimGap_length_eq hlen hm.symm
          rcases aWin with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, aNext⟩⟩⟩⟩⟩⟩⟩ <;>
          rcases sWin with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, _ | ⟨s3, _ | ⟨s4, _ | ⟨s5, _ | ⟨s6, sNext⟩⟩⟩⟩⟩⟩⟩ <;>
          try rfl
          exact congrArg (_ && ·)
            (fastCodeAtomRealizesBytes_eq pl base (r.offset + 4) aNext sNext rs (by simpa using hwinLen))

@[expose] def fastCodeAtomRealizesSliceWithBaseAndLen (base : BitVec 64) (cLen : Nat)
    (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes slice) fun sLen =>
  let align := Nat.max atom.align 1
  sLen == cLen &&
  base.toNat % align == 0 &&
  decide (base.toNat + cLen ≤ 2 ^ 48) &&
  fastCodeAtomRealizesBytes pl base 0 atom.bytes slice (sortRelocsByOffset atom.relocs)

/-- `O(|atom| + |relocs|)` WHNF-guarded mirror of `codeAtomRealizesSlice`. -/
@[expose] def fastCodeAtomRealizesSlice (atom : CodeAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes atom.bytes) fun cLen =>
  withBV64 (pl.atomAddr atom.id) fun base =>
  fastCodeAtomRealizesSliceWithBaseAndLen base cLen atom pl slice

theorem fastCodeAtomRealizesSlice_eq (atom : CodeAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) :
    fastCodeAtomRealizesSlice atom pl slice = codeAtomRealizesSlice atom pl slice := by
  unfold fastCodeAtomRealizesSlice fastCodeAtomRealizesSliceWithBaseAndLen codeAtomRealizesSlice
  simp only [withNat_eq, withBV64_eq, fastLenBytes_eq_length]
  cases hs : (slice.length == atom.bytes.length)
  · simp [Bool.false_and]
  · have hlen : atom.bytes.length = slice.length := (beq_iff_eq.mp hs).symm
    simp only [Bool.true_and]
    rw [fastCodeAtomRealizesBytes_eq pl (pl.atomAddr atom.id) 0 atom.bytes slice
      (sortRelocsByOffset atom.relocs) hlen]

theorem fastCodeAtomRealizesSlice_sound {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (h : fastCodeAtomRealizesSlice atom pl slice = true) :
    codeAtomRealizesSlice atom pl slice = true := by
  rwa [← fastCodeAtomRealizesSlice_eq]

/-! ### x86-64 `PT_LOAD`, Code-Atom, Data-Atom, & `.bss` Witness Checkers -/

/-- Bounded-depth x86-64 mirror of `elf64HeaderOk` using `fastLenBytes`. -/
abbrev fastElf64HeaderOk (hdrBytes : List (BitVec 8)) (ePhnum : Nat) : Bool :=
  FastElfCore.fastElf64HeaderOkFor 62 hdrBytes ePhnum

/-- WHNF-guarded mirror of `phdrMapsFileSlice` (`EM_X86_64 = 62`). -/
abbrev fastPhdrMapsFileSlice (hdrBytes : List (BitVec 8))
    (ePhnum fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) : Bool :=
  AtomSep.ObjLink.fastPhdrMapsFileSliceFor 62 hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags

theorem fastPhdrMapsFileSlice_eq (hdrBytes : List (BitVec 8))
    (ePhnum fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) :
    fastPhdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags =
      phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags :=
  AtomSep.ObjLink.fastPhdrMapsFileSliceFor_eq 62 hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags

theorem fastPhdrMapsFileSlice_sound {hdrBytes : List (BitVec 8)}
    {ePhnum fileOff : Nat} {vaddr : BitVec 64} {len wantFlags forbidFlags : Nat}
    (h : fastPhdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true) :
    phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true :=
  AtomSep.ObjLink.fastPhdrMapsFileSliceFor_sound h

/-- `O(|atom| + |relocs|)` WHNF-guarded mirror of `checkPhdrSliceCodeAtom`. -/
@[expose] def fastCheckPhdrSliceCodeAtom (hdrBytes : List (BitVec 8)) (fileOff : Nat)
    (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  withNat (AsmCore.Process.listReadU16LE hdrBytes 56) fun ePhnum =>
  withNat (fastLenBytes atom.bytes) fun cLen =>
  withBV64 (pl.atomAddr atom.id) fun base =>
  fastPhdrMapsFileSlice hdrBytes ePhnum fileOff base cLen 5 2 &&
  fastCodeAtomRealizesSliceWithBaseAndLen base cLen atom pl slice

theorem fastCheckPhdrSliceCodeAtom_sound {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastCheckPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true := by
  have h1 : fastCheckPhdrSliceCodeAtom hdrBytes fileOff atom pl slice =
      (let ePhnum := AsmCore.Process.listReadU16LE hdrBytes 56
       fastPhdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.bytes.length 5 2 &&
       fastCodeAtomRealizesSlice atom pl slice) := by
    unfold fastCheckPhdrSliceCodeAtom fastCodeAtomRealizesSlice
    simp only [withNat_eq, withBV64_eq, fastLenBytes_eq_length]
  rw [h1] at h
  unfold checkPhdrSliceCodeAtom
  simp only [fastPhdrMapsFileSlice_eq, fastCodeAtomRealizesSlice_eq] at h
  exact h

/-! ### x86-64 Specializations of Architecture-Neutral Data-Atom Checkers -/

abbrev fastDataBytesSortedRaw (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64) :
    List RelocSite → Nat → List (BitVec 8) → List (BitVec 8) → Bool :=
  AtomSep.ObjLink.fastDataBytesSortedRawFor x86RelocArch atomSize pl base

abbrev DataRelocRes := AtomSep.ObjLink.DataRelocResFor RelocSite

abbrev fastDataBytesSorted (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64)
    (relocs : List RelocSite) (off : Nat) (ar sr : List (BitVec 8)) : Bool :=
  AtomSep.ObjLink.fastDataBytesSortedFor x86RelocArch atomSize pl base relocs off ar sr

abbrev fastDataBytesLoopStep (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64)
    (ih : Nat → List RelocSite → List (BitVec 8) → List (BitVec 8) → Bool)
    (off : Nat) (cur : List RelocSite) (atomRest sliceRest : List (BitVec 8)) : Bool :=
  AtomSep.ObjLink.fastDataBytesLoopStepFor x86RelocArch atomSize pl base ih off cur atomRest sliceRest

abbrev fastDataBytesLoop (atomSize : Nat) (pl : LinkPlacement) (base : BitVec 64) :
    Nat → Nat → List RelocSite → List (BitVec 8) → List (BitVec 8) → Bool :=
  AtomSep.ObjLink.fastDataBytesLoopFor x86RelocArch atomSize pl base

abbrev fastDataAtomRealizesSliceWithBase (base : BitVec 64) (atom : ObjDataAtom)
    (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  AtomSep.ObjLink.fastDataAtomRealizesSliceWithBaseFor x86RelocArch base atom pl slice

/-- `O(|atom| + |relocs|)` WHNF-guarded mirror of `dataAtomRealizesSlice`. -/
abbrev fastDataAtomRealizesSlice (atom : ObjDataAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) : Bool :=
  AtomSep.ObjLink.fastDataAtomRealizesSliceFor x86RelocArch atom pl slice

theorem fastDataAtomRealizesSlice_eq (atom : ObjDataAtom) (pl : LinkPlacement)
    (slice : List (BitVec 8)) :
    fastDataAtomRealizesSlice atom pl slice = dataAtomRealizesSlice atom pl slice :=
  AtomSep.ObjLink.fastDataAtomRealizesSliceFor_eq x86RelocArch atom pl slice

theorem fastDataAtomRealizesSlice_sound {atom : ObjDataAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)}
    (h : fastDataAtomRealizesSlice atom pl slice = true) :
    dataAtomRealizesSlice atom pl slice = true :=
  AtomSep.ObjLink.fastDataAtomRealizesSliceFor_sound h

/-- `O(|atom|)` WHNF-guarded mirror of `checkPhdrSliceRODataAtom`. -/
abbrev fastCheckPhdrSliceRODataAtom (hdrBytes : List (BitVec 8))
    (fileOff : Nat) (atom : ObjDataAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  AtomSep.ObjLink.fastCheckPhdrSliceRODataAtomFor x86RelocArch hdrBytes fileOff atom pl slice

theorem fastCheckPhdrSliceRODataAtom_sound {hdrBytes : List (BitVec 8)} {fileOff : Nat}
    {atom : ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastCheckPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true :=
  AtomSep.ObjLink.fastCheckPhdrSliceRODataAtomFor_sound h

/-- `O(ePhnum)` WHNF-guarded mirror of `checkPhdrBssDataAtom`. -/
abbrev fastCheckPhdrBssDataAtom (hdrBytes : List (BitVec 8))
    (atom : ObjDataAtom) (pl : LinkPlacement) : Bool :=
  AtomSep.ObjLink.fastCheckPhdrBssDataAtomFor x86RelocArch hdrBytes atom pl

theorem fastCheckPhdrBssDataAtom_sound {hdrBytes : List (BitVec 8)}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (h : fastCheckPhdrBssDataAtom hdrBytes atom pl = true) :
    checkPhdrBssDataAtom hdrBytes atom pl = true :=
  AtomSep.ObjLink.fastCheckPhdrBssDataAtomFor_sound h

/-! ### Pre-Parsed `PT_LOAD` Witness Checkers (`O(1)` Header Validation Per Module) -/

/-- Validated x86-64 ELF64 header and pre-parsed `PT_LOAD` table witness for `hdrBytes`. -/
abbrev ParsedPhdrValid (hdrBytes : List (BitVec 8)) (ePhnum : Nat)
    (loads : List ParsedPtLoad) : Prop :=
  AtomSep.ObjLink.ParsedPhdrValidFor 62 hdrBytes ePhnum loads

abbrev fastCheckParsedPhdrValid (hdrBytes : List (BitVec 8)) (ePhnum : Nat)
    (loads : List ParsedPtLoad) : Bool :=
  AtomSep.ObjLink.fastCheckParsedPhdrValidFor 62 hdrBytes ePhnum loads

theorem fastParsedPhdrValid_sound {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad}
    (h : fastCheckParsedPhdrValid hdrBytes ePhnum loads = true) :
    ParsedPhdrValid hdrBytes ePhnum loads :=
  AtomSep.ObjLink.fastParsedPhdrValidFor_sound h

theorem fastPhdrMapsWithLoads_eq {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    (fileOff : Nat) (vaddr : BitVec 64) (len wantFlags forbidFlags : Nat) :
    fastPhdrMapsWithLoads loads fileOff vaddr len wantFlags forbidFlags =
      phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags :=
  AtomSep.ObjLink.fastPhdrMapsWithLoadsFor_eq hv fileOff vaddr len wantFlags forbidFlags

theorem fastPhdrMapsWithLoads_sound {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {vaddr : BitVec 64} {len wantFlags forbidFlags : Nat}
    (h : fastPhdrMapsWithLoads loads fileOff vaddr len wantFlags forbidFlags = true) :
    phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr len wantFlags forbidFlags = true :=
  AtomSep.ObjLink.fastPhdrMapsWithLoadsFor_sound hv h

/-- Pre-parsed `PT_LOAD` variant of `fastCheckPhdrSliceCodeAtom`. -/
@[expose] def fastCheckCodeAtomWithLoads (loads : List ParsedPtLoad) (fileOff : Nat)
    (atom : CodeAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  withNat (fastLenBytes atom.bytes) fun cLen =>
  withBV64 (pl.atomAddr atom.id) fun base =>
  loads.any (parsedEntryMapsFileSlice fileOff base cLen 5 2) &&
  fastCodeAtomRealizesSliceWithBaseAndLen base cLen atom pl slice

theorem fastCheckCodeAtomWithLoads_sound {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : CodeAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastCheckCodeAtomWithLoads loads fileOff atom pl slice = true) :
    checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true := by
  have h1 : fastCheckCodeAtomWithLoads loads fileOff atom pl slice =
      (fastPhdrMapsWithLoads loads fileOff (pl.atomAddr atom.id) atom.bytes.length 5 2 &&
       fastCodeAtomRealizesSlice atom pl slice) := by
    unfold fastCheckCodeAtomWithLoads fastPhdrMapsWithLoads fastCodeAtomRealizesSlice
    simp only [withNat_eq, withBV64_eq, fastLenBytes_eq_length]
  rw [h1] at h
  unfold checkPhdrSliceCodeAtom
  dsimp only
  rw [hv.phnum_eq]
  simp only [fastPhdrMapsWithLoads_eq hv, fastCodeAtomRealizesSlice_eq] at h
  exact h

abbrev fastCheckRODataAtomWithLoads (loads : List ParsedPtLoad)
    (fileOff : Nat) (atom : ObjDataAtom) (pl : LinkPlacement) (slice : List (BitVec 8)) : Bool :=
  AtomSep.ObjLink.fastCheckRODataAtomWithLoadsFor x86RelocArch loads fileOff atom pl slice

theorem fastCheckRODataAtomWithLoads_sound {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {fileOff : Nat} {atom : ObjDataAtom} {pl : LinkPlacement} {slice : List (BitVec 8)}
    (h : fastCheckRODataAtomWithLoads loads fileOff atom pl slice = true) :
    checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true :=
  AtomSep.ObjLink.fastCheckRODataAtomWithLoadsFor_sound hv h

abbrev fastCheckBssAtomWithLoads (loads : List ParsedPtLoad)
    (atom : ObjDataAtom) (pl : LinkPlacement) : Bool :=
  AtomSep.ObjLink.fastCheckBssAtomWithLoadsFor x86RelocArch loads atom pl

theorem fastCheckBssAtomWithLoads_sound {hdrBytes : List (BitVec 8)} {ePhnum : Nat}
    {loads : List ParsedPtLoad} (hv : ParsedPhdrValid hdrBytes ePhnum loads)
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (h : fastCheckBssAtomWithLoads loads atom pl = true) :
    checkPhdrBssDataAtom hdrBytes atom pl = true :=
  AtomSep.ObjLink.fastCheckBssAtomWithLoadsFor_sound hv h

end X86.ObjLink

end
