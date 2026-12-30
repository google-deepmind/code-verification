/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.X86.Object.ObjUnit
public import ProofLib.X86.Process.ElfInit
public import ProofLib.Core.Object.StaticTypesCore
public import ProofLib.Core.Process.FastElfCore
public import ProofLib.Core.Process.FastPlacementCore
public import ProofLib.Core.Process.StaticCarveCore
public meta import Lean
public meta import AsmCore.Surface.IncludeBytes
public meta import ProofLib.X86.Object.ObjUnit
public meta import ProofLib.X86.Process.ElfInit
public meta import ProofLib.Core.Object.StaticTypesCore
public meta import ProofLib.Core.Process.FastElfCore
public meta import ProofLib.Core.Process.FastPlacementCore
public meta import ProofLib.Core.Process.StaticCarveCore

/-!
# Declarative Static x86-64 ELF64 Memory Carving & Context Projection (`ProofLib.X86.Process.StaticCarve`)

- **Layer / Role**: Untrusted whole-binary static linking automation (`ProofLib.X86.Process`,
  instantiating `ProofLib.Process.StaticCarveCore` for x86-64 `EM_X86_64 = 62` with zero `Iris`
  or `Arm64` imports).
- **Purpose & Key Exports**:
  1. Re-exports `StaticElfConfig`, `StaticAtomEntry`, and `StaticAtomKind` under `X86.ObjLink`,
     plus `B4K`/`Quad` page extraction and `checkElfHeaderSummary` / `fastCheckElfDesc` instantiated
     at `X86.Process.x86ElfCfg`.
  2. Per-interval `StaticAtomKind` carving soundness lemmas (`carve_leaf_*`, `carve_merge_*`,
     `carve_root_*`), `world_init_of_carve_static`, and `elfRunsTo_of_carve_static` taking
     carved static atoms directly into `X86.Process.ElfRunsTo`.
  3. `elab_x86_static_carve <stem> from <elfBytes> using <cfg> (masking [s1, ...])?` command
     elaborator (with `scoped` `elab_static_carve` alias) and `extract_x86_loaded_ctx` /
     `extract_x86_writable_init` spatial extraction tactics delegating directly to
     `StaticCarveCore`.
-/

set_option autoImplicit false
public section
namespace X86.Process
open AsmCore AsmCore.Process AtomSep AtomSep.IPM FastElfCore ElfInitCore ElfInitWorldCore StaticCarveCore
open X86 X86.ObjLink
open scoped X86.SepNotation

/-! ## 1. Shared `StaticCarveCore` & `FastElfCore` x86-64 Instantiations -/

export StaticCarveCore (
  Quad B4 B16 B64 B256 B1K B4K
  quadCons b1Cons b4Cons b16Cons b64Cons b256Cons b1kCons b4kCons
  quadDrop b1Drop b4Drop b16Drop b64Drop b256Drop b1kDrop b4kDrop
  flattenPages fastHasExactLen dropPages pageDrop pageExtract
  flattenPages_length pageDrop_eq pageExtract_eq_drop_take
  slice_eq_of_pageExtract hdr_eq_of_pageExtract
  slice_eq_of_pageExtract_dec hdr_eq_of_pageExtract_dec
  RegionSummary regionToSummary insertRegionSummary
  skipBytesAndCont hasNulByte fastHasNul drop4Bytes drop24Bytes
  checkSymtabEntries checkSymtabBounds checkSymtabSummary
  staticRangeDom staticRangeDom_zero_eq
  checkNoPtTls phdr_no_pt_tls_of_bool
)
/-- Monomorphic projections of x86-64 object-atom descriptors (1-argument arity for `StaticCarveCore`). -/
@[expose] def codeAtomId (a : CodeAtom) : AtomId := a.id
@[expose] def codeAtomRelocs (a : CodeAtom) : List RelocSite := a.relocs
@[expose] def objDataAtomId (a : ObjDataAtom) : AtomId := a.id
@[expose] def objDataAtomRelocs (a : ObjDataAtom) : List RelocSite := a.relocs
@[expose] def relocSiteTarget (r : RelocSite) : TargetRef := r.target
noncomputable abbrev checkElfHeaderSummary (pages : List B4K) (tail : List (BitVec 8))
    (numFull lastLen symWin : Nat) (entry phdrVaddr : BitVec 64) (phnum maxBrk : Nat) : Bool :=
  checkElfHeaderSummaryFor x86ElfCfg pages tail numFull lastLen symWin entry phdrVaddr phnum maxBrk
/-- Soundness of the segment-body-free `checkElfHeaderSummary` validator against `X86.Process.parseElf`. -/
theorem checkElfHeaderSummary_sound
    {elfBytes : List (BitVec 8)} {pages : List B4K} {tail : List (BitVec 8)}
    {numFull lastLen symWin : Nat}
    {entry phdrVaddr : BitVec 64} {phnum maxBrk : Nat}
    (helf : elfBytes = flattenPages pages tail)
    (hok : checkElfHeaderSummary pages tail numFull lastLen symWin entry phdrVaddr phnum maxBrk = true) :
    ∃ img,
      parseElf elfBytes = .ok img ∧
      imageWellFormed img = true ∧
      img.entry = entry ∧
      img.phdrVaddr = phdrVaddr ∧
      img.phent = 56 ∧
      img.phnum = phnum ∧
      img.brkStart.toNat ≤ maxBrk :=
  checkElfHeaderSummaryFor_sound helf hok
/-- Fast symbol-table-free ELF64 descriptor checker instantiated at `x86ElfCfg`. -/
noncomputable abbrev fastCheckElfDesc (bytes : List (BitVec 8)) (desc : FastElfDesc) : Bool :=
  fastCheckElfDescFor x86ElfCfg bytes desc
/-- Soundness of `fastCheckElfDesc` against `X86.Process.parseElf`. -/
theorem parse_ok_of_fastCheckElfDesc
    {bytes : List (BitVec 8)} {desc : FastElfDesc} {bound : Nat}
    (hcheck : fastCheckElfDesc bytes desc = true)
    (hbrk : decide (desc.brkStart.toNat ≤ bound) = true) :
    ∃ img,
      parseElf bytes = .ok img ∧
      imageWellFormed img = true ∧
      img.entry = desc.entry ∧
      img.phdrVaddr = desc.phdrVaddr ∧
      img.phent = desc.phent ∧
      img.phnum = desc.phnum ∧
      img.brkStart.toNat ≤ bound :=
  FastElfCore.parseFor_ok_of_fastCheckElfDesc hcheck hbrk

/-! ## 2. Binary-Tree `memPool` Carving Combinators & Whole-Binary Linking Theorems -/

theorem memPool_split_staticRange (m : X86.Memory) {lo cut hi : Nat}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true) :
    X86.memPool m (staticRangeDom lo hi) =
      (X86.memPool m (staticRangeDom lo cut) ∗ X86.memPool m (staticRangeDom cut hi)) :=
  memPool_split_staticRange_core x86WorldOps m hle1 hle2
theorem memPool_sub_addrRange (m : X86.Memory) {lo hi : Nat} {vaddr : BitVec 64} {size : Nat}
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true) :
    X86.memPool m (staticRangeDom lo hi) ⊢ X86.memPool m (addrRangeDom vaddr size) :=
  memPool_sub_addrRange_core x86WorldOps m hlo hhi hbound
theorem carve_leaf_rawRoSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr size 4 2 = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> X86.ptsTo vaddr .discarded slice := by
  rcases hload with ⟨_, hload⟩
  exact X86.Entails.trans (memPool_sub_addrRange s0.mem hlo hhi hbound)
    (X86.Entails.trans (memPool_of_phdrMapsFileSlice_ro hparse hload hhdr hslice hphdr)
      (X86.bupd_intro _))
theorem carve_leaf_rawRelroSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr size 6 1 = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> X86.ptsTo vaddr .discarded slice := by
  rcases hload with ⟨_, hload⟩
  exact X86.Entails.trans (memPool_sub_addrRange s0.mem hlo hhi hbound)
    (X86.Entails.trans (X86.Entails.of_eq (memPool_of_phdrMapsFileSlice_rw hparse hload hhdr hslice hphdr))
      (X86.ptsTo_persist vaddr Qp.full slice))
theorem carve_leaf_codeSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.bytes.length = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hcheck : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> CodeAtomLoaded atom pl := by
  rcases hload with ⟨_, hload⟩
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact X86.Entails.trans hsub
    (X86.Entails.trans (CodeAtomLoaded.of_checkPhdrSlice hparse hload hhdr hslice hcheck)
      (X86.bupd_intro _))
theorem carve_leaf_codePhdrAndRealizes {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.bytes.length = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id)
      atom.bytes.length 5 2 = true)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> CodeAtomLoaded atom pl := by
  rcases hload with ⟨_, hload⟩
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact X86.Entails.trans hsub
    (X86.Entails.trans (CodeAtomLoaded.of_phdrAndRealizes hparse hload hhdr hslice hphdr hreal)
      (X86.bupd_intro _))
theorem carve_leaf_codeSlice_fast {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hslen : slice.length = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hcheck : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> CodeAtomLoaded atom pl := by
  have hreal : codeAtomRealizesSlice atom pl slice = true := (Bool.and_eq_true_iff.mp hcheck).2
  have hlen := (codeAtomRealizesSlice_bounds hreal).1
  exact carve_leaf_codeSlice hparse hload hhdr hlo hhi hbound hv (hlen.symm.trans hslen) hslice hcheck
theorem carve_leaf_codePhdrAndRealizes_fast {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hslen : slice.length = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id)
      atom.bytes.length 5 2 = true)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> CodeAtomLoaded atom pl := by
  have hlen := (codeAtomRealizesSlice_bounds hreal).1
  exact carve_leaf_codePhdrAndRealizes hparse hload hhdr hlo hhi hbound hv
    (hlen.symm.trans hslen) hslice hphdr hreal
theorem carve_leaf_roDataSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hcheck : checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> RODataAtomLoaded atom pl := by
  rcases hload with ⟨_, hload⟩
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact X86.Entails.trans hsub (RODataAtomLoaded.of_checkPhdrSlice hparse hload hhdr hslice hcheck)
theorem carve_leaf_relroDataAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> RODataAtomLoaded atom pl := by
  rcases hload with ⟨_, hload⟩
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact X86.Entails.trans hsub (RODataAtomLoaded.of_phdrRw_freeze hparse hload hhdr hslice hphdr hreal)
theorem carve_leaf_gotSlot_ro {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff : Nat} {vaddr : BitVec 64}
    {pl : LinkPlacement} {tgt : TargetRef}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + 8 ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.gotSlot tgt = vaddr)
    (hslice : slice = (elfBytes.drop fileOff).take 8)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 4 2 = true)
    (hval : slice = AsmCore.Obj.bytesLE 8 (pl.targetBase tgt)) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> GotSlotFrozen pl tgt := by
  rcases hload with ⟨_, hload⟩
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv] at hsub
  exact X86.Entails.trans hsub
    (X86.Entails.trans (GotSlotFrozen.of_phdr_ro hparse hload hhdr hslice hphdr hval)
      (X86.bupd_intro _))
theorem carve_leaf_gotSlot_rw {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff : Nat} {vaddr : BitVec 64}
    {pl : LinkPlacement} {tgt : TargetRef}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + 8 ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.gotSlot tgt = vaddr)
    (hslice : slice = (elfBytes.drop fileOff).take 8)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 6 1 = true)
    (hval : slice = AsmCore.Obj.bytesLE 8 (pl.targetBase tgt)) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> GotSlotFrozen pl tgt := by
  rcases hload with ⟨_, hload⟩
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv] at hsub
  exact X86.Entails.trans hsub (GotSlotFrozen.of_phdr_rw hparse hload hhdr hslice hphdr hval)
theorem carve_leaf_rwDataAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> RWDataAtomInit atom pl := by
  rcases hload with ⟨_, hload⟩
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact X86.Entails.trans hsub
    (X86.Entails.trans (RWDataAtomInit.of_phdrAndRealizes hparse hload hhdr hslice hphdr hreal)
      (X86.bupd_intro _))
theorem carve_leaf_bssDataAtom {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes : List (BitVec 8)} {ePhnum lo hi size : Nat} {vaddr : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hcheck : checkPhdrBssDataAtom hdrBytes atom pl = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> BssDataAtomInit atom pl := by
  rcases hload with ⟨_, hload⟩
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  exact X86.Entails.trans hsub
    (X86.Entails.trans (BssDataAtomInit.of_checkPhdrBss hparse hload hhdr hcheck)
      (X86.bupd_intro _))
theorem carve_leaf_bssInFileSlice {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : X86.State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum lo hi fileOff size : Nat} {vaddr : BitVec 64}
    {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : parseElf elfBytes = .ok img)
    (hload : ∃ cpu, loadState img inputs cpu = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hzero : (atom.relocs.isEmpty && atom.bytes.all (· == 0#8)) = true) :
    X86.memPool s0.mem (staticRangeDom lo hi) ⊢ |==> BssDataAtomInit atom pl := by
  rcases hload with ⟨_, hload⟩
  have hsub := memPool_sub_addrRange s0.mem hlo hhi hbound
  rw [← hv, ← hsz] at hsub
  rw [← hsz] at hslice
  exact X86.Entails.trans hsub
    (X86.Entails.trans
      (X86.Entails.trans (RWDataAtomInit.of_phdrAndRealizes hparse hload hhdr hslice hphdr hreal)
        (BssDataAtomInit.of_rwDataAtomInit_zero hzero))
      (X86.bupd_intro _))
theorem carve_leaf_eq {m : X86.Memory} {lo hi : Nat} {P Q : X86.SepProp}
    (h : X86.memPool m (staticRangeDom lo hi) ⊢ |==> P) (heq : P = Q) :
    X86.memPool m (staticRangeDom lo hi) ⊢ |==> Q :=
  carve_leaf_eq_core x86WorldOps h heq
theorem carve_merge_adj {m : X86.Memory} {lo cut hi : Nat} {L R : X86.SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : X86.memPool m (staticRangeDom lo cut) ⊢ |==> L) (hr : X86.memPool m (staticRangeDom cut hi) ⊢ |==> R) :
    X86.memPool m (staticRangeDom lo hi) ⊢ |==> (L ∗ R) := carve_merge_adj_core x86WorldOps hle1 hle2 hl hr
theorem carve_merge_wp {m : X86.Memory} {lo cut hi : Nat} {W1 P2 : X86.SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : X86.memPool m (staticRangeDom lo cut) ⊢ |==> W1) (hr : X86.memPool m (staticRangeDom cut hi) ⊢ |==> P2) :
    X86.memPool m (staticRangeDom lo hi) ⊢ |==> (P2 ∗ W1) := carve_merge_wp_core x86WorldOps hle1 hle2 hl hr
theorem carve_merge_pb {m : X86.Memory} {lo cut hi : Nat} {P1 P2 W2 : X86.SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : X86.memPool m (staticRangeDom lo cut) ⊢ |==> P1) (hr : X86.memPool m (staticRangeDom cut hi) ⊢ |==> (P2 ∗ W2)) :
    X86.memPool m (staticRangeDom lo hi) ⊢ |==> ((P1 ∗ P2) ∗ W2) := carve_merge_pb_core x86WorldOps hle1 hle2 hl hr
theorem carve_merge_bp {m : X86.Memory} {lo cut hi : Nat} {P1 W1 P2 : X86.SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : X86.memPool m (staticRangeDom lo cut) ⊢ |==> (P1 ∗ W1)) (hr : X86.memPool m (staticRangeDom cut hi) ⊢ |==> P2) :
    X86.memPool m (staticRangeDom lo hi) ⊢ |==> ((P1 ∗ P2) ∗ W1) := carve_merge_bp_core x86WorldOps hle1 hle2 hl hr
theorem carve_merge_wb {m : X86.Memory} {lo cut hi : Nat} {W1 P2 W2 : X86.SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : X86.memPool m (staticRangeDom lo cut) ⊢ |==> W1) (hr : X86.memPool m (staticRangeDom cut hi) ⊢ |==> (P2 ∗ W2)) :
    X86.memPool m (staticRangeDom lo hi) ⊢ |==> (P2 ∗ (W1 ∗ W2)) := carve_merge_wb_core x86WorldOps hle1 hle2 hl hr
theorem carve_merge_bw {m : X86.Memory} {lo cut hi : Nat} {P1 W1 W2 : X86.SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : X86.memPool m (staticRangeDom lo cut) ⊢ |==> (P1 ∗ W1)) (hr : X86.memPool m (staticRangeDom cut hi) ⊢ |==> W2) :
    X86.memPool m (staticRangeDom lo hi) ⊢ |==> (P1 ∗ (W1 ∗ W2)) := carve_merge_bw_core x86WorldOps hle1 hle2 hl hr
theorem carve_merge_bb {m : X86.Memory} {lo cut hi : Nat} {P1 W1 P2 W2 : X86.SepProp}
    (hle1 : decide (lo ≤ cut) = true) (hle2 : decide (cut ≤ hi) = true)
    (hl : X86.memPool m (staticRangeDom lo cut) ⊢ |==> (P1 ∗ W1)) (hr : X86.memPool m (staticRangeDom cut hi) ⊢ |==> (P2 ∗ W2)) :
    X86.memPool m (staticRangeDom lo hi) ⊢ |==> ((P1 ∗ P2) ∗ (W1 ∗ W2)) := carve_merge_bb_core x86WorldOps hle1 hle2 hl hr
theorem carve_root_both {m : X86.Memory} {bound : Nat} {P W : X86.SepProp}
    (h : X86.memPool m (staticRangeDom 0 bound) ⊢ |==> (P ∗ W)) :
    X86.memPool m (fun a => decide (a.toNat < bound)) ⊢ |==> (P ∗ W) := carve_root_both_core x86WorldOps h
theorem carve_root_pers {m : X86.Memory} {bound : Nat} {P : X86.SepProp}
    (h : X86.memPool m (staticRangeDom 0 bound) ⊢ |==> P) :
    X86.memPool m (fun a => decide (a.toNat < bound)) ⊢ |==> (P ∗ X86.emp) := carve_root_pers_core x86WorldOps h
theorem carve_root_rw {m : X86.Memory} {bound : Nat} {W : X86.SepProp}
    (h : X86.memPool m (staticRangeDom 0 bound) ⊢ |==> W) :
    X86.memPool m (fun a => decide (a.toNat < bound)) ⊢ |==> (X86.emp ∗ W) := carve_root_rw_core x86WorldOps h
theorem carve_root_empty (m : X86.Memory) (bound : Nat) :
    X86.memPool m (fun a => decide (a.toNat < bound)) ⊢ |==> (X86.emp ∗ X86.emp) := carve_root_empty_core x86WorldOps m bound
private theorem world_init_carve_step {Full H M SB EL L W Q : X86.SepProp}
    (hinit : Full ⊢ |==> (((H ∗ M) ∗ SB) ∗ EL)) (hcarve : M ⊢ |==> (L ∗ W))
    (h2 : (H ∗ (L ∗ W) ∗ (SB ∗ EL)) = Q) :
    Full ⊢ |==> Q := by
  refine X86.Entails.trans hinit (X86.bupd_bind ?_)
  rw [show (((H ∗ M) ∗ SB) ∗ EL) = (H ∗ (M ∗ (SB ∗ EL))) by ac_rfl]
  refine X86.Entails.trans (X86.bupd_frame_mid hcarve) (X86.bupd_mono ?_)
  rw [h2]; exact X86.Entails.rfl
/-- Combine `loadState_world_init` with any static lower-memory carving proof `hcarve` to carve `X86.fullStateWorld s0` directly into `(LoadedCtx, regsOwn, ExecveStackLayout, StackBelow, WritableInit, fsBaseOwn, gsBaseOwn, stdio, fsOwn)`. -/
theorem world_init_of_carve_static {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {LoadedCtx WritableInit : X86.SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hparse : parseElf elfBytes = .ok img) (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr) (hphent : img.phent = 56) (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ProcessInputs.Valid inputs) (hload : loadState img inputs cpu = .ok s0) :
    X86.fullStateWorld s0 ⊢
      |==> (LoadedCtx ∗
            X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
            ExecveStackLayout (s0.regs.get .rsp) inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
            X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
            X86.fsOwn .full (initFsState inputs).entries) := by
  have hinit := loadState_world_init hvalid hbrk hload
  rw [hphdr, hphent, hphnum, hentry] at hinit; simp only [← X86.sepConj_assoc] at hinit
  exact world_init_carve_step hinit (hcarve hparse hload) (by ac_rfl)
/-- End-to-end static ELF linking adequacy: combine a static parse/carve proof with an `X86.Reaches` proof on the carved atoms and initial x86-64 state to prove `X86.Process.ElfRunsTo`. -/
theorem elfRunsTo_of_carve_static {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {cpuPre : CpuProfile → Prop}
    {LoadedCtx WritableInit : X86.SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hparse : parseElf elfBytes = .ok img) (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr) (hphent : img.phent = 56) (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hreach : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      X86.Reaches ⟨prog, post inputs, fun s => oom inputs (MtState.ofSingle s), fun _ => False⟩ entry
        (LoadedCtx ∗
         X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
         ExecveStackLayout (s0.regs.get .rsp) inputs phdrVaddr 56 ePhnum entry ∗
         StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
         WritableInit ∗
         X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
         X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
         X86.fsOwn .full (initFsState inputs).entries)
        (fun _ => ⌜False⌝))
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches hparse hbrk hvalid (fun inputs s0 hpre hs0 => by
    rw [hentry]
    exact X86.Reaches.bupd_left
      (world_init_of_carve_static (hcarve inputs s0) hparse hentry hphdr hphent hphnum hbrk
        (hvalid inputs hpre) hs0)
      (hreach inputs s0 hpre hs0)) hNoExt hMode hOom
/-- Combine `loadState_world_init_at g` with a static lower-memory carving proof `hcarve`, threading `brkOwn`, `physMemOwn`, `fdCredit`, `vaSlotsAt g`, and `sigStateOwn`. -/
theorem world_init_of_carve_static_at (g : AtomSep.VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {LoadedCtx WritableInit : X86.SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hparse : parseElf elfBytes = .ok img) (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr) (hphent : img.phent = 56) (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ProcessInputs.Valid inputs) (hload : loadState img inputs cpu = .ok s0) :
    X86.fullStateWorldAt g s0 ⊢
      |==> (LoadedCtx ∗
            X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
            ExecveStackLayout (s0.regs.get .rsp) inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
            X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
            X86.fsOwn .full (initFsState inputs).entries ∗
            X86.brkOwn img.brkStart img.brkStart ∗
            X86.physMemOwn inputs.init.physMemAvail ∗
            X86.fdCredit (FsState.maxOpenFds - 3) ∗
            X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗
            X86.sigStateOwn (fun _ => {}) {} 0#64 0#64) := by
  have hinit := loadState_world_init_at g hvalid hbrk hload
  rw [hphdr, hphent, hphnum, hentry] at hinit; simp only [← X86.sepConj_assoc] at hinit
  exact world_init_carve_step hinit (hcarve hparse hload) (by dsimp only [X86.sigStateOwn]; ac_rfl)
/-- End-to-end static ELF linking adequacy threading VM, FD-credit, VA-slot (`g`), and signal ownership. -/
theorem elfRunsTo_of_carve_static_with_vm (g : AtomSep.VaGranularity)
    {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {cpuPre : CpuProfile → Prop}
    {LoadedCtx WritableInit : X86.SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hparse : parseElf elfBytes = .ok img) (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr) (hphent : img.phent = 56) (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hreach : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      X86.Reaches ⟨prog, post inputs, fun s => oom inputs (MtState.ofSingle s), fun _ => False⟩ entry
        (LoadedCtx ∗
         X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
         ExecveStackLayout (s0.regs.get .rsp) inputs phdrVaddr 56 ePhnum entry ∗
         StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
         WritableInit ∗
         X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
         X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
         X86.fsOwn .full (initFsState inputs).entries ∗
         X86.brkOwn img.brkStart img.brkStart ∗
         X86.physMemOwn inputs.init.physMemAvail ∗
         X86.fdCredit (FsState.maxOpenFds - 3) ∗
         X86.vaSlotsAt g (X86.x86VaInitSupply g) ∗
         X86.sigStateOwn (fun _ => {}) {} 0#64 0#64)
        (fun _ => ⌜False⌝))
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches_at g hparse hbrk hvalid (fun inputs s0 hpre hs0 => by
    rw [hentry]
    exact X86.Reaches.bupd_left
      (world_init_of_carve_static_at g (hcarve inputs s0) hparse hentry hphdr hphent hphnum hbrk
        (hvalid inputs hpre) hs0)
      (hreach inputs s0 hpre hs0)) hNoExt hMode hOom
/-- Combine `loadState_world_init_brk` with a static lower-memory carving proof `hcarve`, threading `brkOwn`, `brkUnmapped (AsmCore.pageAlignUp img.brkStart.toNat) STACK_BASE_MIN`, and `physMemOwn`. -/
theorem world_init_of_carve_static_brk {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {cpu : CpuProfile} {s0 : X86.State}
    {LoadedCtx WritableInit : X86.SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hcarve : parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hparse : parseElf elfBytes = .ok img) (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr) (hphent : img.phent = 56) (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ProcessInputs.Valid inputs) (hload : loadState img inputs cpu = .ok s0) :
    X86.fullStateWorldBrk (AsmCore.pageAlignUp img.brkStart.toNat) STACK_BASE_MIN s0 ⊢
      |==> (LoadedCtx ∗
            X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
            ExecveStackLayout (s0.regs.get .rsp) inputs phdrVaddr 56 ePhnum entry ∗
            StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
            WritableInit ∗
            X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
            X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
            X86.fsOwn .full (initFsState inputs).entries ∗
            X86.brkOwn img.brkStart img.brkStart ∗
            X86.brkUnmapped (AsmCore.pageAlignUp img.brkStart.toNat) STACK_BASE_MIN ∗
            X86.physMemOwn inputs.init.physMemAvail) := by
  have hinit := loadState_world_init_brk (lo := AsmCore.pageAlignUp img.brkStart.toNat)
    (hi := STACK_BASE_MIN) hvalid hbrk hload
  rw [hphdr, hphent, hphnum, hentry] at hinit; simp only [← X86.sepConj_assoc] at hinit
  exact world_init_carve_step hinit (hcarve hparse hload) (by ac_rfl)
/-- End-to-end static ELF linking adequacy threading `brkOwn`, `brkUnmapped (AsmCore.pageAlignUp img.brkStart.toNat) STACK_BASE_MIN`, and `physMemOwn`. -/
theorem elfRunsTo_of_carve_static_brk {elfBytes : List (BitVec 8)} {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → MtState → Prop} {prog : X86.Program}
    {cpuPre : CpuProfile → Prop}
    {LoadedCtx WritableInit : X86.SepProp}
    {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
    (hparse : parseElf elfBytes = .ok img) (hentry : img.entry = entry)
    (hphdr : img.phdrVaddr = phdrVaddr) (hphent : img.phent = 56) (hphnum : img.phnum = ePhnum)
    (hbrk : img.brkStart.toNat ≤ STACK_BASE_MIN)
    (hvalid : ∀ inputs, pre inputs → ProcessInputs.Valid inputs)
    (hcarve : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      parseElf elfBytes = .ok img → loadState img inputs cpu = .ok s0 →
      X86.memPool s0.mem (fun a => decide (a.toNat < STACK_BASE_MIN)) ⊢
        |==> (LoadedCtx ∗ WritableInit))
    (hreach : ∀ {cpu : CpuProfile} (inputs : ProcessInputs) (s0 : X86.State),
      pre inputs → loadState img inputs cpu = .ok s0 →
      X86.Reaches ⟨prog, post inputs, fun s => oom inputs (MtState.ofSingle s), fun _ => False⟩ entry
        (LoadedCtx ∗
         X86.regsOwn (initX86Regs (s0.regs.get .rsp)) ∗
         ExecveStackLayout (s0.regs.get .rsp) inputs phdrVaddr 56 ePhnum entry ∗
         StackBelow (s0.regs.get .rsp) ((s0.regs.get .rsp).toNat - execveStackBaseNat inputs) ∗
         WritableInit ∗
         X86.fsBaseOwn 0#64 ∗ X86.gsBaseOwn 0#64 ∗
         X86.stdinOwn inputs.stdin ∗ X86.stdoutOwn [] ∗ X86.stderrOwn [] ∗
         X86.fsOwn .full (initFsState inputs).entries ∗
         X86.brkOwn img.brkStart img.brkStart ∗
         X86.brkUnmapped (AsmCore.pageAlignUp img.brkStart.toNat) STACK_BASE_MIN ∗
         X86.physMemOwn inputs.init.physMemAvail)
        (fun _ => ⌜False⌝))
    (hNoExt : ∀ pc, prog.externAt? pc = none := by exact fun _ => rfl)
    (hMode : prog.threading = .singleThread ∨ prog.svc = X86.Syscall.standard := by
      first | exact Or.inl rfl | exact Or.inr rfl)
    (hOom : ∀ inputs sf ctid, sf.status = .OutOfMemory →
      oom inputs (MtState.ofSingle sf) → oom inputs (singleThreadMs sf ctid) := by exact fun _ _ _ _ h => h) :
    ElfRunsTo elfBytes pre post oom prog (cpuPre := cpuPre) :=
  elfRunsTo_of_loadState_reaches_brk hparse hbrk hvalid (fun inputs s0 hpre hs0 => by
    rw [hentry]
    exact X86.Reaches.bupd_left
      (world_init_of_carve_static_brk (hcarve inputs s0) hparse hentry hphdr hphent hphnum hbrk
        (hvalid inputs hpre) hs0)
      (hreach inputs s0 hpre hs0)) hNoExt hMode hOom

/-! ## 3. Persistent & Linear Spatial Extraction Combinators -/

theorem persistent_entails_sepConj (Ctx : X86.SepProp) [hP : X86.SepPersistent Ctx]
    {A B : X86.SepProp} (ha : Ctx ⊢ A) (hb : Ctx ⊢ B) :
    Ctx ⊢ (A ∗ B) :=
  persistent_entails_sepConj_core Ctx hP ha hb
theorem proj_step_left {Ctx A B : X86.SepProp} (h : Ctx ⊢ (A ∗ B)) : Ctx ⊢ A :=
  proj_step_left_core h
theorem proj_step_right {Ctx A B : X86.SepProp} (h : Ctx ⊢ (A ∗ B)) : Ctx ⊢ B :=
  proj_step_right_core h
theorem AllSlicesMatch.left {bytes : List (BitVec 8)} {l r : SliceTree}
    (h : AllSlicesMatch bytes (.node l r)) : AllSlicesMatch bytes l :=
  allSlicesMatch_left h
theorem AllSlicesMatch.right {bytes : List (BitVec 8)} {l r : SliceTree}
    (h : AllSlicesMatch bytes (.node l r)) : AllSlicesMatch bytes r :=
  allSlicesMatch_right h
theorem AllSlicesMatch.leaf_len {bytes : List (BitVec 8)} {off len : Nat} {slice : List (BitVec 8)}
    (h : AllSlicesMatch bytes (.leaf off len slice)) : slice.length = len :=
  allSlicesMatch_leaf_len h
theorem AllSlicesMatch.leaf_eq {bytes : List (BitVec 8)} {off len : Nat} {slice : List (BitVec 8)}
    (h : AllSlicesMatch bytes (.leaf off len slice)) : slice = (bytes.drop off).take len :=
  allSlicesMatch_leaf_eq h
/-- Right-associated separating conjunction over a list of `X86.SepProp` assertions. -/
@[expose] def sepList : List X86.SepProp → X86.SepProp
  | [] => X86.emp
  | P :: ps => P ∗ sepList ps
private theorem sepListCore_eq_sepList (xs : List X86.SepProp) :
    sepListCore xs = sepList xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => exact congrArg (X86.sepConj x) ih
theorem sepList_nil_intro : X86.emp ⊢ sepList [] :=
  sepListCore_nil_intro
theorem sepList_singleton_intro (P : X86.SepProp) : P ⊢ sepList [P] :=
  sepListCore_singleton_intro P
theorem sepList_append_intro {A B : X86.SepProp} {xs ys : List X86.SepProp}
    (ha : A ⊢ sepList xs) (hb : B ⊢ sepList ys) :
    (A ∗ B) ⊢ sepList (xs ++ ys) := by
  rw [← sepListCore_eq_sepList] at ha hb ⊢
  exact sepListCore_append_intro ha hb
theorem sepList_nil_elim : sepList [] ⊢ X86.emp :=
  sepListCore_nil_elim
theorem sepList_singleton_elim (P : X86.SepProp) : sepList [P] ⊢ P :=
  sepListCore_singleton_elim P
theorem sepList_append_elim {A B : X86.SepProp} {xs ys : List X86.SepProp}
    (ha : sepList xs ⊢ A) (hb : sepList ys ⊢ B) :
    sepList (xs ++ ys) ⊢ (A ∗ B) := by
  rw [← sepListCore_eq_sepList] at ha hb ⊢
  exact sepListCore_append_elim ha hb
theorem sepList_pull_here (x : X86.SepProp) (xs : List X86.SepProp) :
    sepList (x :: xs) ⊢ (x ∗ sepList xs) :=
  X86.Entails.rfl
theorem sepList_pull_there (y x : X86.SepProp) {xs rest : List X86.SepProp}
    (h : sepList xs ⊢ (x ∗ sepList rest)) :
    sepList (y :: xs) ⊢ (x ∗ sepList (y :: rest)) := by
  simp only [← sepListCore_eq_sepList] at h ⊢
  exact sepListCore_pull_there y x h
theorem sepList_perm_nil (xs : List X86.SepProp) : sepList xs ⊢ sepList [] :=
  X86.affine_elim (sepList xs)
theorem sepList_perm_cons {xs rest : List X86.SepProp} {x : X86.SepProp} {ys : List X86.SepProp}
    (hpull : sepList xs ⊢ (x ∗ sepList rest))
    (hrest : sepList rest ⊢ sepList ys) :
    sepList xs ⊢ sepList (x :: ys) :=
  X86.Entails.trans hpull (X86.sepConj_mono_right x hrest)

end X86.Process

end

/-! ## 4. x86-64 Frontend for Spatial Extraction Tactics & `elab_x86_static_carve` -/

public meta section
namespace X86.Process
open Lean Meta Elab Tactic Command StaticCarveCore
/-- Fast `true = true` kernel-deferred reflexivity tactic (delegating to `FastElfCore.evalExactReflTrue`). -/
syntax (name := x86ExactReflTrueTac) "x86_exact_refl_true" : tactic
@[tactic x86ExactReflTrueTac]
def evalX86ExactReflTrue : Tactic := FastElfCore.evalExactReflTrue
private def x86StaticCarveOps : StaticCarveMetaOps where
  propTy := ``X86.SepProp
  entails := ``X86.Entails
  entailsRfl := ``X86.Entails.rfl
  entailsTrans := ``X86.Entails.trans
  emp := ``X86.emp
  sepConj := ``X86.sepConj
  affineElim := ``X86.affine_elim
  sepPersistent := ``X86.SepPersistent
  sepPersistentEmp := ``X86.sepPersistent_emp
  sepPersistentSepConj := ``X86.sepPersistent_sepConj
  sepPersistentPtsToDiscarded := ``X86.sepPersistent_ptsTo_discarded
  ptsTo := ``X86.ptsTo
  codeAt := ``X86.codeAt
  atomicLeafHeads := #[
    ``X86.ObjLink.CodeAtomLoaded,
    ``X86.ObjLink.RODataAtomLoaded,
    ``X86.ObjLink.GotSlotFrozen,
    ``X86.ObjLink.RWDataAtomInit,
    ``X86.ObjLink.BssDataAtomInit,
    ``X86.ptsTo,
    ``X86.ptsToUninit,
    ``X86.codeAt,
    ``X86.regsOwn,
    ``X86.fsBaseOwnAt,
    ``X86.gsBaseOwn,
    ``X86.stdinOwn,
    ``X86.stdoutOwn,
    ``X86.stderrOwn,
    ``X86.fsOwn,
    ``X86.Process.StackBelow,
    ``X86.Process.ExecveStackLayout,
    ``X86.pure,
    ``X86.pers,
    ``X86.bupd,
    ``X86.sepExists,
    ``X86.sepForall,
    ``X86.sepOr,
    ``X86.sepAnd,
    ``X86.sepImp,
    ``X86.memPool
  ]
  codeAtomId := ``X86.Process.codeAtomId
  codeAtomMk := ``AtomSep.ObjLink.CodeAtomFor.mk
  codeAtomRelocs := ``X86.Process.codeAtomRelocs
  objDataAtomId := ``X86.Process.objDataAtomId
  objDataAtomMk := ``AtomSep.ObjLink.ObjDataAtomFor.mk
  objDataAtomRelocs := ``X86.Process.objDataAtomRelocs
  relocSiteTarget := ``X86.Process.relocSiteTarget
  codeAtomLoaded := ``X86.ObjLink.CodeAtomLoaded
  instPersCodeAtomLoaded := ``X86.ObjLink.sepPersistent_codeAtomLoaded
  codeAtomMaskThm := ``X86.ObjLink.codeAtomLoaded_maskDeadSyms
  roDataAtomLoaded := ``X86.ObjLink.RODataAtomLoaded
  instPersRODataAtomLoaded := ``X86.ObjLink.sepPersistent_roDataAtomLoaded
  roDataAtomMaskThm := ``X86.ObjLink.roDataAtomLoaded_maskDeadSyms
  gotSlotFrozen := ``X86.ObjLink.GotSlotFrozen
  instPersGotSlotFrozen := ``X86.ObjLink.sepPersistent_gotSlotFrozen
  gotSlotMaskThm := ``X86.ObjLink.gotSlotFrozen_maskDeadSyms
  rwDataAtomInit := ``X86.ObjLink.RWDataAtomInit
  rwDataAtomMaskThm := ``X86.ObjLink.rwDataAtomInit_maskDeadSyms
  bssDataAtomInit := ``X86.ObjLink.BssDataAtomInit
  bssDataAtomMaskThm := ``X86.ObjLink.bssDataAtomInit_maskDeadSyms
  persistentEntailsSepConj := ``X86.Process.persistent_entails_sepConj
  projStepLeft := ``X86.Process.proj_step_left
  projStepRight := ``X86.Process.proj_step_right
  sepList := ``X86.Process.sepList
  sepListNilIntro := ``X86.Process.sepList_nil_intro
  sepListSingletonIntro := ``X86.Process.sepList_singleton_intro
  sepListAppendIntro := ``X86.Process.sepList_append_intro
  sepListNilElim := ``X86.Process.sepList_nil_elim
  sepListSingletonElim := ``X86.Process.sepList_singleton_elim
  sepListAppendElim := ``X86.Process.sepList_append_elim
  sepListPullHere := ``X86.Process.sepList_pull_here
  sepListPullThere := ``X86.Process.sepList_pull_there
  sepListPermNil := ``X86.Process.sepList_perm_nil
  sepListPermCons := ``X86.Process.sepList_perm_cons
  carveLeafRawRoSlice := ``X86.Process.carve_leaf_rawRoSlice
  carveLeafRawRelroSlice := ``X86.Process.carve_leaf_rawRelroSlice
  carveLeafCodeSliceFast := ``X86.Process.carve_leaf_codeSlice_fast
  carveLeafCodePhdrAndRealizesFast := ``X86.Process.carve_leaf_codePhdrAndRealizes_fast
  carveLeafRoDataSlice := ``X86.Process.carve_leaf_roDataSlice
  carveLeafRelroDataAtom := ``X86.Process.carve_leaf_relroDataAtom
  carveLeafGotSlotRo := ``X86.Process.carve_leaf_gotSlot_ro
  carveLeafGotSlotRw := ``X86.Process.carve_leaf_gotSlot_rw
  carveLeafRwDataAtom := ``X86.Process.carve_leaf_rwDataAtom
  carveLeafBssDataAtom := ``X86.Process.carve_leaf_bssDataAtom
  carveLeafBssInFileSlice := ``X86.Process.carve_leaf_bssInFileSlice
  carveLeafEq := ``X86.Process.carve_leaf_eq
  carveMergeAdj := ``X86.Process.carve_merge_adj
  carveMergeWp := ``X86.Process.carve_merge_wp
  carveMergePb := ``X86.Process.carve_merge_pb
  carveMergeBp := ``X86.Process.carve_merge_bp
  carveMergeWb := ``X86.Process.carve_merge_wb
  carveMergeBw := ``X86.Process.carve_merge_bw
  carveMergeBb := ``X86.Process.carve_merge_bb
  carveRootBoth := ``X86.Process.carve_root_both
  carveRootPers := ``X86.Process.carve_root_pers
  carveRootRw := ``X86.Process.carve_root_rw
  carveRootEmpty := ``X86.Process.carve_root_empty
  eMachine := 62
  parseOkOfFastCheckElfDesc := ``X86.Process.parse_ok_of_fastCheckElfDesc
  checkElfHeaderAndParseSound := ``X86.Process.checkElfHeaderAndParse_sound
  fastCheckElfDesc := ``X86.Process.fastCheckElfDesc
  hdrEqOfFastBytesEq := ``FastElfCore.hdr_eq_of_fastBytesEq
  checkSliceTree := ``FastElfCore.checkSliceTree
  allSlicesMatch := ``FastElfCore.AllSlicesMatch
  checkSliceTreeSound := ``FastElfCore.checkSliceTree_sound
  allSlicesMatchLeft := ``X86.Process.AllSlicesMatch.left
  allSlicesMatchRight := ``X86.Process.AllSlicesMatch.right
  allSlicesMatchLeafLen := ``X86.Process.AllSlicesMatch.leaf_len
  allSlicesMatchLeafEq := ``X86.Process.AllSlicesMatch.leaf_eq
  stackBaseMin := ``AsmCore.Process.STACK_BASE_MIN
  stackBaseMinVal := AsmCore.Process.STACK_BASE_MIN
  word32OfBytesLE := ``AsmCore.word32OfBytesLE
  checkNoPtTls := ``StaticCarveCore.checkNoPtTls
  phdrNoPtTlsOfBool := ``StaticCarveCore.phdr_no_pt_tls_of_bool
/-- Close `⊢ Ctx ⊢ Target` for any persistent `X86.SepProp` `Ctx` by binary-tree projection. -/
def extractLoadedCtxCore (mvarId : MVarId) : MetaM Unit :=
  StaticCarveCore.extractLoadedCtxCore x86StaticCarveOps mvarId
syntax (name := extractX86LoadedCtxTac) "extract_x86_loaded_ctx" : tactic
@[tactic extractX86LoadedCtxTac]
def evalExtractX86LoadedCtx : Tactic := fun _ =>
  withMainContext do
    extractLoadedCtxCore (← getMainGoal)
    replaceMainGoal []
/-- Close `⊢ Src ⊢ Target` for linear writable initializations by key-indexed list permutation. -/
def extractWritableInitCore (mvarId : MVarId) : MetaM Unit :=
  StaticCarveCore.extractWritableInitCore x86StaticCarveOps mvarId
syntax (name := extractX86WritableInitTac) "extract_x86_writable_init" : tactic
@[tactic extractX86WritableInitTac]
def evalExtractX86WritableInit : Tactic := fun _ =>
  withMainContext do
    extractWritableInitCore (← getMainGoal)
    replaceMainGoal []
syntax (name := x86StaticCarveBv64Term) "__x86_static_carve_bv64% " num : term
@[term_elab x86StaticCarveBv64Term]
def elabX86StaticCarveBv64Term : Term.TermElab := fun stx _ => do
  match stx with
  | `(__x86_static_carve_bv64% $n:num) => return AsmCore.IncludeBytes.bv64Expr n.getNat
  | _ => throwUnsupportedSyntax
syntax (name := x86StaticCarvePropTerm) "__x86_static_carve_prop% " num ppSpace ident (ppSpace ident)? : term
@[term_elab x86StaticCarvePropTerm]
def elabX86StaticCarvePropTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__x86_static_carve_prop% $kindNum:num $cfgId:ident $[$plId?:ident]?) =>
    elabStaticCarvePropCore x86StaticCarveOps kindNum.getNat cfgId plId?
  | _ => throwUnsupportedSyntax
syntax (name := x86StaticCarveIntervalsTerm) "__x86_static_carve_intervals% " ident : term
@[term_elab x86StaticCarveIntervalsTerm]
def elabX86StaticCarveIntervalsTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__x86_static_carve_intervals% $cfgId:ident) =>
    elabStaticCarveIntervalsCore cfgId
  | _ => throwUnsupportedSyntax
syntax (name := x86StaticCarveDescConstTerm) "__x86_static_carve_desc_const% " ident : term
@[term_elab x86StaticCarveDescConstTerm]
def elabX86StaticCarveDescConstTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__x86_static_carve_desc_const% $stemId:ident) =>
    elabStaticCarveDescConstCore stemId
  | _ => throwUnsupportedSyntax
syntax (name := x86StaticCarveSliceTreeTerm) "__x86_static_carve_slice_tree% " num ppSpace ident : term
@[term_elab x86StaticCarveSliceTreeTerm]
def elabX86StaticCarveSliceTreeTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__x86_static_carve_slice_tree% $idxNum:num $cfgId:ident) =>
    elabStaticCarveSliceTreeCore idxNum.getNat cfgId
  | _ => throwUnsupportedSyntax
syntax (name := x86StaticCarveParseProofTerm)
  "__x86_static_carve_parse_proof% " ident ppSpace ident ppSpace ident : term
@[term_elab x86StaticCarveParseProofTerm]
def elabX86StaticCarveParseProofTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__x86_static_carve_parse_proof% $stemId:ident $elfId:ident $cfgId:ident) =>
    elabStaticCarveParseProofCore x86StaticCarveOps stemId elfId cfgId
  | _ => throwUnsupportedSyntax
syntax (name := x86StaticCarveHdrEqTerm)
  "__x86_static_carve_hdr_eq% " ident ppSpace ident ppSpace ident : term
@[term_elab x86StaticCarveHdrEqTerm]
def elabX86StaticCarveHdrEqTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__x86_static_carve_hdr_eq% $stemId:ident $elfId:ident $cfgId:ident) =>
    elabStaticCarveHdrEqCore x86StaticCarveOps stemId elfId cfgId
  | _ => throwUnsupportedSyntax
syntax (name := x86StaticCarveBuildProofTerm)
  "__x86_static_carve_proof% " ident ppSpace ident ppSpace ident ppSpace ident ppSpace ident
    ppSpace ident ppSpace ident ppSpace term:max ppSpace ident ppSpace ident
    (ppSpace ident ppSpace term:max)? : term
@[term_elab x86StaticCarveBuildProofTerm]
def elabX86StaticCarveBuildProofTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__x86_static_carve_proof% $stemId:ident $cfgId:ident $elfBytesT:ident $hdrEqT:ident
        $imgT:ident $inputsT:ident $s0T:ident $s0MemT:term $hparseT:ident $hloadT:ident
        $[$maskedPlId?:ident $deadListT?:term]?) =>
    elabStaticCarveBuildProofCore x86StaticCarveOps stemId cfgId elfBytesT hdrEqT
      imgT inputsT s0T s0MemT hparseT hloadT maskedPlId? deadListT?
  | _ => throwUnsupportedSyntax
private def x86StaticCarveHooks : StaticCarveCmdHooks where
  mkBv64Term v := do
    let lit := Syntax.mkNumLit (toString v)
    `(__x86_static_carve_bv64% $lit)
  mkPropTerm kind cfgRef plId? := do
    let kindLit := Syntax.mkNumLit (toString kind)
    match plId? with
    | none => `(__x86_static_carve_prop% $kindLit $cfgRef)
    | some plId => `(__x86_static_carve_prop% $kindLit $cfgRef $plId)
  mkIntervalsTerm cfgRef := `(__x86_static_carve_intervals% $cfgRef)
  mkDescConstTerm stemId := `(__x86_static_carve_desc_const% $stemId)
  mkSliceTreeTerm runIdx cfgRef := do
    let idxLit := Syntax.mkNumLit (toString runIdx)
    `(__x86_static_carve_slice_tree% $idxLit $cfgRef)
  mkHdrEqTerm stemId elfRef cfgRef := `(__x86_static_carve_hdr_eq% $stemId $elfRef $cfgRef)
  mkExactReflTrueTac := `(tactic| x86_exact_refl_true)
  mkFastPlTac := `(tactic| fast_pl)
  emitParseOk stemId elfRef cfgRef cfg recDepth200k := do
    let stemStr := stemId.getId.toString
    let parseOkId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}_parse_ok")
    let entryLit := Syntax.mkNumLit (toString cfg.entryVaddrNat)
    let phdrVLit := Syntax.mkNumLit (toString cfg.phdrVaddrNat)
    let phnumLit := Syntax.mkNumLit (toString cfg.ePhnum)
    elabCommand (← `(command|
      set_option maxRecDepth $recDepth200k in
      theorem $parseOkId :
          ∃ img,
            X86.Process.parseElf $elfRef = Except.ok img ∧
            X86.Process.imageWellFormed img = true ∧
            img.entry = (__x86_static_carve_bv64% $entryLit) ∧
            img.phdrVaddr = (__x86_static_carve_bv64% $phdrVLit) ∧
            img.phent = 56 ∧
            img.phnum = $phnumLit ∧
            img.brkStart.toNat ≤ AsmCore.Process.STACK_BASE_MIN :=
        __x86_static_carve_parse_proof% $stemId $elfRef $cfgRef
    ))
  emitCarveAndWorldInit stemId elfRef cfgRef hdrEqId loadedCtxId writableInitId _cfg plRef? carveRecDepth := do
    let stemStr := stemId.getId.toString
    let carveStaticId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}_carve_static")
    let worldInitId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}_world_init")
    let carveProofT ← match plRef? with
      | none =>
        `(__x86_static_carve_proof% $stemId $cfgRef $elfRef $hdrEqId img inputs s0 (s0.mem) hparse hloadAny)
      | some (plId, deadTerms) =>
        `(__x86_static_carve_proof% $stemId $cfgRef $elfRef $hdrEqId img inputs s0 (s0.mem) hparse hloadAny
            $plId ([$deadTerms,*] : List String))
    elabCommand (← `(command|
      set_option maxRecDepth $carveRecDepth in
      theorem $carveStaticId {img : AsmCore.Process.ElfImage}
          {inputs : AsmCore.Process.ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
          (hparse : X86.Process.parseElf $elfRef = Except.ok img)
          (hload : X86.Process.loadState img inputs cpu = Except.ok s0) :
          X86.Entails (X86.memPool s0.mem (fun a => decide (a.toNat < AsmCore.Process.STACK_BASE_MIN)))
            (X86.bupd (X86.sepConj $loadedCtxId $writableInitId)) :=
        let hloadAny : ∃ c, X86.Process.loadState img inputs c = Except.ok s0 := ⟨cpu, hload⟩
        $carveProofT
    ))
    elabCommand (← `(command|
      theorem $worldInitId {img : AsmCore.Process.ElfImage}
          {inputs : AsmCore.Process.ProcessInputs} {cpu : X86.CpuProfile} {s0 : X86.State}
          {entry phdrVaddr : BitVec 64} {ePhnum : Nat}
          (hparse : X86.Process.parseElf $elfRef = Except.ok img)
          (hentry : img.entry = entry)
          (hphdr : img.phdrVaddr = phdrVaddr)
          (hphent : img.phent = 56)
          (hphnum : img.phnum = ePhnum)
          (hbrk : img.brkStart.toNat ≤ AsmCore.Process.STACK_BASE_MIN)
          (hvalid : X86.Process.ProcessInputs.Valid inputs)
          (hload : X86.Process.loadState img inputs cpu = Except.ok s0) :
          X86.Entails (X86.fullStateWorld s0)
            (X86.bupd (X86.sepConj $loadedCtxId
              (X86.sepConj (X86.regsOwn (X86.Process.initX86Regs (s0.regs.get .rsp)))
              (X86.sepConj (X86.Process.ExecveStackLayout (s0.regs.get .rsp) inputs phdrVaddr 56 ePhnum entry)
              (X86.sepConj (X86.Process.StackBelow (s0.regs.get .rsp)
                ((s0.regs.get .rsp).toNat - ElfInitCore.execveStackBaseNat inputs))
              (X86.sepConj $writableInitId
              (X86.sepConj (X86.fsBaseOwn 0#64)
              (X86.sepConj (X86.gsBaseOwn 0#64)
              (X86.sepConj (X86.stdinOwn inputs.stdin)
              (X86.sepConj (X86.stdoutOwn [])
              (X86.sepConj (X86.stderrOwn [])
                (X86.fsOwn .full (AsmCore.Process.initFsState inputs).entries)))))))))))) :=
        X86.Process.world_init_of_carve_static (fun hp hl => $carveStaticId hp hl)
          hparse hentry hphdr hphent hphnum hbrk hvalid hload
    ))
  emitExtractHelpers stemId loadedCtxId writableInitId := do
    let stemStr := stemId.getId.toString
    let loadedExtractId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}LoadedCtx_extract")
    let writableExtractId := mkIdentFrom stemId (Name.mkSimple s!"{stemStr}WritableInit_extract")
    elabCommand (← `(command|
      theorem $loadedExtractId (P : X86.SepProp)
          (h : X86.Entails $loadedCtxId P := by extract_x86_loaded_ctx) :
          X86.Entails $loadedCtxId P :=
        h
    ))
    elabCommand (← `(command|
      theorem $writableExtractId (P : X86.SepProp)
          (h : X86.Entails $writableInitId P := by extract_x86_writable_init) :
          X86.Entails $writableInitId P :=
        h
    ))
/-- Synthesize `<stem>_parse_ok`, `<stem>LoadedCtx` (+ `SepPersistent` instance), `<stem>WritableInit`, `<stem>_carve_static`, `<stem>_world_init`, optional `<stem>PhdrBytes_length` / `<stem>PhdrBytes_no_pt_tls`, and `<stem>LoadedCtx_extract` / `<stem>WritableInit_extract` from a generated x86-64 `StaticElfConfig`. -/
syntax (name := elabX86StaticCarveCmd)
  "elab_x86_static_carve " ident " from " ident " using " ident
  (" masking " "[" term,* "]")? : command
@[command_elab elabX86StaticCarveCmd]
def elabX86StaticCarve : CommandElab := fun stx => do
  match stx with
  | `(elab_x86_static_carve $stemId:ident from $elfBytesId:ident using $cfgId:ident) =>
    elabStaticCarveCmdCore x86StaticCarveOps x86StaticCarveHooks stemId elfBytesId cfgId none
  | `(elab_x86_static_carve $stemId:ident from $elfBytesId:ident using $cfgId:ident masking [$deadTerms,*]) =>
    elabStaticCarveCmdCore x86StaticCarveOps x86StaticCarveHooks stemId elfBytesId cfgId (some deadTerms)
  | _ => throwUnsupportedSyntax

end X86.Process

end
