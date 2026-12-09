/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Process.StaticCarve
public import BugInjection.Proofs.Computational.Tier1b.StripExecAvoid
public meta import Lean
public meta import Arm64.Trusted.Surface.IncludeBytes
public meta import ProofLib.Logic
public meta import ProofLib.Core.ObjUnit
public meta import ProofLib.Object.StaticTypes
public meta import ProofLib.Process.ElfInit
public meta import ProofLib.Process.FastElf
public meta import ProofLib.Process.StaticCarve
public meta import BugInjection.Proofs.Computational.Tier1b.StripExecAvoid

/-!
# Stripped-Execute Static ELF64 Memory Carving (`Tier1b.StripExecCarve`)

Kernel-checked `stripExecMem (inRange badLo badHi)` variants of the 10 `StaticCarve` leaf
theorems plus a `RxWordAt` certificate bridge (`rxWordAt_of_phdrMapsFileSlice_rx`) and 3
lightweight term elaborators:
- `__strip_exec_slice_tree% <runIdx> <cfg> <lo> <hi>`
- `__strip_exec_carve_prop% <kind> <cfg> <lo> <hi>`
- `__strip_exec_carve_proof% <stem> <cfg> <lo> <hi> <elfBytes> <hdrEq> <img> <inputs> <s0> <hparse> <hload>`

Every entry whose virtual interval overlaps `[lo, hi)` is skipped during carving; every
surviving entry is carved directly out of `memPool (stripExecMem (inRange lo hi) s0.mem)`
using only the public `memPool_range_{rx,ro_or_rx,rw}` API (zero TCB / `arm64-semantics/`
edits) and `StaticCarve`'s existing `carve_merge_*` / `carve_root_*` binary-tree combinators.
-/

set_option autoImplicit false

public section

namespace BugInjection.Proofs.Computational.Tier1b.StripExecCarve

open Arm64
open Arm64.Process (ElfImage ProcessInputs STACK_BASE_MIN)
open AtomSep (
  SepProp SepPersistent Entails memPool ptsTo codeAt addrRangeDom
  bupd_intro ptsTo_persist sepConj_elim_left pure_sepConj_intro_left sepExists_intro
  memPool_range_rx memPool_range_rw
)
open AtomSep.ObjLink (
  CodeAtom ObjDataAtom LinkPlacement TargetRef
  CodeAtomLoaded RODataAtomLoaded RWDataAtomInit BssDataAtomInit GotSlotFrozen
  memPool_range_ro_or_rx
  phdrMapsFileSlice phdrMapsFileSlice_rx_sound phdrMapsFileSlice_ro_sound
  phdrMapsFileSlice_rw_sound checkPhdrSliceCodeAtom checkPhdrSliceCodeAtom_sound
  checkPhdrSliceRODataAtom checkPhdrSliceRODataAtom_sound checkPhdrBssDataAtom
  checkPhdrBssDataAtom_sound codeAtomRealizesSlice codeAtomRealizesSlice_bounds
  dataAtomRealizesSlice dataAtomRealizesSlice_bounds
)
open AtomSep.Process (staticRangeDom memPool_sub_addrRange)
open BugInjection.Proofs.Computational.Tier1b.StripExecAvoid (
  inRange stripExecPerm stripExecMem stripExecMem_perm stripExecMem_read8
  stripExecMem_isLazyFree RxWordAt
)

/-! ## 1. Pointwise `stripExecMem` Bridges over Public `memPool_range_*` -/

private theorem stripExecMem_perm_of_rw (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64)
    (h : m.perm a = some Perm.rw) :
    (stripExecMem bad m).perm a = some Perm.rw := by
  rw [stripExecMem_perm, h]; cases bad a <;> rfl

private theorem stripExecMem_perm_of_ro_or_rx (bad : BitVec 64 → Bool) (m : Memory) (a : BitVec 64)
    (h : m.perm a = some Perm.ro ∨ m.perm a = some Perm.rx) :
    (stripExecMem bad m).perm a = some Perm.ro ∨ (stripExecMem bad m).perm a = some Perm.rx := by
  rw [stripExecMem_perm]
  rcases h with h | h <;> rw [h] <;> cases bad a <;> simp [stripExecPerm]

private theorem stripExecMem_perm_of_disjoint {badLo badHi : Nat} {m : Memory}
    {vaddr : BitVec 64} {len i : Nat}
    (hdisj : decide (vaddr.toNat + len ≤ badLo ∨ badHi ≤ vaddr.toNat) = true)
    (hwrap : vaddr.toNat + len ≤ 2 ^ 64) (hi : i < len) :
    (stripExecMem (inRange badLo badHi) m).perm (vaddr + BitVec.ofNat 64 i) =
      m.perm (vaddr + BitVec.ofNat 64 i) := by
  rw [stripExecMem_perm]
  have hd : vaddr.toNat + len ≤ badLo ∨ badHi ≤ vaddr.toNat := of_decide_eq_true hdisj
  have hsum : (vaddr + BitVec.ofNat 64 i).toNat = vaddr.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : vaddr.toNat + i < 2 ^ 64)]
  have hnot : inRange badLo badHi (vaddr + BitVec.ofNat 64 i) = false := by
    unfold inRange
    rw [hsum]
    cases hd with
    | inl hle =>
      have h1 : ¬(badLo ≤ vaddr.toNat + i) := by omega
      simp [h1]
    | inr hge =>
      have h2 : ¬(vaddr.toNat + i < badHi) := by omega
      simp [h2]
  simp only [hnot, Bool.false_eq_true, ↓reduceIte]

private theorem memPool_stripExec_eq_of_rw (bad : BitVec 64 → Bool) (m : Memory)
    (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool (stripExecMem bad m) (addrRangeDom addr bs.length) =
      memPool m (addrRangeDom addr bs.length) := by
  rw [memPool_range_rw m addr bs hlen hrw]
  exact memPool_range_rw (stripExecMem bad m) addr bs hlen fun i hi => by
    have h := hrw i hi
    exact ⟨stripExecMem_perm_of_rw bad m _ h.1,
      by rw [stripExecMem_isLazyFree]; exact h.2.1,
      by rw [stripExecMem_read8]; exact h.2.2⟩

private theorem memPool_stripExec_eq_of_rx_disjoint {badLo badHi : Nat} (m : Memory)
    (addr : BitVec 64) (bs : List (BitVec 8))
    (hdisj : decide (addr.toNat + bs.length ≤ badLo ∨ badHi ≤ addr.toNat) = true)
    (hwrap : addr.toNat + bs.length ≤ 2 ^ 64)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool (stripExecMem (inRange badLo badHi) m) (addrRangeDom addr bs.length) =
      memPool m (addrRangeDom addr bs.length) := by
  have hlen : bs.length ≤ 2 ^ 64 := by omega
  rw [memPool_range_rx m addr bs hlen hrx]
  exact memPool_range_rx (stripExecMem (inRange badLo badHi) m) addr bs hlen fun i hi => by
    have h := hrx i hi
    exact ⟨by rw [stripExecMem_perm_of_disjoint hdisj hwrap hi]; exact h.1,
      by rw [stripExecMem_isLazyFree]; exact h.2.1,
      by rw [stripExecMem_read8]; exact h.2.2⟩

private theorem codeAtomRealizesSlice_length_eq {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} (h : codeAtomRealizesSlice atom pl slice = true) :
    atom.bytes.length = slice.length := by
  unfold codeAtomRealizesSlice at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2.symm

/-! ## 2. Stripped-Execute Leaf Carving Lemmas (All 10 `StaticAtomKind`s) -/

theorem carve_leaf_rawRoSlice_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {badLo badHi ePhnum lo hi fileOff size : Nat}
    {vaddr : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr size 4 2 = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> ptsTo vaddr .discarded slice := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    phdrMapsFileSlice_ro_sound hparse hload hhdr hslice hphdr
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hlen_eq]
  refine Entails.trans (memPool_range_ro_or_rx _ vaddr slice (by omega) fun i hi' => ?_)
    (bupd_intro _)
  have hc := hcells i (hlen_eq ▸ hi')
  exact ⟨stripExecMem_perm_of_ro_or_rx _ s0.mem _ hc.1,
    by rw [stripExecMem_isLazyFree]; exact hc.2.2.1,
    by rw [stripExecMem_read8]; exact hc.2.2.2⟩

theorem carve_leaf_rawRelroSlice_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {badLo badHi ePhnum lo hi fileOff size : Nat}
    {vaddr : BitVec 64}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff vaddr size 6 1 = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> ptsTo vaddr .discarded slice := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    phdrMapsFileSlice_rw_sound hparse hload hhdr hslice hphdr
  have hbrk_bound : img.brkStart.toNat ≤ 2 ^ 64 := Nat.le_of_lt img.brkStart.isLt
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hlen_eq, memPool_stripExec_eq_of_rw _ s0.mem vaddr slice (by omega)
    (fun i hi' => hcells i (hlen_eq ▸ hi')), hlen_eq]
  exact Entails.trans
    (Entails.of_eq (AtomSep.Process.memPool_of_phdrMapsFileSlice_rw hparse hload hhdr hslice hphdr))
    (ptsTo_persist vaddr .full slice)

theorem carve_leaf_codeSlice_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {badLo badHi ePhnum lo hi fileOff size : Nat}
    {vaddr : BitVec 64} {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hdisj : decide (vaddr.toNat + size ≤ badLo ∨ badHi ≤ vaddr.toNat) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hslen : slice.length = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hcheck : checkPhdrSliceCodeAtom hdrBytes fileOff atom pl slice = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> CodeAtomLoaded atom pl := by
  have hreal : codeAtomRealizesSlice atom pl slice = true := by
    unfold checkPhdrSliceCodeAtom at hcheck
    simp only [Bool.and_eq_true] at hcheck; exact hcheck.2
  have hsz : atom.bytes.length = size := (codeAtomRealizesSlice_length_eq hreal).trans hslen
  have hslice' : slice = (elfBytes.drop fileOff).take atom.bytes.length := hsz ▸ hslice
  obtain ⟨_, _, _, hlen_eq, _, _, _, hcells⟩ :=
    checkPhdrSliceCodeAtom_sound hparse hload hhdr hslice' hcheck
  have hwrap : vaddr.toNat + slice.length ≤ 2 ^ 64 := by
    have h1 := of_decide_eq_true hhi; have h2 := of_decide_eq_true hbound; omega
  have hdisj' : decide (vaddr.toNat + slice.length ≤ badLo ∨ badHi ≤ vaddr.toNat) = true := by
    simpa [hslen] using hdisj
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hslen, memPool_stripExec_eq_of_rx_disjoint s0.mem vaddr slice hdisj' hwrap
    (fun i hi' => by rw [← hv]; exact hcells i (by omega)), hslen, ← hv, ← hsz]
  exact Entails.trans
    (CodeAtomLoaded.of_checkPhdrSlice hparse hload hhdr hslice' hcheck)
    (bupd_intro _)

theorem carve_leaf_codePhdrAndRealizes_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {badLo badHi ePhnum lo hi fileOff size : Nat}
    {vaddr : BitVec 64} {atom : CodeAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hdisj : decide (vaddr.toNat + size ≤ badLo ∨ badHi ≤ vaddr.toNat) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hslen : slice.length = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id)
      atom.bytes.length 5 2 = true)
    (hreal : codeAtomRealizesSlice atom pl slice = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> CodeAtomLoaded atom pl := by
  have hsz : atom.bytes.length = size := (codeAtomRealizesSlice_length_eq hreal).trans hslen
  have hslice' : slice = (elfBytes.drop fileOff).take atom.bytes.length := hsz ▸ hslice
  obtain ⟨_, hlen_eq, _, hcells⟩ :=
    phdrMapsFileSlice_rx_sound hparse hload hhdr hslice' hphdr
  have hwrap : vaddr.toNat + slice.length ≤ 2 ^ 64 := by
    have h1 := of_decide_eq_true hhi; have h2 := of_decide_eq_true hbound; omega
  have hdisj' : decide (vaddr.toNat + slice.length ≤ badLo ∨ badHi ≤ vaddr.toNat) = true := by
    simpa [hslen] using hdisj
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hslen, memPool_stripExec_eq_of_rx_disjoint s0.mem vaddr slice hdisj' hwrap
    (fun i hi' => by rw [← hv]; exact hcells i (by omega)), hslen, ← hv, ← hsz]
  exact Entails.trans
    (CodeAtomLoaded.of_phdrAndRealizes hparse hload hhdr hslice' hphdr hreal)
    (bupd_intro _)

theorem carve_leaf_roDataSlice_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {badLo badHi ePhnum lo hi fileOff size : Nat}
    {vaddr : BitVec 64} {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hcheck : checkPhdrSliceRODataAtom hdrBytes fileOff atom pl slice = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> RODataAtomLoaded atom pl := by
  have hslice' : slice = (elfBytes.drop fileOff).take atom.size := hsz ▸ hslice
  obtain ⟨_, _, _, hlen_eq, hreal, _, hcells⟩ :=
    checkPhdrSliceRODataAtom_sound hparse hload hhdr hslice' hcheck
  have hbounds := dataAtomRealizesSlice_bounds hreal
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hv, ← hsz, ← hlen_eq]
  refine Entails.trans (memPool_range_ro_or_rx _ (pl.atomAddr atom.id) slice (by omega)
    fun i hi' => by
      have hc := hcells i (by omega)
      exact ⟨stripExecMem_perm_of_ro_or_rx _ s0.mem _ hc.1,
        by rw [stripExecMem_isLazyFree]; exact hc.2.2.1,
        by rw [stripExecMem_read8]; exact hc.2.2.2⟩) ?_
  refine Entails.trans ?_ (bupd_intro _)
  unfold RODataAtomLoaded
  exact Entails.trans (pure_sepConj_intro_left hreal Entails.rfl)
    (sepExists_intro
      (fun sl => ⌜dataAtomRealizesSlice atom pl sl = true⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded sl) slice)

theorem carve_leaf_relroDataAtom_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {badLo badHi ePhnum lo hi fileOff size : Nat}
    {vaddr : BitVec 64} {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> RODataAtomLoaded atom pl := by
  have hslice' : slice = (elfBytes.drop fileOff).take atom.size := hsz ▸ hslice
  obtain ⟨_, hlen_eq, _, hcells⟩ :=
    phdrMapsFileSlice_rw_sound hparse hload hhdr hslice' hphdr
  have hbounds := dataAtomRealizesSlice_bounds hreal
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hv, ← hsz, ← hlen_eq, memPool_stripExec_eq_of_rw _ s0.mem (pl.atomAddr atom.id) slice
    (by omega) (fun i hi' => hcells i (by omega)), hlen_eq]
  exact RODataAtomLoaded.of_phdrRw_freeze hparse hload hhdr hslice' hphdr hreal

theorem carve_leaf_gotSlot_ro_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {badLo badHi ePhnum lo hi fileOff : Nat}
    {vaddr : BitVec 64} {pl : LinkPlacement} {tgt : TargetRef}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + 8 ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.gotSlot tgt = vaddr)
    (hslice : slice = (elfBytes.drop fileOff).take 8)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 4 2 = true)
    (hval : slice = Arm64.Obj.bytesLE 8 (pl.targetBase tgt)) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> GotSlotFrozen pl tgt := by
  obtain ⟨_, hlen_eq, _, hcells⟩ :=
    phdrMapsFileSlice_ro_sound hparse hload hhdr hslice hphdr
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hv, ← hlen_eq]
  refine Entails.trans (memPool_range_ro_or_rx _ (pl.gotSlot tgt) slice (by omega)
    fun i hi' => by
      have hc := hcells i (by omega)
      exact ⟨stripExecMem_perm_of_ro_or_rx _ s0.mem _ hc.1,
        by rw [stripExecMem_isLazyFree]; exact hc.2.2.1,
        by rw [stripExecMem_read8]; exact hc.2.2.2⟩) ?_
  unfold GotSlotFrozen; rw [← hval]; exact bupd_intro _

theorem carve_leaf_gotSlot_rw_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {badLo badHi ePhnum lo hi fileOff : Nat}
    {vaddr : BitVec 64} {pl : LinkPlacement} {tgt : TargetRef}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + 8 ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.gotSlot tgt = vaddr)
    (hslice : slice = (elfBytes.drop fileOff).take 8)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.gotSlot tgt) 8 6 1 = true)
    (hval : slice = Arm64.Obj.bytesLE 8 (pl.targetBase tgt)) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> GotSlotFrozen pl tgt := by
  obtain ⟨_, hlen_eq, _, hcells⟩ :=
    phdrMapsFileSlice_rw_sound hparse hload hhdr hslice hphdr
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hv, ← hlen_eq, memPool_stripExec_eq_of_rw _ s0.mem (pl.gotSlot tgt) slice
    (by omega) (fun i hi' => hcells i (by omega)), hlen_eq]
  exact GotSlotFrozen.of_phdr_rw hparse hload hhdr hslice hphdr hval

theorem carve_leaf_rwDataAtom_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {badLo badHi ePhnum lo hi fileOff size : Nat}
    {vaddr : BitVec 64} {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> RWDataAtomInit atom pl := by
  have hslice' : slice = (elfBytes.drop fileOff).take atom.size := hsz ▸ hslice
  obtain ⟨_, hlen_eq, _, hcells⟩ :=
    phdrMapsFileSlice_rw_sound hparse hload hhdr hslice' hphdr
  have hbounds := dataAtomRealizesSlice_bounds hreal
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hv, ← hsz, ← hlen_eq, memPool_stripExec_eq_of_rw _ s0.mem (pl.atomAddr atom.id) slice
    (by omega) (fun i hi' => hcells i (by omega)), hlen_eq]
  exact Entails.trans (RWDataAtomInit.of_phdrAndRealizes hparse hload hhdr hslice' hphdr hreal)
    (bupd_intro _)

theorem carve_leaf_bssDataAtom_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes : List (BitVec 8)} {badLo badHi ePhnum lo hi size : Nat}
    {vaddr : BitVec 64} {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hcheck : checkPhdrBssDataAtom hdrBytes atom pl = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> BssDataAtomInit atom pl := by
  obtain ⟨_, _, _, hcells⟩ := checkPhdrBssDataAtom_sound hparse hload hhdr hcheck
  have hsz_bound : atom.size ≤ 2 ^ 48 := by
    unfold checkPhdrBssDataAtom at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcheck; omega
  have hrep_len : (List.replicate atom.size (0#8)).length = atom.size := List.length_replicate
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hv, ← hsz, ← hrep_len,
    memPool_stripExec_eq_of_rw _ s0.mem (pl.atomAddr atom.id) (List.replicate atom.size 0#8)
      (by omega) (fun i hi' => by
        have hc := hcells i (by omega)
        exact ⟨hc.1, hc.2.1, by rw [List.getElem_replicate]; exact hc.2.2⟩),
    hrep_len]
  exact Entails.trans (BssDataAtomInit.of_checkPhdrBss hparse hload hhdr hcheck) (bupd_intro _)

theorem carve_leaf_bssInFileSlice_stripExec {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {badLo badHi ePhnum lo hi fileOff size : Nat}
    {vaddr : BitVec 64} {atom : ObjDataAtom} {pl : LinkPlacement}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hlo : decide (lo ≤ vaddr.toNat) = true)
    (hhi : decide (vaddr.toNat + size ≤ hi) = true)
    (hbound : decide (hi ≤ 2 ^ 64) = true)
    (hv : pl.atomAddr atom.id = vaddr) (hsz : atom.size = size)
    (hslice : slice = (elfBytes.drop fileOff).take size)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff (pl.atomAddr atom.id) atom.size 6 1 = true)
    (hreal : dataAtomRealizesSlice atom pl slice = true)
    (hzero : (atom.relocs.isEmpty && atom.bytes.all (· == 0#8)) = true) :
    memPool (stripExecMem (inRange badLo badHi) s0.mem) (staticRangeDom lo hi) ⊢
      |==> BssDataAtomInit atom pl := by
  have hslice' : slice = (elfBytes.drop fileOff).take atom.size := hsz ▸ hslice
  obtain ⟨_, hlen_eq, _, hcells⟩ :=
    phdrMapsFileSlice_rw_sound hparse hload hhdr hslice' hphdr
  have hbounds := dataAtomRealizesSlice_bounds hreal
  refine Entails.trans (memPool_sub_addrRange _ hlo hhi hbound) ?_
  rw [← hv, ← hsz, ← hlen_eq, memPool_stripExec_eq_of_rw _ s0.mem (pl.atomAddr atom.id) slice
    (by omega) (fun i hi' => hcells i (by omega)), hlen_eq]
  exact Entails.trans
    (Entails.trans (RWDataAtomInit.of_phdrAndRealizes hparse hload hhdr hslice' hphdr hreal)
      (BssDataAtomInit.of_rwDataAtomInit_zero hzero))
    (bupd_intro _)

/-! ## 3. `RxWordAt` Certificate Bridge for Trampoline Unreachability -/

/-- Certifies `RxWordAt s0.mem (base + 4*k) w` from `phdrMapsFileSlice ... 5 2 = true` and a
    matching ELF file slice `slice` whose 32-bit little-endian word at byte offset `4*k` is `w`. -/
theorem rxWordAt_of_phdrMapsFileSlice_rx {elfBytes : List (BitVec 8)} {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {hdrBytes slice : List (BitVec 8)} {ePhnum fileOff len k : Nat}
    {base : BitVec 64} {w : BitVec 32}
    (hparse : ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs = .ok s0)
    (hhdr : hdrBytes = elfBytes.take (64 + 56 * ePhnum))
    (hslice : slice = (elfBytes.drop fileOff).take len)
    (hphdr : phdrMapsFileSlice hdrBytes ePhnum fileOff base len 5 2 = true)
    (hal : base.toNat % 4 = 0) (hk : 4 * k + 4 ≤ len)
    (hw : Arm64.word32OfBytesLE slice (4 * k) = w) :
    RxWordAt s0.mem (base + BitVec.ofNat 64 (4 * k)) w := by
  obtain ⟨hbrk_le, hlen_eq, _, hcells⟩ :=
    phdrMapsFileSlice_rx_sound hparse hload hhdr hslice hphdr
  have hbrk_lt : img.brkStart.toNat < 2 ^ 64 := img.brkStart.isLt
  have hpc_toNat : (base + BitVec.ofNat 64 (4 * k)).toNat = base.toNat + 4 * k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : base.toNat + 4 * k < 2 ^ 64)]
  have haddr : ∀ j < 4, (base + BitVec.ofNat 64 (4 * k)) + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (4 * k + j) := by
    intro j hj
    rw [BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 4 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : j < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 4 * k + j < 2 ^ 64)]
  have hread : ∀ j (hj : j < 4),
      s0.mem.read8 (base + BitVec.ofNat 64 (4 * k) + BitVec.ofNat 64 j) =
        slice.getD (4 * k + j) 0#8 := by
    intro j hj
    rw [haddr j hj]
    have hc := (hcells (4 * k + j) (by omega)).2.2
    rw [hc]
    simp [List.getD, List.getElem?_eq_getElem (by omega : 4 * k + j < slice.length)]
  refine ⟨by omega, fun j hj => ?_, ?_⟩
  · rw [haddr j hj]; exact (hcells (4 * k + j) (by omega)).1
  · unfold Mem.read32
    have h0 := hread 0 (by decide)
    have h1 := hread 1 (by decide)
    have h2 := hread 2 (by decide)
    have h3 := hread 3 (by decide)
    dsimp only at h0 h1 h2 h3 ⊢
    rw [h0, h1, h2, h3]
    simpa [Arm64.word32OfBytesLE] using hw

/-! ## 4. Stripped-Execute Term Elaborators (Mirrors `StaticCarve` with `[lo, hi)` Filter) -/

meta section

open Lean Elab Meta

private inductive StripAtomKind where
  | rawRoSlice (fileOff : Nat) (sliceConst phdrThm : Name)
  | rawRelroSlice (fileOff : Nat) (sliceConst phdrThm : Name)
  | codeSlice (fileOff : Nat) (atomConst sliceConst sliceThm : Name)
  | codePhdrAndRealizes (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  | roDataSlice (fileOff : Nat) (atomConst sliceConst sliceThm : Name)
  | relroDataAtom (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  | gotSlot (fileOff : Nat) (isRw : Bool) (targetExpr : Expr) (sliceConst phdrThm bytesThm : Name)
  | rwDataAtom (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  | bssDataAtom (atomConst bssThm : Name)
  | bssInFileSlice (fileOff : Nat) (atomConst sliceConst phdrThm realizesThm : Name)
  deriving Inhabited

private structure StripEntry where
  vaddrNat : Nat
  vaddrExpr : Expr
  size : Nat
  kind : StripAtomKind
  deriving Inhabited

private structure StripConfig where
  placementConst : Name
  hdrBytesConst : Name
  ePhnum : Nat
  entries : Array StripEntry

private structure StripSliceReq where
  fileOff : Nat
  size : Nat
  sliceConst : Name
  entryIdx : Nat
  deriving Inhabited

private inductive StripSliceTree where
  | leaf (req : StripSliceReq) (treeExpr : Expr)
  | node (l r : StripSliceTree) (treeExpr : Expr)
  deriving Inhabited

private def StripSliceTree.treeExpr : StripSliceTree → Expr
  | .leaf _ e => e
  | .node _ _ e => e

private def decNat (e : Expr) : MetaM Nat := do
  if let some n := e.rawNatLit? then return n
  if let some n ← Lean.Meta.evalNat e then return n
  let ew ← whnf e
  if let some n := ew.rawNatLit? then return n
  if let some n ← Lean.Meta.evalNat ew then return n
  throwError "strip_exec_carve: expected concrete Nat, got:\n  {e}"

private def decString (e : Expr) : MetaM String := do
  let ew ← whnf e
  if let .lit (.strVal s) := ew then return s
  throwError "strip_exec_carve: expected concrete String, got:\n  {e}"

private def decBool (e : Expr) : MetaM Bool := do
  let ew ← whnf e
  if ew.isConstOf ``Bool.true then return true
  if ew.isConstOf ``Bool.false then return false
  throwError "strip_exec_carve: expected concrete Bool, got:\n  {e}"

private partial def decName (e : Expr) : MetaM Name := do
  if let some n := e.name? then return n
  let ew ← whnf e
  if let some n := ew.name? then return n
  let fn := ew.getAppFn
  let args := ew.getAppArgs
  if fn.isConstOf ``Name.anonymous then return .anonymous
  if fn.isConstOf ``Name.str && args.size == 2 then
    return Name.str (← decName args[0]!) (← decString args[1]!)
  if fn.isConstOf ``Name.num && args.size == 2 then
    return Name.num (← decName args[0]!) (← decNat args[1]!)
  throwError "strip_exec_carve: expected concrete Name, got:\n  {e}"

private partial def decList {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (Array α) := do
  let mut cur := e
  let mut acc : Array α := #[]
  while true do
    let cw ← whnf cur
    if cw.isAppOfArity ``List.nil 1 then return acc
    else if cw.isAppOfArity ``List.cons 3 then
      let args := cw.getAppArgs
      acc := acc.push (← f args[1]!)
      cur := args[2]!
    else throwError "strip_exec_carve: expected concrete List, got:\n  {cw}"
  return acc

private def decArray {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (Array α) := do
  let ew ← whnf e
  if ew.isAppOfArity ``Array.mk 2 then decList f ew.appArg!
  else throwError "strip_exec_carve: expected concrete Array, got:\n  {ew}"

private def decBv64 (e : Expr) : MetaM (Nat × Expr) := do
  let v ← decNat (mkApp2 (mkConst ``BitVec.toNat) (mkNatLit 64) e)
  return (v, Arm64.IncludeBytes.bv64Expr v)

private def decAtomKind (e : Expr) : MetaM StripAtomKind := do
  let ew ← whnf e
  let fn := ew.getAppFn
  let args := ew.getAppArgs
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.rawRoSlice && args.size == 3 then
    return .rawRoSlice (← decNat args[0]!) (← decName args[1]!) (← decName args[2]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.rawRelroSlice && args.size == 3 then
    return .rawRelroSlice (← decNat args[0]!) (← decName args[1]!) (← decName args[2]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.codeSlice && args.size == 4 then
    return .codeSlice (← decNat args[0]!) (← decName args[1]!) (← decName args[2]!) (← decName args[3]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.codePhdrAndRealizes && args.size == 5 then
    return .codePhdrAndRealizes (← decNat args[0]!) (← decName args[1]!) (← decName args[2]!)
      (← decName args[3]!) (← decName args[4]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.roDataSlice && args.size == 4 then
    return .roDataSlice (← decNat args[0]!) (← decName args[1]!) (← decName args[2]!) (← decName args[3]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.relroDataAtom && args.size == 5 then
    return .relroDataAtom (← decNat args[0]!) (← decName args[1]!) (← decName args[2]!)
      (← decName args[3]!) (← decName args[4]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.gotSlot && args.size == 6 then
    return .gotSlot (← decNat args[0]!) (← decBool args[1]!) args[2]!
      (← decName args[3]!) (← decName args[4]!) (← decName args[5]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.rwDataAtom && args.size == 5 then
    return .rwDataAtom (← decNat args[0]!) (← decName args[1]!) (← decName args[2]!)
      (← decName args[3]!) (← decName args[4]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.bssDataAtom && args.size == 2 then
    return .bssDataAtom (← decName args[0]!) (← decName args[1]!)
  if fn.isConstOf ``AtomSep.ObjLink.StaticAtomKind.bssInFileSlice && args.size == 5 then
    return .bssInFileSlice (← decNat args[0]!) (← decName args[1]!) (← decName args[2]!)
      (← decName args[3]!) (← decName args[4]!)
  throwError "strip_exec_carve: unexpected StaticAtomKind:\n  {ew}"

private def decEntry (e : Expr) : MetaM StripEntry := do
  let ew ← whnf e
  if ew.isAppOfArity ``AtomSep.ObjLink.StaticAtomEntry.mk 3 then
    let args := ew.getAppArgs
    let (vNat, vExpr) ← decBv64 args[0]!
    return { vaddrNat := vNat, vaddrExpr := vExpr, size := ← decNat args[1]!, kind := ← decAtomKind args[2]! }
  throwError "strip_exec_carve: expected StaticAtomEntry.mk, got:\n  {ew}"

private def decFilteredConfig (cfgConst : Name) (badLo badHi : Nat) : MetaM StripConfig := do
  let ew ← whnf (mkConst cfgConst)
  if ew.isAppOfArity ``AtomSep.ObjLink.StaticElfConfig.mk 9 then
    let args := ew.getAppArgs
    let allEntries ← decArray decEntry args[8]!
    let kept := allEntries.filter fun e => !(e.vaddrNat < badHi && badLo < e.vaddrNat + e.size)
    return {
      placementConst := ← decName args[0]!
      hdrBytesConst := ← decName args[1]!
      ePhnum := ← decNat args[5]!
      entries := kept
    }
  throwError "strip_exec_carve: expected StaticElfConfig.mk from `{cfgConst}`"

private def mkReflBoolTrue : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)

private def mkReflBv64 (e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkApp (mkConst ``BitVec) (mkNatLit 64)) e

private def mkReflNat (e : Expr) : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) e

private inductive StripPropSubtree where
  | pers (prop : Expr) (persInst : Expr)
  | rw (prop : Expr)
  | both (persProp : Expr) (persInst : Expr) (rwProp : Expr)
  deriving Inhabited

private def stripEntryPropLeaf (plExpr : Expr) (entry : StripEntry) : StripPropSubtree :=
  match entry.kind with
  | .rawRoSlice _ sliceConst _ | .rawRelroSlice _ sliceConst _ =>
    let sliceE := mkConst sliceConst
    .pers (mkApp3 (mkConst ``AtomSep.ptsTo) entry.vaddrExpr (mkConst ``AtomSep.Dfrac.discarded) sliceE)
      (mkApp2 (mkConst ``AtomSep.sepPersistent_ptsTo_discarded) entry.vaddrExpr sliceE)
  | .codeSlice _ atomConst _ _ | .codePhdrAndRealizes _ atomConst _ _ _ =>
    let atomE := mkConst atomConst
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE plExpr)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentCodeAtomLoaded) atomE plExpr)
  | .roDataSlice _ atomConst _ _ | .relroDataAtom _ atomConst _ _ _ =>
    let atomE := mkConst atomConst
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE plExpr)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentRODataAtomLoaded) atomE plExpr)
  | .gotSlot _ _ tgtExpr _ _ _ =>
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.GotSlotFrozen) plExpr tgtExpr)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentGotSlotFrozen) plExpr tgtExpr)
  | .rwDataAtom _ atomConst _ _ _ =>
    .rw (mkApp2 (mkConst ``AtomSep.ObjLink.RWDataAtomInit) (mkConst atomConst) plExpr)
  | .bssDataAtom atomConst _ | .bssInFileSlice _ atomConst _ _ _ =>
    .rw (mkApp2 (mkConst ``AtomSep.ObjLink.BssDataAtomInit) (mkConst atomConst) plExpr)

private partial def buildStripPropTree (plExpr : Expr) (entries : Array StripEntry)
    (l r : Nat) : StripPropSubtree :=
  if r - l ≤ 1 then stripEntryPropLeaf plExpr entries[l]!
  else
    let mid := l + (r - l) / 2
    let left := buildStripPropTree plExpr entries l mid
    let right := buildStripPropTree plExpr entries mid r
    let mkSep p1 p2 := mkApp2 (mkConst ``AtomSep.sepConj) p1 p2
    let mkPers p1 p2 i1 i2 := mkApp4 (mkConst ``AtomSep.sepPersistent_sepConj) p1 p2 i1 i2
    match left, right with
    | .pers p1 i1, .pers p2 i2 => .pers (mkSep p1 p2) (mkPers p1 p2 i1 i2)
    | .rw w1, .rw w2 => .rw (mkSep w1 w2)
    | .pers p1 i1, .rw w2 => .both p1 i1 w2
    | .rw w1, .pers p2 i2 => .both p2 i2 w1
    | .pers p1 i1, .both p2 i2 w2 => .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) w2
    | .both p1 i1 w1, .pers p2 i2 => .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) w1
    | .rw w1, .both p2 i2 w2 => .both p2 i2 (mkSep w1 w2)
    | .both p1 i1 w1, .rw w2 => .both p1 i1 (mkSep w1 w2)
    | .both p1 i1 w1, .both p2 i2 w2 => .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) (mkSep w1 w2)

private def stripEntryFileSlice? (entry : StripEntry) : Option (Nat × Name × Nat) :=
  match entry.kind with
  | .rawRoSlice off s _ | .rawRelroSlice off s _ => some (off, s, entry.size)
  | .codeSlice off _ s _ | .codePhdrAndRealizes off _ s _ _ => some (off, s, entry.size)
  | .roDataSlice off _ s _ | .relroDataAtom off _ s _ _ => some (off, s, entry.size)
  | .gotSlot off _ _ s _ _ => some (off, s, 8)
  | .rwDataAtom off _ s _ _ | .bssInFileSlice off _ s _ _ => some (off, s, entry.size)
  | .bssDataAtom _ _ => none

private def buildStripSliceRuns (entries : Array StripEntry) : Array (Array StripSliceReq) := Id.run do
  let mut reqs : Array StripSliceReq := #[]
  for idx in [0:entries.size] do
    if let some (off, s, sz) := stripEntryFileSlice? entries[idx]! then
      reqs := reqs.push { fileOff := off, size := sz, sliceConst := s, entryIdx := idx }
  let sorted := reqs.qsort fun a b =>
    a.fileOff < b.fileOff ||
    (a.fileOff == b.fileOff && (a.size < b.size || (a.size == b.size && a.entryIdx < b.entryIdx)))
  let mut remaining := sorted
  let mut runs : Array (Array StripSliceReq) := #[]
  while !remaining.isEmpty do
    let mut curRun : Array StripSliceReq := #[]
    let mut leftover : Array StripSliceReq := #[]
    let mut curEnd : Nat := 0
    for item in remaining do
      if curRun.isEmpty || curEnd ≤ item.fileOff then
        curRun := curRun.push item; curEnd := item.fileOff + item.size
      else leftover := leftover.push item
    runs := runs.push curRun; remaining := leftover
  return runs

private partial def buildStripSliceTree (run : Array StripSliceReq) (lo hi : Nat) : StripSliceTree :=
  if hi - lo ≤ 1 then
    let req := run[lo]!
    .leaf req (mkApp3 (mkConst ``AtomSep.Process.SliceTree.leaf)
      (mkNatLit req.fileOff) (mkNatLit req.size) (mkConst req.sliceConst))
  else
    let mid := lo + (hi - lo) / 2
    let l := buildStripSliceTree run lo mid
    let r := buildStripSliceTree run mid hi
    .node l r (mkApp2 (mkConst ``AtomSep.Process.SliceTree.node) l.treeExpr r.treeExpr)

private partial def collectStripSliceProofs (elfBytesE : Expr) (t : StripSliceTree) (curPrf : Expr)
    (acc : Std.HashMap Nat (Expr × Expr)) : Std.HashMap Nat (Expr × Expr) :=
  match t with
  | .leaf req _ =>
    let offE := mkNatLit req.fileOff
    let szE := mkNatLit req.size
    let sliceE := mkConst req.sliceConst
    let hslen := mkApp5 (mkConst ``AtomSep.Process.AllSlicesMatch.leaf_len) elfBytesE offE szE sliceE curPrf
    let hslice := mkApp5 (mkConst ``AtomSep.Process.AllSlicesMatch.leaf_eq) elfBytesE offE szE sliceE curPrf
    acc.insert req.entryIdx (hslen, hslice)
  | .node l r _ =>
    let pL := mkApp4 (mkConst ``AtomSep.Process.AllSlicesMatch.left) elfBytesE l.treeExpr r.treeExpr curPrf
    let pR := mkApp4 (mkConst ``AtomSep.Process.AllSlicesMatch.right) elfBytesE l.treeExpr r.treeExpr curPrf
    collectStripSliceProofs elfBytesE r pR (collectStripSliceProofs elfBytesE l pL acc)

private inductive StripCarveSubtree where
  | pers (prop : Expr) (persInst : Expr) (proof : Expr)
  | rw (prop : Expr) (proof : Expr)
  | both (persProp : Expr) (persInst : Expr) (rwProp : Expr) (proof : Expr)
  deriving Inhabited

private def buildStripCarveLeaf (cfg : StripConfig) (sliceMap : Std.HashMap Nat (Expr × Expr))
    (badLoE badHiE elfBytesE hdrEqE imgE inputsE s0E hparseE hloadE : Expr)
    (idx lo hi : Nat) (entry : StripEntry) : StripCarveSubtree :=
  let plE := mkConst cfg.placementConst
  let hdrE := mkConst cfg.hdrBytesConst
  let ePhnumE := mkNatLit cfg.ePhnum
  let loE := mkNatLit lo
  let hiE := mkNatLit hi
  let szE := mkNatLit entry.size
  let vE := entry.vaddrExpr
  let eqT := mkReflBoolTrue
  let getSl := fun () => sliceMap[idx]!
  match entry.kind with
  | .rawRoSlice off s phdrThm =>
    let sliceE := mkConst s
    let (_, hslice) := getSl ()
    let prf := mkAppN (mkConst ``carve_leaf_rawRoSlice_stripExec) #[
      elfBytesE, imgE, inputsE, s0E, hdrE, sliceE, badLoE, badHiE,
      ePhnumE, loE, hiE, mkNatLit off, szE, vE,
      hparseE, hloadE, hdrEqE, eqT, eqT, eqT, hslice, mkConst phdrThm
    ]
    .pers (mkApp3 (mkConst ``AtomSep.ptsTo) vE (mkConst ``AtomSep.Dfrac.discarded) sliceE)
      (mkApp2 (mkConst ``AtomSep.sepPersistent_ptsTo_discarded) vE sliceE) prf
  | .rawRelroSlice off s phdrThm =>
    let sliceE := mkConst s
    let (_, hslice) := getSl ()
    let prf := mkAppN (mkConst ``carve_leaf_rawRelroSlice_stripExec) #[
      elfBytesE, imgE, inputsE, s0E, hdrE, sliceE, badLoE, badHiE,
      ePhnumE, loE, hiE, mkNatLit off, szE, vE,
      hparseE, hloadE, hdrEqE, eqT, eqT, eqT, hslice, mkConst phdrThm
    ]
    .pers (mkApp3 (mkConst ``AtomSep.ptsTo) vE (mkConst ``AtomSep.Dfrac.discarded) sliceE)
      (mkApp2 (mkConst ``AtomSep.sepPersistent_ptsTo_discarded) vE sliceE) prf
  | .codeSlice off atomConst s sliceThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst s
    let (hslen, hslice) := getSl ()
    let prf := mkAppN (mkConst ``carve_leaf_codeSlice_stripExec) #[
      elfBytesE, imgE, inputsE, s0E, hdrE, sliceE, badLoE, badHiE,
      ePhnumE, loE, hiE, mkNatLit off, szE, vE, atomE, plE,
      hparseE, hloadE, hdrEqE, eqT, eqT, eqT, eqT, mkReflBv64 vE, hslen, hslice, mkConst sliceThm
    ]
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE plE)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentCodeAtomLoaded) atomE plE) prf
  | .codePhdrAndRealizes off atomConst s phdrThm realThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst s
    let (hslen, hslice) := getSl ()
    let prf := mkAppN (mkConst ``carve_leaf_codePhdrAndRealizes_stripExec) #[
      elfBytesE, imgE, inputsE, s0E, hdrE, sliceE, badLoE, badHiE,
      ePhnumE, loE, hiE, mkNatLit off, szE, vE, atomE, plE,
      hparseE, hloadE, hdrEqE, eqT, eqT, eqT, eqT, mkReflBv64 vE, hslen, hslice,
      mkConst phdrThm, mkConst realThm
    ]
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.CodeAtomLoaded) atomE plE)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentCodeAtomLoaded) atomE plE) prf
  | .roDataSlice off atomConst s sliceThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst s
    let (_, hslice) := getSl ()
    let prf := mkAppN (mkConst ``carve_leaf_roDataSlice_stripExec) #[
      elfBytesE, imgE, inputsE, s0E, hdrE, sliceE, badLoE, badHiE,
      ePhnumE, loE, hiE, mkNatLit off, szE, vE, atomE, plE,
      hparseE, hloadE, hdrEqE, eqT, eqT, eqT, mkReflBv64 vE, mkReflNat szE, hslice, mkConst sliceThm
    ]
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE plE)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentRODataAtomLoaded) atomE plE) prf
  | .relroDataAtom off atomConst s phdrThm realThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst s
    let (_, hslice) := getSl ()
    let prf := mkAppN (mkConst ``carve_leaf_relroDataAtom_stripExec) #[
      elfBytesE, imgE, inputsE, s0E, hdrE, sliceE, badLoE, badHiE,
      ePhnumE, loE, hiE, mkNatLit off, szE, vE, atomE, plE,
      hparseE, hloadE, hdrEqE, eqT, eqT, eqT, mkReflBv64 vE, mkReflNat szE, hslice,
      mkConst phdrThm, mkConst realThm
    ]
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.RODataAtomLoaded) atomE plE)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentRODataAtomLoaded) atomE plE) prf
  | .gotSlot off isRw tgtE s phdrThm bytesThm =>
    let sliceE := mkConst s
    let (_, hslice) := getSl ()
    let thmName := if isRw then ``carve_leaf_gotSlot_rw_stripExec else ``carve_leaf_gotSlot_ro_stripExec
    let prf := mkAppN (mkConst thmName) #[
      elfBytesE, imgE, inputsE, s0E, hdrE, sliceE, badLoE, badHiE,
      ePhnumE, loE, hiE, mkNatLit off, vE, plE, tgtE,
      hparseE, hloadE, hdrEqE, eqT, eqT, eqT, mkReflBv64 vE, hslice,
      mkConst phdrThm, mkConst bytesThm
    ]
    .pers (mkApp2 (mkConst ``AtomSep.ObjLink.GotSlotFrozen) plE tgtE)
      (mkApp2 (mkConst ``AtomSep.ObjLink.instSepPersistentGotSlotFrozen) plE tgtE) prf
  | .rwDataAtom off atomConst s phdrThm realThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst s
    let (_, hslice) := getSl ()
    let prf := mkAppN (mkConst ``carve_leaf_rwDataAtom_stripExec) #[
      elfBytesE, imgE, inputsE, s0E, hdrE, sliceE, badLoE, badHiE,
      ePhnumE, loE, hiE, mkNatLit off, szE, vE, atomE, plE,
      hparseE, hloadE, hdrEqE, eqT, eqT, eqT, mkReflBv64 vE, mkReflNat szE, hslice,
      mkConst phdrThm, mkConst realThm
    ]
    .rw (mkApp2 (mkConst ``AtomSep.ObjLink.RWDataAtomInit) atomE plE) prf
  | .bssDataAtom atomConst bssThm =>
    let atomE := mkConst atomConst
    let prf := mkAppN (mkConst ``carve_leaf_bssDataAtom_stripExec) #[
      elfBytesE, imgE, inputsE, s0E, hdrE, badLoE, badHiE,
      ePhnumE, loE, hiE, szE, vE, atomE, plE,
      hparseE, hloadE, hdrEqE, eqT, eqT, eqT, mkReflBv64 vE, mkReflNat szE, mkConst bssThm
    ]
    .rw (mkApp2 (mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE plE) prf
  | .bssInFileSlice off atomConst s phdrThm realThm =>
    let atomE := mkConst atomConst
    let sliceE := mkConst s
    let (_, hslice) := getSl ()
    let prf := mkAppN (mkConst ``carve_leaf_bssInFileSlice_stripExec) #[
      elfBytesE, imgE, inputsE, s0E, hdrE, sliceE, badLoE, badHiE,
      ePhnumE, loE, hiE, mkNatLit off, szE, vE, atomE, plE,
      hparseE, hloadE, hdrEqE, eqT, eqT, eqT, mkReflBv64 vE, mkReflNat szE, hslice,
      mkConst phdrThm, mkConst realThm, eqT
    ]
    .rw (mkApp2 (mkConst ``AtomSep.ObjLink.BssDataAtomInit) atomE plE) prf

private partial def buildStripCarveTree (cfg : StripConfig) (sliceMap : Std.HashMap Nat (Expr × Expr))
    (badLoE badHiE elfBytesE hdrEqE imgE inputsE s0E stripMemE hparseE hloadE : Expr)
    (l r lo hi : Nat) : StripCarveSubtree :=
  if r - l ≤ 1 then
    buildStripCarveLeaf cfg sliceMap badLoE badHiE elfBytesE hdrEqE imgE inputsE s0E hparseE hloadE
      l lo hi cfg.entries[l]!
  else
    let mid := l + (r - l) / 2
    let cut := cfg.entries[mid]!.vaddrNat
    let left := buildStripCarveTree cfg sliceMap badLoE badHiE elfBytesE hdrEqE imgE inputsE s0E
      stripMemE hparseE hloadE l mid lo cut
    let right := buildStripCarveTree cfg sliceMap badLoE badHiE elfBytesE hdrEqE imgE inputsE s0E
      stripMemE hparseE hloadE mid r cut hi
    let loE := mkNatLit lo; let cutE := mkNatLit cut; let hiE := mkNatLit hi
    let eqT := mkReflBoolTrue
    let mkSep p1 p2 := mkApp2 (mkConst ``AtomSep.sepConj) p1 p2
    let mkPers p1 p2 i1 i2 := mkApp4 (mkConst ``AtomSep.sepPersistent_sepConj) p1 p2 i1 i2
    match left, right with
    | .pers p1 i1 hl, .pers p2 i2 hr =>
      .pers (mkSep p1 p2) (mkPers p1 p2 i1 i2)
        (mkAppN (mkConst ``AtomSep.Process.carve_merge_adj) #[stripMemE, loE, cutE, hiE, p1, p2, eqT, eqT, hl, hr])
    | .rw w1 hl, .rw w2 hr =>
      .rw (mkSep w1 w2)
        (mkAppN (mkConst ``AtomSep.Process.carve_merge_adj) #[stripMemE, loE, cutE, hiE, w1, w2, eqT, eqT, hl, hr])
    | .pers p1 i1 hl, .rw w2 hr =>
      .both p1 i1 w2
        (mkAppN (mkConst ``AtomSep.Process.carve_merge_adj) #[stripMemE, loE, cutE, hiE, p1, w2, eqT, eqT, hl, hr])
    | .rw w1 hl, .pers p2 i2 hr =>
      .both p2 i2 w1
        (mkAppN (mkConst ``AtomSep.Process.carve_merge_wp) #[stripMemE, loE, cutE, hiE, w1, p2, eqT, eqT, hl, hr])
    | .pers p1 i1 hl, .both p2 i2 w2 hr =>
      .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) w2
        (mkAppN (mkConst ``AtomSep.Process.carve_merge_pb) #[stripMemE, loE, cutE, hiE, p1, p2, w2, eqT, eqT, hl, hr])
    | .both p1 i1 w1 hl, .pers p2 i2 hr =>
      .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) w1
        (mkAppN (mkConst ``AtomSep.Process.carve_merge_bp) #[stripMemE, loE, cutE, hiE, p1, w1, p2, eqT, eqT, hl, hr])
    | .rw w1 hl, .both p2 i2 w2 hr =>
      .both p2 i2 (mkSep w1 w2)
        (mkAppN (mkConst ``AtomSep.Process.carve_merge_wb) #[stripMemE, loE, cutE, hiE, w1, p2, w2, eqT, eqT, hl, hr])
    | .both p1 i1 w1 hl, .rw w2 hr =>
      .both p1 i1 (mkSep w1 w2)
        (mkAppN (mkConst ``AtomSep.Process.carve_merge_bw) #[stripMemE, loE, cutE, hiE, p1, w1, w2, eqT, eqT, hl, hr])
    | .both p1 i1 w1 hl, .both p2 i2 w2 hr =>
      .both (mkSep p1 p2) (mkPers p1 p2 i1 i2) (mkSep w1 w2)
        (mkAppN (mkConst ``AtomSep.Process.carve_merge_bb) #[stripMemE, loE, cutE, hiE, p1, w1, p2, w2, eqT, eqT, hl, hr])

syntax (name := stripExecSliceTreeTerm)
  "__strip_exec_slice_tree% " num ppSpace ident ppSpace num ppSpace num : term

@[term_elab stripExecSliceTreeTerm]
def elabStripExecSliceTreeTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__strip_exec_slice_tree% $idxNum:num $cfgId:ident $loNum:num $hiNum:num) =>
    let cfgName ← realizeGlobalConstNoOverload cfgId
    let cfg ← decFilteredConfig cfgName loNum.getNat hiNum.getNat
    let runs := buildStripSliceRuns cfg.entries
    let run := runs[idxNum.getNat]!
    return (buildStripSliceTree run 0 run.size).treeExpr
  | _ => throwUnsupportedSyntax

syntax (name := stripExecPropTerm)
  "__strip_exec_carve_prop% " num ppSpace ident ppSpace num ppSpace num : term

@[term_elab stripExecPropTerm]
def elabStripExecPropTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__strip_exec_carve_prop% $kindNum:num $cfgId:ident $loNum:num $hiNum:num) =>
    let cfgName ← realizeGlobalConstNoOverload cfgId
    let cfg ← decFilteredConfig cfgName loNum.getNat hiNum.getNat
    let plE := mkConst cfg.placementConst
    let (loadedE, persE, writableE) :=
      if cfg.entries.isEmpty then
        (mkConst ``AtomSep.emp, mkConst ``AtomSep.sepPersistent_emp, mkConst ``AtomSep.emp)
      else
        match buildStripPropTree plE cfg.entries 0 cfg.entries.size with
        | .both p inst w => (p, inst, w)
        | .pers p inst => (p, inst, mkConst ``AtomSep.emp)
        | .rw w => (mkConst ``AtomSep.emp, mkConst ``AtomSep.sepPersistent_emp, w)
    match kindNum.getNat with
    | 0 => return loadedE
    | 1 => return persE
    | _ => return writableE
  | _ => throwUnsupportedSyntax

syntax (name := stripExecProofTerm)
  "__strip_exec_carve_proof% " ident ppSpace ident ppSpace num ppSpace num ppSpace
    ident ppSpace ident ppSpace ident ppSpace ident ppSpace ident ppSpace ident ppSpace ident : term

@[term_elab stripExecProofTerm]
def elabStripExecProofTerm : Term.TermElab := fun stx _ => do
  match stx with
  | `(__strip_exec_carve_proof% $matchId:ident $cfgId:ident $loNum:num $hiNum:num
        $elfBytesT:ident $hdrEqT:ident $imgT:ident $inputsT:ident $s0T:ident
        $hparseT:ident $hloadT:ident) =>
    let badLo := loNum.getNat
    let badHi := hiNum.getNat
    let cfgName ← realizeGlobalConstNoOverload cfgId
    let cfg ← decFilteredConfig cfgName badLo badHi
    let elfBytesE ← Term.elabTerm elfBytesT none
    let hdrEqE ← Term.elabTerm hdrEqT none
    let imgE ← Term.elabTerm imgT none
    let inputsE ← Term.elabTerm inputsT none
    let s0E ← Term.elabTerm s0T none
    let hparseE ← Term.elabTerm hparseT none
    let hloadE ← Term.elabTerm hloadT none
    let matchE ← Term.elabTerm matchId none
    let runs := buildStripSliceRuns cfg.entries
    if runs.size != 1 then
      throwError "strip_exec_carve: expected 1 slice run, got {runs.size}"
    let run := runs[0]!
    let bt := buildStripSliceTree run 0 run.size
    let sliceMap := collectStripSliceProofs elfBytesE bt matchE {}
    let badLoE := mkNatLit badLo
    let badHiE := mkNatLit badHi
    let s0MemE := mkApp3 (mkConst ``Arm64.CpuState.mem)
      (mkConst ``Arm64.LinuxOsState) (mkConst ``Arm64.LinuxVmMeta) s0E
    let stripMemE := mkApp2 (mkConst ``stripExecMem)
      (mkApp2 (mkConst ``inRange) badLoE badHiE) s0MemE
    let boundVal := Arm64.Process.STACK_BASE_MIN
    let boundE := mkConst ``Arm64.Process.STACK_BASE_MIN
    if cfg.entries.isEmpty then
      return mkApp2 (mkConst ``AtomSep.Process.carve_root_empty) stripMemE boundE
    let root := buildStripCarveTree cfg sliceMap badLoE badHiE elfBytesE hdrEqE imgE inputsE s0E
      stripMemE hparseE hloadE 0 cfg.entries.size 0 boundVal
    match root with
    | .both p _ w prf =>
      return mkAppN (mkConst ``AtomSep.Process.carve_root_both) #[stripMemE, boundE, p, w, prf]
    | .pers p _ prf =>
      return mkAppN (mkConst ``AtomSep.Process.carve_root_pers) #[stripMemE, boundE, p, prf]
    | .rw w prf =>
      return mkAppN (mkConst ``AtomSep.Process.carve_root_rw) #[stripMemE, boundE, w, prf]
  | _ => throwUnsupportedSyntax

end

end BugInjection.Proofs.Computational.Tier1b.StripExecCarve
