/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastEval
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr
public import BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead
import BugInjection.Proofs.Spec.CliExec.SyscallFsSound

/-!
# Foundational `CellsHavePerm` and `TagsBounded` Preservation Lemmas (`Reloc.InvariantsBase`)

Core tag-boundedness and `FastMem` cell-permission preservation lemmas shared across
`Reloc.InvariantsMem` and `Reloc.Invariants`.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsBase

set_option autoImplicit false

open Arm64 (AddrMode Mem Memory MemWidth Perm Reg SimdMemSize Width)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (btGet withForcedBV_eq)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.FastEval (fastSimdStoreRegs)
open Symbolic.BugInjection.Proofs.CliExec.SyscallFsSound (perm_write8_eq)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  ByteTag MemTags RegTag RelocMeta RelocState VRegTag
  clearMemTagLine64 clearMemTagsLoop getGprTag getMemByteTag getVRegTag
  setGprTag setMemByteTag setVRegTag writeMemRegTag writeMemRegTag_concrete_eq
  getMemByteTag_setMemByteTag_ne getMemByteTag_setMemByteTag_same
  regTag_ofBytes_getByte setVRegTag_getVRegTag_ne setVRegTag_getVRegTag_same
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux (
  ByteTagBounded CellsHavePerm RegTagBounded TagsBounded VRegTagBounded
  fmToMemory fmToMemory_agrees getMemByteTag_clearMemTagLine64
  regTagBounded_concrete regTagBounded_ptr tagsBounded_setGprTag
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemAddr (
  lt_length_of_getElem?_some readMemRegTagChecked readMemRegTagCheckedSlow
  readMemRegTagChecked_eq_slow readSimdMemVRegTagChecked
  readSub64ByteTagChecked relocAdvancePC relocApplyWriteback relocRegPtr
  relocWriteReg relocWriteReg64 relocWriteVReg128 trunc32RegTag writeSimdMemVRegTag
)
open BugInjection.Proofs.Spec.CliExec.Reloc.EvalMemRead (
  canWrite_step_of_perm canWrite_subrange relocEvalAddrMode
)

public section

/-! ## Foundational `TagsBounded` Helpers -/

theorem byteTagBounded_concrete (bound : Nat) : ByteTagBounded bound .concrete := trivial

theorem vregTagBounded_concrete (bound : Nat) : VRegTagBounded bound .concrete :=
  ⟨regTagBounded_concrete bound, regTagBounded_concrete bound⟩

theorem regTagBounded_getGprTag {rm : RelocMeta} (htb : TagsBounded rm) (r : Reg) :
    RegTagBounded rm.regions.length (getGprTag rm r) := by
  cases r with
  | sp | xzr => exact regTagBounded_concrete _
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31; simp [getGprTag, regTagBounded_concrete]
    · exact htb.gpr idx h31

theorem regTagBounded_ofBytes {bound : Nat} {b0 b1 b2 b3 b4 b5 b6 b7 : ByteTag}
    (h0 : ByteTagBounded bound b0) (h1 : ByteTagBounded bound b1)
    (h2 : ByteTagBounded bound b2) (h3 : ByteTagBounded bound b3)
    (h4 : ByteTagBounded bound b4) (h5 : ByteTagBounded bound b5)
    (h6 : ByteTagBounded bound b6) (h7 : ByteTagBounded bound b7) :
    RegTagBounded bound (RegTag.ofBytes b0 b1 b2 b3 b4 b5 b6 b7) := by
  intro j hj
  rw [regTag_ofBytes_getByte _ _ _ _ _ _ _ _ hj]
  match j with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7

theorem regTagBounded_trunc32 {bound : Nat} {t : RegTag} (ht : RegTagBounded bound t) :
    RegTagBounded bound (trunc32RegTag t) := by
  cases t with
  | concrete => exact regTagBounded_concrete bound
  | ptr _ _ | bytes _ _ _ _ _ _ _ _ =>
    exact regTagBounded_ofBytes (ht 0 (by decide)) (ht 1 (by decide))
      (ht 2 (by decide)) (ht 3 (by decide))
      (byteTagBounded_concrete bound) (byteTagBounded_concrete bound)
      (byteTagBounded_concrete bound) (byteTagBounded_concrete bound)

theorem vregTagBounded_mkNorm {bound : Nat} {lo hi : RegTag}
    (hlo : RegTagBounded bound lo) (hhi : RegTagBounded bound hi) :
    VRegTagBounded bound (VRegTag.mkNorm lo hi) := by
  unfold VRegTag.mkNorm
  split
  · exact vregTagBounded_concrete bound
  · exact ⟨hlo, hhi⟩

theorem asWholePtr_lt_regions {regions : List Types.RegionInfo} {canon : BitVec 64} {t : RegTag}
    {r : Nat} {off : BitVec 64} (ht : RegTagBounded regions.length t)
    (hptr : RegTag.asWholePtr regions canon t = some (r, off)) :
    r < regions.length := by
  unfold RegTag.asWholePtr at hptr
  split at hptr
  · injection hptr with hp; injection hp with hr _; subst hr
    have h0 := ht 0 (by decide)
    simpa [RegTag.getByte, ByteTagBounded] using h0
  · split at hptr
    · split at hptr
      · rename_i reg hreg
        split at hptr
        · injection hptr with hp; injection hp with hr _; subst hr
          exact (lt_length_of_getElem?_some hreg).1
        · nomatch hptr
      · nomatch hptr
    · nomatch hptr
  · nomatch hptr

theorem tagsBounded_setVRegTag {rm : RelocMeta} (htb : TagsBounded rm) (idx : BitVec 5)
    {t : VRegTag} (ht : VRegTagBounded rm.regions.length t) :
    TagsBounded (setVRegTag rm idx t) := by
  have hrm_f : (setVRegTag rm idx t).regions = rm.regions ∧
      (setVRegTag rm idx t).memTags = rm.memTags ∧
      (setVRegTag rm idx t).gprTags = rm.gprTags := by
    unfold setVRegTag
    cases t <;> (try cases btGet 5 rm.vregTags idx.toNat) <;>
      (try (rename_i x; cases x)) <;> simp
  refine {
    gpr := fun i hi => by rw [hrm_f.1, getGprTag, hrm_f.2.2]; exact htb.gpr i hi
    vreg := fun i => by
      rw [hrm_f.1]
      by_cases heq : i = idx
      · subst heq; rw [setVRegTag_getVRegTag_same]; exact ht
      · rw [setVRegTag_getVRegTag_ne rm (Ne.symm heq) t]; exact htb.vreg i
    mem := fun a => by rw [hrm_f.1, hrm_f.2.1]; exact htb.mem a
  }

theorem tagsBounded_clearMemTagsLoop_any {rm : RelocMeta} (htb : TagsBounded rm)
    (ea : BitVec 64) (n : Nat) :
    TagsBounded { rm with memTags := clearMemTagsLoop rm.memTags ea n } := by
  have hloop : ∀ (k : Nat) (mt : MemTags) (addr : BitVec 64),
      (∀ x, ByteTagBounded rm.regions.length (getMemByteTag mt x)) →
      ∀ x, ByteTagBounded rm.regions.length (getMemByteTag (clearMemTagsLoop mt addr k) x) := by
    intro k
    induction k with
    | zero => intro mt addr hmt x; exact hmt x
    | succ k ih =>
      intro mt addr hmt x
      apply ih (setMemByteTag mt addr .concrete) (addr + 1#64)
      intro y
      by_cases h : addr = y
      · subst h; rw [getMemByteTag_setMemByteTag_same]; trivial
      · rw [getMemByteTag_setMemByteTag_ne _ h]; exact hmt y
  exact { gpr := htb.gpr, vreg := htb.vreg, mem := hloop n rm.memTags ea htb.mem }

theorem tagsBounded_clearMemTagLine64 {rm : RelocMeta} (htb : TagsBounded rm)
    (a : BitVec 64) :
    TagsBounded { rm with memTags := clearMemTagLine64 rm.memTags (a.toNat / 64) } :=
  { gpr := htb.gpr, vreg := htb.vreg
    mem := fun x => by
      have hli : a.toNat / 64 < 2 ^ 58 := by have := a.isLt; omega
      rw [getMemByteTag_clearMemTagLine64 _ _ hli]
      split
      · trivial
      · exact htb.mem x }

theorem tagsBounded_writeMemRegTag {rm : RelocMeta} (htb : TagsBounded rm)
    (ea : BitVec 64) (n : Nat) {rt : RegTag} (hrt : RegTagBounded rm.regions.length rt) :
    TagsBounded { rm with memTags := writeMemRegTag rm.memTags ea n rt } := by
  have hstep : ∀ (mt : MemTags) (addr : BitVec 64) (bt : ByteTag),
      (∀ x, ByteTagBounded rm.regions.length (getMemByteTag mt x)) →
      ByteTagBounded rm.regions.length bt →
      ∀ x, ByteTagBounded rm.regions.length (getMemByteTag (setMemByteTag mt addr bt) x) := by
    intro mt addr bt hmt hbt x
    by_cases h : addr = x
    · subst h; rw [getMemByteTag_setMemByteTag_same]; exact hbt
    · rw [getMemByteTag_setMemByteTag_ne _ h]; exact hmt x
  cases rt with
  | concrete =>
    rw [writeMemRegTag_concrete_eq]
    exact tagsBounded_clearMemTagsLoop_any htb ea n
  | ptr _ _ | bytes _ _ _ _ _ _ _ _ =>
    refine { gpr := htb.gpr, vreg := htb.vreg, mem := ?_ }
    unfold writeMemRegTag; dsimp only
    split
    · exact hstep _ _ _ htb.mem (hrt 0 (by decide))
    · exact hstep _ _ _ (hstep _ _ _ htb.mem (hrt 0 (by decide))) (hrt 1 (by decide))
    · exact hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ htb.mem
        (hrt 0 (by decide))) (hrt 1 (by decide))) (hrt 2 (by decide))) (hrt 3 (by decide))
    · exact hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _
        (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ (hstep _ _ _ htb.mem
        (hrt 0 (by decide))) (hrt 1 (by decide))) (hrt 2 (by decide))) (hrt 3 (by decide)))
        (hrt 4 (by decide))) (hrt 5 (by decide))) (hrt 6 (by decide))) (hrt 7 (by decide))
    · exact (tagsBounded_clearMemTagsLoop_any htb ea n).mem

theorem tagsBounded_writeSimdMemVRegTag {rm : RelocMeta} (htb : TagsBounded rm)
    (ea : BitVec 64) (sz : SimdMemSize) {vt : VRegTag}
    (hvt : VRegTagBounded rm.regions.length vt) :
    TagsBounded { rm with memTags := writeSimdMemVRegTag rm.memTags ea sz vt } := by
  cases sz with
  | B8 => exact tagsBounded_writeMemRegTag htb ea 1 hvt.1
  | H16 => exact tagsBounded_writeMemRegTag htb ea 2 hvt.1
  | S32 => exact tagsBounded_writeMemRegTag htb ea 4 hvt.1
  | D64 => exact tagsBounded_writeMemRegTag htb ea 8 hvt.1
  | Q128 =>
    have h1 := tagsBounded_writeMemRegTag htb ea 8 hvt.1
    exact tagsBounded_writeMemRegTag h1 (ea + 8#64) 8 hvt.2

theorem byteTagBounded_readSub64 {rm : RelocMeta} (htb : TagsBounded rm)
    (a : BitVec 64) (b : BitVec 8) :
    ByteTagBounded rm.regions.length (readSub64ByteTagChecked rm.regions rm.memTags a b) := by
  unfold readSub64ByteTagChecked
  have hm := htb.mem a
  cases h : getMemByteTag rm.memTags a with
  | concrete | masked _ => trivial
  | ptrByte r off lane =>
    rw [h] at hm; dsimp only
    split
    · cases rm.regions[r]? with
      | none => exact hm
      | some reg =>
        dsimp only
        split
        · trivial
        · exact hm
    · exact hm

theorem regTagBounded_readMemRegTagChecked {rm : RelocMeta} (htb : TagsBounded rm)
    (ea : BitVec 64) (n : Nat) (canonVal : BitVec 64) :
    RegTagBounded rm.regions.length (readMemRegTagChecked rm.regions rm.memTags ea n canonVal) := by
  rw [readMemRegTagChecked_eq_slow]
  unfold readMemRegTagCheckedSlow
  split
  · cases h : readSub64ByteTagChecked rm.regions rm.memTags ea (Types.bv64Byte canonVal 0) with
    | concrete => exact regTagBounded_concrete _
    | ptrByte r off lane =>
      have hb := byteTagBounded_readSub64 htb ea (Types.bv64Byte canonVal 0)
      rw [h] at hb
      intro j hj; match j with | 0 => exact hb | 1 | 2 | 3 | 4 | 5 | 6 | 7 => trivial
    | masked m =>
      intro j hj; match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => trivial
  · exact regTagBounded_ofBytes
      (byteTagBounded_readSub64 htb _ _) (byteTagBounded_readSub64 htb _ _)
      (byteTagBounded_concrete _) (byteTagBounded_concrete _)
      (byteTagBounded_concrete _) (byteTagBounded_concrete _)
      (byteTagBounded_concrete _) (byteTagBounded_concrete _)
  · exact regTagBounded_ofBytes
      (byteTagBounded_readSub64 htb _ _) (byteTagBounded_readSub64 htb _ _)
      (byteTagBounded_readSub64 htb _ _) (byteTagBounded_readSub64 htb _ _)
      (byteTagBounded_concrete _) (byteTagBounded_concrete _)
      (byteTagBounded_concrete _) (byteTagBounded_concrete _)
  · exact regTagBounded_ofBytes
      (htb.mem _) (htb.mem _) (htb.mem _) (htb.mem _)
      (htb.mem _) (htb.mem _) (htb.mem _) (htb.mem _)
  · exact regTagBounded_concrete _

theorem vregTagBounded_readSimdMemVRegTagChecked {rm : RelocMeta} (htb : TagsBounded rm)
    (ea : BitVec 64) (sz : SimdMemSize) (canonVal : BitVec 128) :
    VRegTagBounded rm.regions.length
      (readSimdMemVRegTagChecked rm.regions rm.memTags ea sz canonVal) := by
  cases sz with
  | B8 | H16 | S32 | D64 =>
    exact vregTagBounded_mkNorm (regTagBounded_readMemRegTagChecked htb _ _ _)
      (regTagBounded_concrete _)
  | Q128 =>
    exact vregTagBounded_mkNorm (regTagBounded_readMemRegTagChecked htb _ _ _)
      (regTagBounded_readMemRegTagChecked htb _ _ _)

/-! ## `FastMem` Write Preservation of `CellsHavePerm` & `perm` -/

private theorem mem_write8_clean_and_mapped {m : Memory} {addr : BitVec 64} (v : BitVec 8)
    (hc : ∀ x b, m.cells x ≠ some (none, b)) (hm : m.cells addr ≠ none) :
    (∀ x b, (m.write8 addr v).cells x ≠ some (none, b)) ∧
    (∀ x, m.cells x ≠ none → (m.write8 addr v).cells x ≠ none) := by
  refine ⟨fun x b => ?_, fun x hmx => ?_⟩
  · rw [Mem.write8]; dsimp only
    split
    · next hx =>
      subst hx
      cases h1 : m.cells x with
      | none => exact absurd h1 hm
      | some c =>
        rcases c with ⟨pm, b0⟩
        cases pm with
        | none => exact absurd h1 (hc x b0)
        | some pv => rcases pv with ⟨p, vm⟩; intro h; cases h
    · exact hc x b
  · rw [Mem.write8]; dsimp only
    split
    · cases m.cells x <;> intro h <;> cases h
    · exact hmx

private theorem mem_write8_clean {m : Memory} {addr : BitVec 64} {v : BitVec 8}
    (hc : ∀ x b, m.cells x ≠ some (none, b)) (hm : m.cells addr ≠ none) :
    ∀ x b, (m.write8 addr v).cells x ≠ some (none, b) :=
  (mem_write8_clean_and_mapped v hc hm).1

private theorem mem_write8_mapped {m : Memory} {addr x : BitVec 64} {v : BitVec 8}
    (hm : m.cells x ≠ none) : (m.write8 addr v).cells x ≠ none := by
  rw [Mem.write8]; dsimp only
  split
  · cases m.cells x <;> intro h <;> cases h
  · exact hm

private theorem allPerm_mapped_loop {m : Memory} (p : Option Perm → Bool)
    (hp : p none = false) :
    ∀ (n : Nat) (a : BitVec 64), Mem.allPerm m p a n = true →
      ∀ k < n, m.cells (a + BitVec.ofNat 64 k) ≠ none
  | 0, _, _, _, hk => by omega
  | n + 1, a, hall, k, hk => by
    simp only [Mem.allPerm, Bool.and_eq_true] at hall
    cases k with
    | zero =>
      intro hnone
      have h0 : a + BitVec.ofNat 64 0 = a := by simp
      rw [h0] at hnone
      have hp_none : Mem.perm m a = none := by simp [Mem.perm, hnone]
      rw [hp_none, hp] at hall; cases hall.1
    | succ k' =>
      have heq : (a + 1#64) + BitVec.ofNat 64 k' = a + BitVec.ofNat 64 (k' + 1) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_comm]
      rw [← heq]
      exact allPerm_mapped_loop p hp n (a + 1#64) hall.2 k' (by omega)

theorem mapped_of_canWrite {fm : FastMem} {a : BitVec 64} {n : Nat}
    (hcw : fm.canWrite a n = true) {k : Nat} (hk : k < n) :
    fm.cellAt (a + BitVec.ofNat 64 k) ≠ none := by
  have hcm := fmToMemory_agrees fm
  rw [FastMem.canWrite_eq hcm] at hcw
  unfold Mem.canWrite at hcw
  exact allPerm_mapped_loop (fun p => p.w && !p.x) rfl n a hcw k hk

theorem perm_writeSized_eq (fm : FastMem) (sz : MemWidth) (a val : BitVec 64) (x : BitVec 64) :
    (fm.writeSized sz a val).perm x = fm.perm x := by
  have hcm := fmToMemory_agrees fm
  have hag := FastMem.writeSized_agrees hcm sz a val
  rw [FastMem.perm_eq hag x, FastMem.perm_eq hcm x]
  cases sz <;> simp only [Mem.writeSized, Mem.write16, Mem.write32, Mem.write64, perm_write8_eq]

theorem perm_writeSimdSized_eq (fm : FastMem) (sz : SimdMemSize) (a : BitVec 64) (val : BitVec 128)
    (x : BitVec 64) : (fm.writeSimdSized sz a val).perm x = fm.perm x := by
  have hcm := fmToMemory_agrees fm
  have hag := FastMem.writeSimdSized_agrees hcm sz a val
  rw [FastMem.perm_eq hag x, FastMem.perm_eq hcm x]
  cases sz <;> simp only [Mem.writeSimdSized, Mem.write16, Mem.write32, Mem.write64, Mem.write128,
    perm_write8_eq]

theorem cellsHavePerm_writeSized {fm : FastMem} (hclean : CellsHavePerm fm)
    {sz : MemWidth} {a : BitVec 64} (hcw : fm.canWrite a sz.bytes = true) (val : BitVec 64) :
    CellsHavePerm (fm.writeSized sz a val) := by
  have hcm := fmToMemory_agrees fm
  have hag := FastMem.writeSized_agrees hcm sz a val
  have hm : ∀ k < sz.bytes, (fmToMemory fm).cells (a + BitVec.ofNat 64 k) ≠ none :=
    fun k hk => mapped_of_canWrite hcw hk
  have hc0 : ∀ x b, (fmToMemory fm).cells x ≠ some (none, b) := hclean
  intro x b; rw [hag x]
  cases sz with
  | B8 =>
    exact mem_write8_clean hc0 (by simpa using hm 0 (by decide)) x b
  | H16 =>
    dsimp only [Mem.writeSized, Mem.write16]
    exact mem_write8_clean
      (mem_write8_clean hc0 (hm 0 (by decide)))
      (mem_write8_mapped (hm 1 (by decide))) x b
  | W32 =>
    dsimp only [Mem.writeSized, Mem.write32]
    exact mem_write8_clean
      (mem_write8_clean
        (mem_write8_clean
          (mem_write8_clean hc0 (hm 0 (by decide)))
          (mem_write8_mapped (hm 1 (by decide))))
        (mem_write8_mapped (mem_write8_mapped (hm 2 (by decide)))))
      (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (hm 3 (by decide))))) x b
  | X64 =>
    dsimp only [Mem.writeSized, Mem.write64]
    refine mem_write8_clean (mem_write8_clean (mem_write8_clean (mem_write8_clean
      (mem_write8_clean (mem_write8_clean (mem_write8_clean
        (mem_write8_clean hc0 (hm 0 (by decide)))
        (mem_write8_mapped (hm 1 (by decide))))
        (mem_write8_mapped (mem_write8_mapped (hm 2 (by decide)))))
        (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (hm 3 (by decide))))))
        (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (hm 4 (by decide)))))))
        (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (hm 5 (by decide))))))))
        (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (hm 6 (by decide)))))))))
      (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (mem_write8_mapped (hm 7 (by decide))))))))) x b

theorem cellsHavePerm_writeSimdSized {fm : FastMem} (hclean : CellsHavePerm fm)
    {sz : SimdMemSize} {a : BitVec 64} (hcw : fm.canWrite a sz.bytes = true) (val : BitVec 128) :
    CellsHavePerm (fm.writeSimdSized sz a val) := by
  have hcm := fmToMemory_agrees fm
  have hag := FastMem.writeSimdSized_agrees hcm sz a val
  cases sz with
  | B8 =>
    have h1 := cellsHavePerm_writeSized hclean (sz := .B8) hcw (val.truncate 64)
    have h1a := FastMem.writeSized_agrees hcm .B8 a (val.truncate 64)
    intro x b; rw [hag x]; simpa [Mem.writeSimdSized, Mem.writeSized, h1a x] using h1 x b
  | H16 =>
    have h1 := cellsHavePerm_writeSized hclean (sz := .H16) hcw (val.truncate 64)
    have h1a := FastMem.writeSized_agrees hcm .H16 a (val.truncate 64)
    intro x b; rw [hag x]; simpa [Mem.writeSimdSized, Mem.writeSized, h1a x] using h1 x b
  | S32 =>
    have h1 := cellsHavePerm_writeSized hclean (sz := .W32) hcw (val.truncate 64)
    have h1a := FastMem.writeSized_agrees hcm .W32 a (val.truncate 64)
    intro x b; rw [hag x]; simpa [Mem.writeSimdSized, Mem.writeSized, h1a x] using h1 x b
  | D64 =>
    have h1 := cellsHavePerm_writeSized hclean (sz := .X64) hcw (val.truncate 64)
    have h1a := FastMem.writeSized_agrees hcm .X64 a (val.truncate 64)
    intro x b; rw [hag x]; simpa [Mem.writeSimdSized, Mem.writeSized, h1a x] using h1 x b
  | Q128 =>
    have hcw1 : fm.canWrite a 8 = true := by simpa using canWrite_subrange hcw (k := 0) (m := 8) (by decide)
    have hcw2 : fm.canWrite (a + 8#64) 8 = true := by simpa using canWrite_subrange hcw (k := 8) (m := 8) (by decide)
    let lo := BitVec.extractLsb' 0 64 val; let hi := BitVec.extractLsb' 64 64 val
    have hc1 := cellsHavePerm_writeSized hclean (sz := .X64) hcw1 lo
    have hcw2' : (fm.writeSized .X64 a lo).canWrite (a + 8#64) 8 = true := by
      rw [canWrite_step_of_perm (perm_writeSized_eq fm .X64 a lo)]; exact hcw2
    have hc2 := cellsHavePerm_writeSized hc1 (sz := .X64) hcw2' hi
    have ha1 := FastMem.writeSized_agrees hcm .X64 a lo
    have ha2 := FastMem.writeSized_agrees ha1 .X64 (a + 8#64) hi
    intro x b; rw [hag x]; simpa [Mem.writeSimdSized, Mem.write128, Mem.writeSized, ha2 x] using hc2 x b

theorem cellsHavePerm_fastSimdStoreRegs (sz : SimdMemSize) (rd : BitVec 5 → BitVec 128) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) {fm : FastMem},
      CellsHavePerm fm → fm.canWrite ea (k * sz.bytes) = true →
      CellsHavePerm (fastSimdStoreRegs sz rd k vt ea fm)
  | 0, _, _, _, hclean, _ => hclean
  | k + 1, vt, ea, fm, hclean, hcw => by
    have hmul : (k + 1) * sz.bytes = sz.bytes + k * sz.bytes := by rw [Nat.succ_mul, Nat.add_comm]
    have hcw1 : fm.canWrite ea sz.bytes = true := by
      simpa using canWrite_subrange hcw (k := 0) (m := sz.bytes) (by omega)
    have hcw2 : fm.canWrite (ea + BitVec.ofNat 64 sz.bytes) (k * sz.bytes) = true :=
      canWrite_subrange hcw (k := sz.bytes) (m := k * sz.bytes) (by omega)
    have hc1 := cellsHavePerm_writeSimdSized hclean hcw1 (rd vt)
    have hcw2' : (fm.writeSimdSized sz ea (rd vt)).canWrite (ea + BitVec.ofNat 64 sz.bytes) (k * sz.bytes) = true := by
      rw [canWrite_step_of_perm (perm_writeSimdSized_eq fm sz ea (rd vt))]; exact hcw2
    exact cellsHavePerm_fastSimdStoreRegs sz rd k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) hc1 hcw2'

/-! ## `RelocState` Register & Writeback Helpers -/

theorem setMem_mem (fs : FastState) (fm : FastMem) : (fs.setMem fm).mem = fm := by
  cases fs; cases fm; rfl

theorem relocAdvancePC_preserves_inv {st : RelocState}
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm) :
    CellsHavePerm (relocAdvancePC st).fs.mem ∧ TagsBounded (relocAdvancePC st).rm := by
  rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
  dsimp only [relocAdvancePC, FastState.advancePC, FastState.setPC]
  split <;> exact ⟨hclean, htb⟩

theorem relocWriteReg64_preserves_inv {st st' : RelocState} {r : Reg} {val : BitVec 64} {t : RegTag}
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (ht : RegTagBounded st.rm.regions.length t)
    (hw : relocWriteReg64 st r val t = some st') :
    CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧ st'.rm.regions = st.rm.regions := by
  have hmem : (st.fs.writeReg64 r val).mem = st.fs.mem := by
    rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
    cases r with
    | xzr => rfl
    | sp => dsimp only [FastState.writeReg64]; split <;> rfl
    | gpr idx =>
      dsimp only [FastState.writeReg64]; split
      · rfl
      · cases rg.writeGpr idx val; rfl
  cases r with
  | sp =>
    cases t with
    | concrete => injection hw with hw; subst hw; exact ⟨hmem ▸ hclean, htb, rfl⟩
    | ptr _ _ | bytes _ _ _ _ _ _ _ _ => nomatch hw
  | xzr =>
    injection hw with hw; subst hw
    exact ⟨hmem ▸ hclean, tagsBounded_setGprTag htb .xzr ht, rfl⟩
  | gpr idx =>
    injection hw with hw; subst hw
    have hreg : (setGprTag st.rm (.gpr idx) t).regions = st.rm.regions := by
      unfold setGprTag; dsimp only; split
      · rfl
      · cases t <;> (try cases btGet 5 st.rm.gprTags idx.toNat) <;>
          (try (rename_i x; cases x)) <;> simp
    exact ⟨hmem ▸ hclean, tagsBounded_setGprTag htb (.gpr idx) ht, hreg⟩

theorem relocWriteReg_preserves_inv {st st' : RelocState} {w : Width} {r : Reg}
    {val : BitVec 64} {t : RegTag}
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (ht : RegTagBounded st.rm.regions.length t)
    (hw : relocWriteReg st w r val t = some st') :
    CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧ st'.rm.regions = st.rm.regions := by
  cases w with
  | W64 => exact relocWriteReg64_preserves_inv hclean htb ht hw
  | W32 => exact relocWriteReg64_preserves_inv hclean htb (regTagBounded_trunc32 ht) hw

theorem relocWriteVReg128_preserves_inv {st : RelocState} (idx : BitVec 5) (val : BitVec 128)
    {t : VRegTag} (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (ht : VRegTagBounded st.rm.regions.length t) :
    CellsHavePerm (relocWriteVReg128 st idx val t).fs.mem ∧
    TagsBounded (relocWriteVReg128 st idx val t).rm ∧
    (relocWriteVReg128 st idx val t).rm.regions = st.rm.regions := by
  have hmem : (st.fs.writeVReg128 idx val).mem = st.fs.mem := by
    rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, sst, sg⟩, rm⟩
    rfl
  have hreg : (setVRegTag st.rm idx t).regions = st.rm.regions := by
    unfold setVRegTag
    cases t <;> (try cases btGet 5 st.rm.vregTags idx.toNat) <;>
      (try (rename_i x; cases x)) <;> simp
  exact ⟨hmem ▸ hclean, tagsBounded_setVRegTag htb idx ht, hreg⟩

theorem relocRegPtr_lt_regions {st : RelocState} (htb : TagsBounded st.rm) {rn : Reg}
    {ea : BitVec 64} {r : Nat} {off : BitVec 64}
    (h : relocRegPtr st rn = some (ea, some (r, off))) :
    r < st.rm.regions.length := by
  unfold relocRegPtr at h; dsimp only at h
  cases ht : getGprTag st.rm rn with
  | concrete => rw [ht] at h; nomatch h
  | ptr _ _ | bytes _ _ _ _ _ _ _ _ =>
    rw [ht] at h; dsimp only at h
    cases hp : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 rn) (getGprTag st.rm rn) with
    | none => rw [ht] at hp; rw [hp] at h; nomatch h
    | some ro =>
      rcases ro with ⟨r', off'⟩
      rw [ht] at hp; rw [hp] at h
      injection h with h1; injection h1 with _ h2; injection h2 with h3; injection h3 with hr _
      subst hr
      have hb := regTagBounded_getGprTag htb rn
      rw [ht] at hb
      exact asWholePtr_lt_regions hb hp

theorem relocEvalAddrMode_wb_bounded {st : RelocState} (htb : TagsBounded st.rm) {addr : AddrMode}
    {ea : BitVec 64} {bp : Option (Nat × BitVec 64)} {wb : Option (Reg × BitVec 64 × RegTag)}
    (h : relocEvalAddrMode st addr = some (ea, bp, wb)) :
    match wb with
    | none => True
    | some (_, _, t) => RegTagBounded st.rm.regions.length t := by
  cases addr with
  | Offset base off | UnscaledOffset base off =>
    unfold relocEvalAddrMode at h; dsimp only at h
    cases hr : relocRegPtr st base with
    | none => rw [hr] at h; nomatch h
    | some p =>
      rcases p with ⟨bv, _ | ⟨r, bo⟩⟩ <;>
        (rw [hr] at h; simp only [withForcedBV_eq, Option.some.injEq] at h
         rcases Prod.mk.inj h with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨_, hwb⟩; subst hwb; trivial)
  | PreIndex base off | PostIndex base off =>
    unfold relocEvalAddrMode at h; dsimp only at h
    cases hr : relocRegPtr st base with
    | none => rw [hr] at h; nomatch h
    | some p =>
      rcases p with ⟨bv, _ | ⟨r, bo⟩⟩
      · rw [hr] at h; simp only [withForcedBV_eq, Option.some.injEq] at h
        rcases Prod.mk.inj h with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨_, hwb⟩; subst hwb
        exact regTagBounded_concrete _
      · rw [hr] at h; simp only [withForcedBV_eq, Option.some.injEq] at h
        rcases Prod.mk.inj h with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨_, hwb⟩; subst hwb
        exact regTagBounded_ptr (relocRegPtr_lt_regions htb hr) _
  | RegOffset base index ext amount =>
    unfold relocEvalAddrMode at h; simp only [withForcedBV_eq] at h
    cases hidx : getGprTag st.rm index with
    | concrete =>
      rw [hidx] at h; dsimp only at h
      cases hr : relocRegPtr st base with
      | none => rw [hr] at h; nomatch h
      | some p =>
        rcases p with ⟨bv, _ | ⟨r, bo⟩⟩
        · rw [hr] at h; simp only [Option.some.injEq] at h
          rcases Prod.mk.inj h with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨_, hwb⟩; subst hwb; trivial
        · rw [hr] at h; simp only [Option.some.injEq] at h
          rcases Prod.mk.inj h with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨_, hwb⟩; subst hwb; trivial
    | ptr _ _ | bytes _ _ _ _ _ _ _ _ =>
      rw [hidx] at h; dsimp only at h
      split at h
      · cases hr : relocRegPtr st index with
        | none => rw [hr] at h; nomatch h
        | some p =>
          rcases p with ⟨bv, _ | ⟨r, bo⟩⟩
          · rw [hr] at h; nomatch h
          · rw [hr] at h; simp only [Option.some.injEq] at h
            rcases Prod.mk.inj h with ⟨_, h2⟩; rcases Prod.mk.inj h2 with ⟨_, hwb⟩; subst hwb; trivial
      · nomatch h

theorem relocApplyWriteback_preserves_inv {st st' : RelocState}
    {wb : Option (Reg × BitVec 64 × RegTag)}
    (hclean : CellsHavePerm st.fs.mem) (htb : TagsBounded st.rm)
    (hwb : match wb with | none => True | some (_, _, t) => RegTagBounded st.rm.regions.length t)
    (happ : relocApplyWriteback st wb = some st') :
    CellsHavePerm st'.fs.mem ∧ TagsBounded st'.rm ∧ st'.rm.regions = st.rm.regions := by
  cases wb with
  | none => injection happ with happ; subst happ; exact ⟨hclean, htb, rfl⟩
  | some p =>
    rcases p with ⟨base, newBase, wbTag⟩
    exact relocWriteReg64_preserves_inv hclean htb hwb happ

end

end BugInjection.Proofs.Spec.CliExec.Reloc.InvariantsBase
