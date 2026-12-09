/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMemCore
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.FastSyscalls
public import BugInjection.Proofs.Spec.CliExec.Reloc.Types

/-!
# Shared Memory, Tag, and Range Lemmas for Relocatable Syscalls (`Reloc.EvalSyscallAux`)

Defines the zero-runtime-cost `CellsHavePerm` and `TagsBounded` invariants alongside canonical
memory views, `memTags` clearing/checking specifications, `RelocAgrees` register/state updaters,
and base/range permission and read helpers.
-/

namespace BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux

public section

set_option autoImplicit false

open Arm64 (
  ExecStatus Mem Memory PAGE_SIZE Perm Reg SigAltStack State TraceEvent USER_VA_LIMIT untaggedAddr
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  Cell FastRegs btGet btGet_btSet_ne btGet_btSet_same btGet_empty withForcedBV_eq
  withForcedBinTree_eq withForcedExecStatus_eq withForcedListSpine_eq withForcedNat_eq
)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (FastFs withForcedFastFs_eq)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.FastSyscalls (fastSetBrk fastSetPhysMemAvail)
open BugInjection.Proofs.Spec.CliExec.Reloc.Types (
  BASE_VA_LIMIT ByteTag CellAgrees EnvValid InRealRegion MemTags RegTag RegionInfo RelocAgrees
  RelocMeta RelocState VRegTag allConcreteMemTags asWholePtr_sound clearMemTagLine64
  clearMemTagLines clearMemTagsLoop getGprTag getMemByteTag getMemByteTag_setMemByteTag_ne
  getMemByteTag_setMemByteTag_same getVRegTag regTag_agrees_concrete_iff setGprTag
  setGprTag_getGprTag_ne setGprTag_getGprTag_same
)

/-! ## Canonical `Memory` View, `CellsHavePerm`, and `TagsBounded` -/

/-- Canonical `Arm64.Memory` view of a `FastMem`. -/
@[expose] def fmToMemory (fm : FastMem) : Memory := ⟨fm.cellAt⟩

theorem fmToMemory_agrees (fm : FastMem) : fm.Agrees (fmToMemory fm) := fun _ => rfl

/-- No cell in `fm` has `perm = none` (`some (none, b)`). Holds at initialization and is preserved
by every `FastMem` memory operation (`writeBytes`, `mapZero`, `unmapNonFrozen`, `setPermNonFrozen`). -/
@[expose] def CellsHavePerm (fm : FastMem) : Prop :=
  ∀ (a : BitVec 64) (b : BitVec 8), fm.cellAt a ≠ some (none, b)

theorem cellAt_eq_none_of_perm_none {fm : FastMem} (hclean : CellsHavePerm fm) {a : BitVec 64}
    (hp : (fmToMemory fm).perm a = none) : fm.cellAt a = none := by
  cases hc : fm.cellAt a with
  | none => rfl
  | some c =>
    rcases c with ⟨pm, b⟩
    cases pm with
    | none => exact absurd hc (hclean a b)
    | some _ => simp [Mem.perm, fmToMemory, hc] at hp

/-- Every region index referenced in a `ByteTag` is `< bound`. -/
@[expose] def ByteTagBounded (bound : Nat) : ByteTag → Prop
  | .concrete => True
  | .ptrByte r _ _ => r < bound
  | .masked _ => True

/-- Every region index referenced in a `RegTag` is `< bound`. -/
@[expose] def RegTagBounded (bound : Nat) (rt : RegTag) : Prop :=
  ∀ j : Nat, j < 8 → ByteTagBounded bound (rt.getByte j)

/-- Every region index referenced in a `VRegTag` is `< bound`. -/
@[expose] def VRegTagBounded (bound : Nat) (vt : VRegTag) : Prop :=
  RegTagBounded bound vt.lo ∧ RegTagBounded bound vt.hi

/-- Zero-runtime-cost invariant: every pointer tag in `rm` refers only to region indices
`< rm.regions.length`. -/
structure TagsBounded (rm : RelocMeta) : Prop where
  gpr : ∀ idx : BitVec 5, idx ≠ 31#5 → RegTagBounded rm.regions.length (getGprTag rm (.gpr idx))
  vreg : ∀ idx : BitVec 5, VRegTagBounded rm.regions.length (getVRegTag rm idx)
  mem : ∀ a : BitVec 64, ByteTagBounded rm.regions.length (getMemByteTag rm.memTags a)

theorem byteTagBounded_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {t : ByteTag}
    (h : ByteTagBounded b1 t) : ByteTagBounded b2 t := by
  cases t with | concrete | masked _ => trivial | ptrByte _ _ _ => exact Nat.lt_of_lt_of_le h hle

theorem regTagBounded_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {t : RegTag}
    (h : RegTagBounded b1 t) : RegTagBounded b2 t :=
  fun j hj => byteTagBounded_mono hle (h j hj)

theorem vregTagBounded_mono {b1 b2 : Nat} (hle : b1 ≤ b2) {t : VRegTag}
    (h : VRegTagBounded b1 t) : VRegTagBounded b2 t :=
  ⟨regTagBounded_mono hle h.1, regTagBounded_mono hle h.2⟩

theorem regTagBounded_concrete (bound : Nat) : RegTagBounded bound .concrete := fun _ _ => trivial

theorem regTagBounded_ptr {bound r : Nat} (hr : r < bound) (off : BitVec 64) :
    RegTagBounded bound (.ptr r off) := fun j hj => by simp [RegTag.getByte, hj, ByteTagBounded]; exact hr

theorem byteTag_agrees_upd_env {env : Nat → BitVec 64} {r : Nat} {newBase : BitVec 64}
    {canon real : BitVec 8} {t : ByteTag}
    (hb : ByteTagBounded r t) (hag : ByteTag.Agrees env canon real t) :
    ByteTag.Agrees (fun i => if i = r then newBase else env i) canon real t := by
  cases t with
  | concrete | masked _ => exact hag
  | ptrByte r' _ _ => simpa [ByteTag.Agrees, Nat.ne_of_lt hb] using hag

theorem regTag_agrees_upd_env {env : Nat → BitVec 64} {r : Nat} {newBase : BitVec 64}
    {canon real : BitVec 64} {t : RegTag}
    (hb : RegTagBounded r t) (hag : RegTag.Agrees env canon real t) :
    RegTag.Agrees (fun i => if i = r then newBase else env i) canon real t :=
  fun j hj => byteTag_agrees_upd_env (hb j hj) (hag j hj)

theorem vregTag_agrees_upd_env {env : Nat → BitVec 64} {r : Nat} {newBase : BitVec 64}
    {canon real : BitVec 128} {t : VRegTag}
    (hb : VRegTagBounded r t) (hag : VRegTag.Agrees env canon real t) :
    VRegTag.Agrees (fun i => if i = r then newBase else env i) canon real t :=
  ⟨regTag_agrees_upd_env hb.1 hag.1, regTag_agrees_upd_env hb.2 hag.2⟩

theorem cellAgrees_upd_env {env : Nat → BitVec 64} {r : Nat} {newBase : BitVec 64}
    {c1 c2 : Option Cell} {t : ByteTag}
    (hb : ByteTagBounded r t) (hag : CellAgrees env c1 c2 t) :
    CellAgrees (fun i => if i = r then newBase else env i) c1 c2 t := by
  cases c1 with
  | none => cases c2 <;> exact hag
  | some _ =>
    cases c2 with
    | none => exact hag
    | some _ => exact ⟨hag.1, byteTag_agrees_upd_env hb hag.2⟩

/-! ## Bitvector Arithmetic & `memTags` Lemmas -/

theorem bv64_add_ofNat_assoc (a : BitVec 64) (i j : Nat) :
    (a + BitVec.ofNat 64 i) + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (i + j) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]

theorem bv64_toNat_add_ofNat {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem bv64_add_sub_cancel {base a : BitVec 64} (hlo : base.toNat ≤ a.toNat) :
    base + BitVec.ofNat 64 (a.toNat - base.toNat) = a := by
  have h1 := a.isLt; have h2 := base.isLt
  apply BitVec.eq_of_toNat_eq
  rw [bv64_toNat_add_ofNat (by omega)]; omega

theorem bv64_sub_toNat_lt_iff {a base : BitVec 64} {len : Nat}
    (hwrap : base.toNat + len ≤ 2 ^ 64) :
    (a - base).toNat < len ↔ base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + len := by
  have h1 := a.isLt; have h2 := base.isLt
  rw [BitVec.toNat_sub]; constructor <;> intro h <;> omega

theorem untaggedAddr_of_lt_2_48 {a : BitVec 64} (hlt : a.toNat < 2 ^ 48) :
    untaggedAddr a = a := by
  unfold untaggedAddr
  have h55 : a.getLsbD 55 = false := by
    change a.toNat.testBit 55 = false
    exact Nat.testBit_lt_two_pow (by omega)
  simp only [h55, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (0x00ffffffffffffff#64).toNat = 2 ^ 56 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem advancePC_pc_beq_false {fs0 fs : FastState} (hpc : fs0.pc = fs.pc) :
    (fs0.advancePC.pc == fs.pc) = false := by
  apply beq_false_of_ne
  have h1 : fs0.advancePC.pc = fs.pc + 4#64 := by
    rcases fs0 with ⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, st0, sg⟩
    dsimp only at hpc; subst hpc
    simp only [FastState.advancePC, FastState.setPC]
    split
    · next h0 =>
      apply BitVec.eq_of_toNat_eq; simp [h0]
    · next k hk =>
      apply BitVec.eq_of_toNat_eq
      have hlt : k + 1 < 2 ^ 64 := by have := (fs.pc + 4#64).isLt; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, hk]
  rw [h1]; intro heq
  have h2 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_add, show (4#64 : BitVec 64).toNat = 4 from rfl] at h2
  have hlt := fs.pc.isLt
  omega

theorem getMemByteTag_clearMemTagLine64 (mt : MemTags) (lineIdx : Nat)
    (hli : lineIdx < 2 ^ 58) (a : BitVec 64) :
    getMemByteTag (clearMemTagLine64 mt lineIdx) a =
      if a.toNat / 64 = lineIdx then .concrete else getMemByteTag mt a := by
  have ha : a.toNat / 64 < 2 ^ 58 := by have := a.isLt; omega
  unfold clearMemTagLine64 getMemByteTag
  by_cases heq : a.toNat / 64 = lineIdx
  · simp only [heq, ↓reduceIte]
    cases hget : btGet 58 mt lineIdx with
    | none => simp [hget]
    | some _ => simp [withForcedBinTree_eq, btGet_btSet_same 58 _ mt _ hli, btGet_empty]
  · simp only [heq, ↓reduceIte]
    cases hget : btGet 58 mt lineIdx with
    | none => rfl
    | some _ =>
      simp only [withForcedBinTree_eq, btGet_btSet_ne 58 lineIdx (a.toNat / 64) mt _ hli ha (Ne.symm heq)]

theorem getMemByteTag_clearMemTagLines (mt : MemTags) (startLine count : Nat)
    (hlim : startLine + count ≤ 2 ^ 58) (a : BitVec 64) :
    getMemByteTag (clearMemTagLines mt startLine count) a =
      if startLine ≤ a.toNat / 64 ∧ a.toNat / 64 < startLine + count then .concrete
      else getMemByteTag mt a := by
  induction count generalizing mt startLine with
  | zero =>
    simp only [clearMemTagLines, Nat.add_zero]
    split
    · omega
    · rfl
  | succ n ih =>
    unfold clearMemTagLines
    rw [ih _ (startLine + 1) (by omega), getMemByteTag_clearMemTagLine64 mt startLine (by omega) a]
    by_cases h1 : startLine + 1 ≤ a.toNat / 64 ∧ a.toNat / 64 < startLine + 1 + n
    · have h2 : startLine ≤ a.toNat / 64 ∧ a.toNat / 64 < startLine + (n + 1) := by omega
      simp [h1, h2]
    · by_cases h2 : a.toNat / 64 = startLine
      · have h3 : startLine ≤ a.toNat / 64 ∧ a.toNat / 64 < startLine + (n + 1) := by omega
        simp [h2]
      · have h3 : ¬ (startLine ≤ a.toNat / 64 ∧ a.toNat / 64 < startLine + (n + 1)) := by omega
        simp [h1, h2, h3]

theorem getMemByteTag_clearMemTagsLoop (mt : MemTags) (ea : BitVec 64) (n : Nat)
    (hwrap : ea.toNat + n ≤ 2 ^ 64) (a : BitVec 64) :
    getMemByteTag (clearMemTagsLoop mt ea n) a =
      if ea.toNat ≤ a.toNat ∧ a.toNat < ea.toNat + n then .concrete
      else getMemByteTag mt a := by
  induction n generalizing mt ea with
  | zero =>
    simp only [clearMemTagsLoop, Nat.add_zero]
    split
    · omega
    · rfl
  | succ k ih =>
    unfold clearMemTagsLoop
    cases k with
    | zero =>
      simp only [clearMemTagsLoop]
      by_cases heq : a = ea
      · subst heq
        have h2 : a.toNat ≤ a.toNat ∧ a.toNat < a.toNat + 1 := by omega
        simp [h2, getMemByteTag_setMemByteTag_same]
      · have hne : a.toNat ≠ ea.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        have h2 : ¬ (ea.toNat ≤ a.toNat ∧ a.toNat < ea.toNat + 1) := by omega
        simp [h2, getMemByteTag_setMemByteTag_ne mt (Ne.symm heq)]
    | succ k' =>
      have hea1 : (ea + 1#64).toNat = ea.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
      rw [ih _ (ea + 1#64) (by omega)]
      by_cases h1 : ea.toNat + 1 ≤ a.toNat ∧ a.toNat < ea.toNat + 1 + (k' + 1)
      · have h2 : ea.toNat ≤ a.toNat ∧ a.toNat < ea.toNat + (k' + 1 + 1) := by omega
        simp [hea1, h1, h2]
      · by_cases heq : a = ea
        · subst heq
          have h2 : a.toNat ≤ a.toNat ∧ a.toNat < a.toNat + (k' + 1 + 1) := by omega
          simp [hea1, h1, h2, getMemByteTag_setMemByteTag_same]
        · have hne : a.toNat ≠ ea.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          have h2 : ¬ (ea.toNat ≤ a.toNat ∧ a.toNat < ea.toNat + (k' + 1 + 1)) := by omega
          simp [hea1, h1, h2, getMemByteTag_setMemByteTag_ne mt (Ne.symm heq)]

theorem allConcreteMemTags_spec {mt : MemTags} {ea : BitVec 64} {n : Nat}
    (h : allConcreteMemTags mt ea n = true) :
    ∀ k < n, getMemByteTag mt (ea + BitVec.ofNat 64 k) = .concrete := by
  induction n generalizing ea with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [allConcreteMemTags, Bool.and_eq_true, beq_iff_eq] at h
    intro k hk
    cases k with
    | zero => simpa using h.1
    | succ j =>
      have hstep := ih h.2 j (Nat.lt_of_succ_lt_succ hk)
      have heq : (ea + 1#64) + BitVec.ofNat 64 j = ea + BitVec.ofNat 64 (j + 1) := by
        simpa [Nat.add_comm] using bv64_add_ofNat_assoc ea 1 j
      rwa [heq] at hstep

theorem tagsBounded_setGprTag {rm : RelocMeta} (htb : TagsBounded rm) (r : Reg) {t : RegTag}
    (ht : RegTagBounded rm.regions.length t) :
    TagsBounded (setGprTag rm r t) := by
  have hrm_f : (setGprTag rm r t).regions = rm.regions ∧
      (setGprTag rm r t).memTags = rm.memTags ∧
      (setGprTag rm r t).vregTags = rm.vregTags := by
    cases r with
    | sp | xzr => exact ⟨rfl, rfl, rfl⟩
    | gpr idx =>
      unfold setGprTag; dsimp only; split
      · exact ⟨rfl, rfl, rfl⟩
      · cases t with
        | concrete =>
          cases btGet 5 rm.gprTags idx.toNat with
          | none => exact ⟨rfl, rfl, rfl⟩
          | some x => cases x <;> simp
        | ptr _ _ | bytes _ _ _ _ _ _ _ _ => simp
  refine {
    gpr := fun idx h31 => by
      rw [hrm_f.1]
      by_cases heq : r = .gpr idx
      · subst heq
        simpa [setGprTag_getGprTag_same, beq_false_of_ne h31] using ht
      · rw [setGprTag_getGprTag_ne rm heq t]
        exact htb.gpr idx h31
    vreg := fun idx => by rw [hrm_f.1, getVRegTag, hrm_f.2.2]; exact htb.vreg idx
    mem := fun a => by rw [hrm_f.1, hrm_f.2.1]; exact htb.mem a
  }

theorem tagsBounded_clearMemTagLines {rm : RelocMeta} (htb : TagsBounded rm)
    {startLine count : Nat} (hlim : startLine + count ≤ 2 ^ 58) :
    TagsBounded { rm with memTags := clearMemTagLines rm.memTags startLine count } :=
  { gpr := htb.gpr, vreg := htb.vreg
    mem := fun a => by
      rw [getMemByteTag_clearMemTagLines _ _ _ hlim]
      split
      · trivial
      · exact htb.mem a }

theorem tagsBounded_clearMemTagsLoop {rm : RelocMeta} (htb : TagsBounded rm)
    {ea : BitVec 64} {n : Nat} (hwrap : ea.toNat + n ≤ 2 ^ 64) :
    TagsBounded { rm with memTags := clearMemTagsLoop rm.memTags ea n } :=
  { gpr := htb.gpr, vreg := htb.vreg
    mem := fun a => by
      rw [getMemByteTag_clearMemTagsLoop _ _ _ hwrap]
      split
      · trivial
      · exact htb.mem a }

/-! ## `RelocAgrees` Register & State Update Helpers -/

theorem readReg64_concrete {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {r : Reg} (hc : getGprTag st.rm r = .concrete) :
    s.readReg64 r = st.fs.readReg64 r := by
  cases r with
  | sp => exact hag.sp.symm
  | xzr => rfl
  | gpr idx =>
    simp only [FastState.readReg64, Arm64.CpuState.readReg64]
    by_cases h31 : (idx == 31#5) = true
    · simp [h31]
    · have hreg := hag.gprAgrees idx (fun h => h31 (beq_iff_eq.mpr h))
      rw [hc] at hreg
      have heq := regTag_agrees_concrete_iff.mp hreg
      simp only [Arm64.CpuState.readReg64, h31, Bool.false_eq_true, ↓reduceIte] at heq ⊢
      exact heq

theorem readReg32_concrete {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {r : Reg} (hc : getGprTag st.rm r = .concrete) :
    s.readReg32 r = st.fs.readReg32 r := by
  simp only [FastState.readReg32, Arm64.CpuState.readReg32, readReg64_concrete hag hc]

theorem readReg64_asWholePtr {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {r : Reg} {regIdx : Nat} {off : BitVec 64}
    (hptr : RegTag.asWholePtr st.rm.regions (st.fs.readReg64 r) (getGprTag st.rm r) =
      some (regIdx, off)) :
    s.readReg64 r = env regIdx + off := by
  cases r with
  | sp | xzr => simp [getGprTag, RegTag.asWholePtr] at hptr
  | gpr idx =>
    by_cases h31 : (idx == 31#5) = true
    · simp [getGprTag, h31, RegTag.asWholePtr] at hptr
    · have hread : st.fs.readReg64 (.gpr idx) = st.fs.regs.readGpr idx := by
        simp [FastState.readReg64, h31]
      rw [hread] at hptr
      exact asWholePtr_sound hag.envValid (hag.gprAgrees idx (fun h => h31 (beq_iff_eq.mpr h))) hptr

theorem relocAgrees_advancePC {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) :
    RelocAgrees { st with fs := st.fs.advancePC } env s.advancePC := by
  rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, st0, sg⟩, rm⟩
  have hpc_eq : pc = s.pc := hag.pc
  dsimp only [FastState.advancePC, FastState.setPC]
  split
  · next h0 =>
    have hpc' : 0#64 = s.advancePC.pc := by
      apply BitVec.eq_of_toNat_eq; simp [Arm64.CpuState.advancePC, ← hpc_eq, h0]
    exact { hag with pc := hpc' }
  · next k hk =>
    have hpc' : BitVec.ofNat 64 (Nat.succ k) = s.advancePC.pc := by
      apply BitVec.eq_of_toNat_eq
      have hlt : Nat.succ k < 2 ^ 64 := by have := (pc + 4#64).isLt; omega
      change (BitVec.ofNat 64 (Nat.succ k)).toNat = (s.pc + 4#64).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, ← hpc_eq, hk]
    exact { hag with pc := hpc' }

theorem relocAgrees_writeX0_tag {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {canon real : BitVec 64} {t : RegTag}
    (ht : RegTag.Agrees env canon real t) :
    RelocAgrees
      { fs := st.fs.writeReg64 Reg.x0 canon, rm := setGprTag st.rm Reg.x0 t }
      env (s.writeReg64 Reg.x0 real) := by
  rcases st with ⟨⟨rg, sp, pc, ps, m, tp, fp, bs, bk, ph, ffs, ex, tr, st0, sg⟩, rm⟩
  have hreg_x0 : (rg.writeGpr 0#5 canon).readGpr 0#5 = canon := by
    simp [FastRegs.writeGpr, FastRegs.readGpr, FastRegs.btSetCleanBV_eq, btGet_btSet_same]
  have hreg_ne : ∀ idx : BitVec 5, idx ≠ 0#5 → (rg.writeGpr 0#5 canon).readGpr idx = rg.readGpr idx := by
    intro idx hne
    have hnat : (0#5 : BitVec 5).toNat ≠ idx.toNat := fun h => hne (BitVec.eq_of_toNat_eq h.symm)
    simp [FastRegs.writeGpr, FastRegs.readGpr, FastRegs.btSetCleanBV_eq,
      btGet_btSet_ne 5 0 idx.toNat rg.gprs _ (by decide) idx.isLt hnat]
  have hrm_f : (setGprTag rm Reg.x0 t).regions = rm.regions ∧
      (setGprTag rm Reg.x0 t).nextCanonBase = rm.nextCanonBase ∧
      (setGprTag rm Reg.x0 t).memTags = rm.memTags ∧
      (setGprTag rm Reg.x0 t).vregTags = rm.vregTags := by
    unfold setGprTag; dsimp only; split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · cases t with
      | concrete =>
        cases btGet 5 rm.gprTags (0#5).toNat with
        | none => exact ⟨rfl, rfl, rfl, rfl⟩
        | some x => cases x <;> simp
      | ptr _ _ | bytes _ _ _ _ _ _ _ _ => simp
  have h31_0 : (0#5 == 31#5) = false := rfl
  simp only [FastState.writeReg64, Reg.x0, h31_0, Bool.false_eq_true, ↓reduceIte]
  refine {
    regionsValid := by rw [hrm_f.1, hrm_f.2.1]; exact hag.regionsValid
    envValid := by rw [hrm_f.1]; exact hag.envValid
    canonValid := by rw [hrm_f.1]; exact hag.canonValid
    memAgrees := {
      live_region := fun r hr hlive off hoff => by
        simp only [hrm_f.1, hrm_f.2.2.1] at hr hlive hoff ⊢
        exact hag.memAgrees.live_region r hr hlive off hoff
      non_region_base := fun a hnr ha => by
        simp only [hrm_f.1, hrm_f.2.2.1] at hnr ⊢
        exact hag.memAgrees.non_region_base a hnr ha
      non_region_upper := fun a hnr ha => by
        simp only [hrm_f.1] at hnr
        exact hag.memAgrees.non_region_upper a hnr ha
    }
    gprAgrees := fun idx h31 => by
      by_cases h0 : idx = 0#5
      · subst h0
        have htag : getGprTag (setGprTag rm (.gpr 0#5) t) (.gpr 0#5) = t := by
          simpa [Reg.x0] using setGprTag_getGprTag_same rm Reg.x0 t
        have hsx0 : (s.writeReg64 (.gpr 0#5) real).readReg64 (.gpr 0#5) = real := by
          simp [Arm64.CpuState.writeReg64, Arm64.CpuState.readReg64, Arm64.RegFile.write, Arm64.RegFile.read]
        change RegTag.Agrees env ((rg.writeGpr 0#5 canon).readGpr 0#5) _ _
        rw [hreg_x0, hsx0, htag]; exact ht
      · have htag := setGprTag_getGprTag_ne rm (fun h => h0 (Reg.gpr.inj h).symm) t
        have hsne : (s.writeReg64 (.gpr 0#5) real).readReg64 (.gpr idx) = s.readReg64 (.gpr idx) := by
          simp [Arm64.CpuState.writeReg64, Arm64.CpuState.readReg64, Arm64.RegFile.write, Arm64.RegFile.read, h0]
        change RegTag.Agrees env ((rg.writeGpr 0#5 canon).readGpr idx) _ _
        rw [hreg_ne idx h0, hsne, htag]; exact hag.gprAgrees idx h31
    vregAgrees := fun idx => by
      change VRegTag.Agrees env ((rg.writeGpr 0#5 canon).readVReg idx) _ _
      have hv : (rg.writeGpr 0#5 canon).readVReg idx = rg.readVReg idx := by
        simp [FastRegs.writeGpr, FastRegs.readVReg, FastRegs.btSetCleanBV_eq]
      rw [hv, getVRegTag, hrm_f.2.2.2]; exact hag.vregAgrees idx
    sp := hag.sp, pc := hag.pc, pstate := hag.pstate, tpidrEl0 := hag.tpidrEl0
    fpsr := hag.fpsr, brkStart := hag.brkStart, brk := hag.brk, physMemAvail := hag.physMemAvail
    fs := hag.fs, exclFails := hag.exclFails, trace := hag.trace, status := hag.status
    sigAltStack := hag.sigAltStack
  }

theorem relocAgrees_writeX0_concrete {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (val : BitVec 64) :
    RelocAgrees
      { fs := st.fs.writeReg64 Reg.x0 val, rm := setGprTag st.rm Reg.x0 .concrete }
      env (s.writeReg64 Reg.x0 val) :=
  relocAgrees_writeX0_tag hag (regTag_agrees_concrete_iff.mpr rfl)

theorem relocAgrees_setStatus {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (status : ExecStatus) :
    RelocAgrees { st with fs := st.fs.setStatus status } env (s.setStatus status) := by
  have h1 : st.fs.setStatus status = { st.fs with status := status } := by
    unfold FastState.setStatus; rw [withForcedExecStatus_eq, FastState.withFields_eq]
  rw [h1]; exact { hag with status := rfl }

theorem relocAgrees_setFs {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {ffs' : FastFs} {sfs' : Arm64.FsState}
    (hfs' : ffs'.Agrees sfs') :
    RelocAgrees { st with fs := st.fs.setFs ffs' } env (s.setFs sfs') := by
  have h1 : st.fs.setFs ffs' = { st.fs with fs := ffs' } := by
    unfold FastState.setFs; rw [withForcedFastFs_eq, FastState.withFields_eq]
  rw [h1]; exact { hag with fs := hfs' }

theorem relocAgrees_appendTrace {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (evs : List TraceEvent) :
    RelocAgrees { st with fs := st.fs.appendTrace evs } env (s.appendTrace evs) := by
  have h1 : st.fs.appendTrace evs = { st.fs with trace := st.fs.trace ++ evs } := by
    unfold FastState.appendTrace; rw [FastState.withFields_eq, withForcedListSpine_eq]
  rw [h1]; exact { hag with trace := congrArg (· ++ evs) hag.trace }

theorem relocAgrees_setBrk {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (newBrk : BitVec 64) :
    RelocAgrees { st with fs := fastSetBrk st.fs newBrk } env (s.setBrk newBrk) := by
  have h1 : fastSetBrk st.fs newBrk = { st.fs with brk := newBrk } := by
    unfold fastSetBrk; rw [withForcedBV_eq, FastState.withFields_eq]
  rw [h1]; exact { hag with brk := rfl }

theorem relocAgrees_setPhysMemAvail {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) {p1 p2 : Nat} (hp : p1 = p2) :
    RelocAgrees { st with fs := fastSetPhysMemAvail st.fs p1 } env (s.setPhysMemAvail p2) := by
  have h1 : fastSetPhysMemAvail st.fs p1 = { st.fs with physMemAvail := p1 } := by
    unfold fastSetPhysMemAvail; rw [withForcedNat_eq, FastState.withFields_eq]
  rw [h1]; exact { hag with physMemAvail := hp }

theorem relocAgrees_setSigAltStack {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (sas : SigAltStack) :
    RelocAgrees { st with fs := { st.fs with sigAltStack := sas } } env (s.setSigAltStack sas) :=
  { hag with sigAltStack := rfl }

theorem relocAgrees_of_empty_mem_upd {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hempty : st.rm.regions = [])
    {fm' : FastMem} {m' : Memory} {mt' : MemTags}
    (hupper_fm : ∀ a : BitVec 64, BASE_VA_LIMIT ≤ a.toNat → fm'.cellAt a = none)
    (hupper_m : ∀ a : BitVec 64, BASE_VA_LIMIT ≤ a.toNat → m'.cells a = none)
    (hbase : ∀ a : BitVec 64, a.toNat < BASE_VA_LIMIT →
      CellAgrees env (fm'.cellAt a) (m'.cells a) (getMemByteTag mt' a)) :
    RelocAgrees
      { fs := st.fs.setMem fm', rm := { st.rm with memTags := mt' } }
      env (s.setMem m') := by
  have hset : st.fs.setMem fm' = { st.fs with mem := fm' } := by cases st.fs; cases fm'; rfl
  rw [hset]
  exact { hag with
    envValid := {
      bounds := fun _ hr => by rw [hempty] at hr; nomatch hr
      live_disjoint := fun _ _ h1 => by rw [hempty] at h1; nomatch h1
      disjoint_base := fun _ hr => by rw [hempty] at hr; nomatch hr
    }
    canonValid := {
      live_mapped_rw := fun _ hr => by rw [hempty] at hr; nomatch hr
      upper_only_live := fun a ha hne => absurd (hupper_fm a ha) hne
    }
    memAgrees := {
      live_region := fun _ hr => by rw [hempty] at hr; nomatch hr
      non_region_base := fun a _ ha => hbase a ha
      non_region_upper := fun a _ ha => hupper_m a ha
    }
  }

/-! ## Memory Disjointness, Permissions, and Range Helpers -/

theorem perm_eq_of_cellAgrees {env : Nat → BitVec 64} {fm : FastMem} {m : Memory}
    {a1 a2 : BitVec 64} {t : ByteTag} (hc : CellAgrees env (fm.cellAt a1) (m.cells a2) t) :
    (fmToMemory fm).perm a1 = m.perm a2 ∧
    (fmToMemory fm).metaReadable a1 = m.metaReadable a2 := by
  unfold Mem.perm Mem.metaReadable fmToMemory
  dsimp only
  cases h1 : fm.cellAt a1 with
  | none =>
    cases h2 : m.cells a2 with
    | none => exact ⟨rfl, rfl⟩
    | some _ => rw [h1, h2] at hc; exact False.elim hc
  | some p1 =>
    cases h2 : m.cells a2 with
    | none => rw [h1, h2] at hc; exact False.elim hc
    | some p2 =>
      rcases p1 with ⟨pm1, b1⟩; rcases p2 with ⟨pm2, b2⟩
      rw [h1, h2] at hc; simp [CellAgrees] at hc
      cases hc.1; cases pm1 <;> exact ⟨rfl, rfl⟩

theorem not_inRealRegion_of_base_mapped {regions : List RegionInfo} {fm : FastMem}
    {env : Nat → BitVec 64} (henv : EnvValid regions fm env)
    {a : BitVec 64} (ha : a.toNat < BASE_VA_LIMIT) (hne : fm.cellAt a ≠ none) :
    ∀ (r : Nat) (hr : r < regions.length), ¬ InRealRegion regions env a r hr := by
  intro r hr ⟨hlive, hlo, hhi⟩
  have heq := bv64_add_sub_cancel hlo
  have hnone := henv.disjoint_base r hr hlive (a.toNat - (env r).toNat) (by omega) (by rw [heq]; exact ha)
  rw [heq] at hnone; exact hne hnone

theorem not_inRealRegion_of_all_dead {regions : List RegionInfo} {env : Nat → BitVec 64}
    (hdead : regions.all (!·.live) = true) (a : BitVec 64) :
    ∀ (r : Nat) (hr : r < regions.length), ¬ InRealRegion regions env a r hr := by
  intro r hr ⟨hlive, _, _⟩
  have hd := List.all_eq_true.mp hdead regions[r] (List.getElem_mem hr)
  simp [hlive] at hd

theorem cellAgrees_of_all_dead {st : RelocState} {env : Nat → BitVec 64} {s : State}
    (hag : RelocAgrees st env s) (hdead : st.rm.regions.all (!·.live) = true) (a : BitVec 64) :
    CellAgrees env (st.fs.mem.cellAt a) (s.mem.cells a) (getMemByteTag st.rm.memTags a) := by
  by_cases ha : a.toNat < BASE_VA_LIMIT
  · exact hag.memAgrees.non_region_base a (not_inRealRegion_of_all_dead hdead a) ha
  · have hge : BASE_VA_LIMIT ≤ a.toNat := Nat.le_of_not_lt ha
    have hsnone := hag.memAgrees.non_region_upper a (not_inRealRegion_of_all_dead hdead a) hge
    have hfmnone : st.fs.mem.cellAt a = none := by
      cases hc : st.fs.mem.cellAt a with
      | none => rfl
      | some c =>
        exfalso
        obtain ⟨r, hr, hlive, _, _⟩ := hag.canonValid.upper_only_live a hge (by simp [hc])
        have hd := List.all_eq_true.mp hdead st.rm.regions[r] (List.getElem_mem hr)
        simp [hlive] at hd
    rw [hfmnone, hsnone]; trivial

end

end BugInjection.Proofs.Spec.CliExec.Reloc.EvalSyscallAux
