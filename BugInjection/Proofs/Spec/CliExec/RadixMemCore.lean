/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMemLine

/-!
# Sparse 64-Bit Radix-Tree Memory

Defines `FastMem`, a closure-free representation of the 64-bit address space as a depth-58
`BinTree` of 64-byte (`Line64`) cache lines with a lazy zero-mapped `Perm.rw` stack fallback on
`[stackBase, stackTop)`. Provides single-byte, little-endian multi-byte, bulk read/write, range
mapping (`mapFresh`, `mapZero`), and range permission operations proved extensionally equal to
`Arm64.Memory`, and re-exports the core primitives from `RadixMemAux` and `RadixMemLine`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMem

open Arm64

export Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (
  withForcedNat withForcedNat_eq
  withForcedBool withForcedBool_eq
  withForcedBV withForcedBV_eq
  withForcedPerm withForcedPerm_eq
  withForcedVmMeta withForcedVmMeta_eq
  withForcedPermOpt withForcedPermOpt_eq
  withForcedPState withForcedPState_eq canonPState canonPState_eq
  Cell withForcedCell withForcedCell_eq
  withForcedExecStatus withForcedExecStatus_eq
  withForcedListSpine withForcedListSpine_eq
  withForcedIvList withForcedIvList_eq
  BinTree withForcedBinTree withForcedBinTree_eq btGet btSet btGet_empty btGet_twig
  btGet_btSet_same' btGet_btSet_same btGet_btSet_ne btGet_btSet_btSet_same_key
  FastRegs withForcedFastRegs withForcedFastRegs_eq
  Line64 btSet6Cell btSet6Cell_eq btSet58Line btSet58Line_eq
  lineByteCanRead lineByteCanWrite lineCanReadAux lineCanWriteAux lineCellWritePerm writeLineByte
  rawCellAt setRawCell div64_lt_2pow58 mod64_lt_2pow6
  rawCellAt_setRawCell_same rawCellAt_setRawCell_ne
  foldSetRawCell flushAndSetCells setCellsAt
  LinesEq linesEq_setRawCell linesEq_foldSetRawCell
  linesEq_flushAndSetCells linesEq_setCellsAt
  rawCellAt_foldSetRawCell_noWrap sub_lt_iff_range
  toNat_sub_succ_base memory_writeBytes_cells_noWrap
  regionToCells regionToCells_length regionToCells_getElem
  loadRegionFast linesEq_loadRegionFast
)

/-- Sparse 64-bit memory: a depth-58 `BinTree` of 64-byte cache lines with an untouched
zero-mapped `Perm.rw` fallback on `[stackBase, stackTop)`. -/
structure FastMem where
  lines     : BinTree Line64 := .empty
  stackBase : Nat := 0
  stackTop  : Nat := 0
  deriving DecidableEq, Repr, Inhabited

@[inline] def withForcedFastMem {α : Type} (fm : FastMem) (k : FastMem → α) : α :=
  match fm with
  | ⟨lines, sb, top⟩ => k ⟨lines, sb, top⟩

@[simp] theorem withForcedFastMem_eq {α : Type} (fm : FastMem) (k : FastMem → α) :
    withForcedFastMem fm k = k fm := by cases fm; rfl

namespace FastMem

theorem cachedLine_eq (lines : BinTree Line64) (hi curHi : Nat) (curLine : Option Line64)
    (hcur : curLine = btGet 58 lines curHi) :
    (if hi == curHi then curLine else btGet 58 lines hi) = btGet 58 lines hi := by
  split
  · rename_i heq; rw [hcur, beq_iff_eq.mp heq]
  · rfl

/-- Byte cell at `a`, with `(some (Perm.rw, {}), 0#8)` fallback on `[stackBase, stackTop)`. -/
def cellAt (fm : FastMem) (a : BitVec 64) : Option Cell :=
  let addr := a.toNat
  match rawCellAt fm.lines addr with
  | some c => some c
  | none => if fm.stackBase ≤ addr && addr < fm.stackTop then some (some (Perm.rw, {}), 0#8) else none

/-- Extensional agreement with `Arm64.Memory`. -/
def Agrees (fm : FastMem) (m : Memory) : Prop := ∀ a : BitVec 64, fm.cellAt a = m.cells a

def setCell (fm : FastMem) (a : BitVec 64) (c : Cell) : FastMem :=
  match fm with
  | ⟨lines, sb, top⟩ => withForcedBinTree (setRawCell lines a.toNat c) fun lines' => ⟨lines', sb, top⟩

theorem cellAt_setCell_same (fm : FastMem) (a : BitVec 64) (c : Cell) :
    (fm.setCell a c).cellAt a = some c := by
  rcases fm with ⟨lines, sb, top⟩
  simp only [setCell, withForcedBinTree_eq, cellAt, rawCellAt_setRawCell_same]

theorem cellAt_setCell_ne (fm : FastMem) {a a' : BitVec 64} (c : Cell) (hne : a' ≠ a) :
    (fm.setCell a c).cellAt a' = fm.cellAt a' := by
  rcases fm with ⟨lines, sb, top⟩
  have hne' : a'.toNat ≠ a.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
  dsimp only [setCell]; rw [withForcedBinTree_eq]; dsimp only [cellAt]
  rw [rawCellAt_setRawCell_ne lines c a.isLt a'.isLt hne']

def rawPerm (fm : FastMem) (addr : BitVec 64) : Option (Perm × LinuxVmMeta) :=
  match fm.cellAt addr with
  | some (p, _) => p
  | none => none

/-- 3-bit architectural protection (`Perm`) at `addr`. -/
def perm (fm : FastMem) (addr : BitVec 64) : Option Perm :=
  match fm.cellAt addr with
  | some (some (p, _), _) => some p
  | _ => none

def isLazyFree (fm : FastMem) (addr : BitVec 64) : Bool :=
  match fm.cellAt addr with
  | some (some (_, v), _) => v.lazyFree
  | _ => false

def isAnon (fm : FastMem) (addr : BitVec 64) : Bool :=
  match fm.cellAt addr with
  | some (some (_, v), _) => v.anon
  | _ => false

/-- Read one byte at `addr` (`0#8` if unmapped or in the untouched zero stack). -/
def read8 (fm : FastMem) (addr : BitVec 64) : BitVec 8 :=
  match rawCellAt fm.lines addr.toNat with
  | some (_, b) => b
  | none => 0#8

theorem read8_eq_of_cellAt (fm : FastMem) (a : BitVec 64) :
    fm.read8 a = match fm.cellAt a with | some (_, b) => b | none => 0#8 := by
  dsimp only [read8, cellAt]
  cases rawCellAt fm.lines a.toNat with
  | some cb => rfl
  | none =>
    by_cases hs : (decide (fm.stackBase ≤ a.toNat) && decide (a.toNat < fm.stackTop)) = true
    · simp only [hs, ↓reduceIte]
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.false_eq_true, ↓reduceIte]

theorem rawPerm_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) :
    fm.rawPerm a = match m.cells a with | some (pv, _) => pv | none => none := by
  rw [rawPerm, h a]; rfl

theorem perm_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) :
    fm.perm a = m.perm a := by
  rw [perm, Mem.perm, h a]
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, _⟩ <;> rfl

theorem isLazyFree_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) :
    fm.isLazyFree a = m.isLazyFree a := by
  rw [isLazyFree, Mem.isLazyFree, h a]
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, _⟩ <;> rfl

theorem isAnon_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) :
    fm.isAnon a = m.isAnon a := by
  rw [isAnon, Mem.isAnon, h a]
  rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, _⟩ <;> rfl

theorem read8_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) :
    fm.read8 a = m.read8 a := by
  rw [read8_eq_of_cellAt, Mem.read8, h a]
  rcases m.cells a with _ | ⟨_, _⟩ <;> rfl

@[inline] def mkFastMem (lines : BinTree Line64) (sb top : Nat) : FastMem :=
  match lines with
  | .empty => ⟨.empty, sb, top⟩
  | .twig j u => ⟨.twig j u, sb, top⟩
  | .branch x y => ⟨.branch x y, sb, top⟩

@[simp] theorem mkFastMem_eq (lines : BinTree Line64) (sb top : Nat) :
    mkFastMem lines sb top = ⟨lines, sb, top⟩ := by cases lines <;> rfl

theorem ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.ble_eq]

theorem blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr; simp [Nat.blt_eq]

theorem lineCellWritePerm_eq (fm : FastMem) (addr : BitVec 64) :
    lineCellWritePerm fm.stackBase fm.stackTop addr.toNat
      ((btGet 58 fm.lines (addr.toNat / 64)).getD .empty) (addr.toNat % 64) =
      match fm.rawPerm addr with
      | some (p, v) => some (p, { v with lazyFree := false })
      | none => none := by
  simp only [lineCellWritePerm, rawPerm, cellAt, rawCellAt, ble_eq_decide, blt_eq_decide]
  cases h58 : btGet 58 fm.lines (addr.toNat / 64) with
  | none =>
    simp only [Option.getD_none, btGet_empty]
    cases decide (fm.stackBase ≤ addr.toNat) && decide (addr.toNat < fm.stackTop) <;> rfl
  | some ln =>
    simp only [Option.getD_some]
    cases h6 : btGet 6 ln (addr.toNat % 64) with
    | none => cases decide (fm.stackBase ≤ addr.toNat) && decide (addr.toNat < fm.stackTop) <;> rfl
    | some c => rcases c with ⟨_ | ⟨p, ⟨_ | _, an⟩⟩, b⟩ <;> rfl

/-- Write `val` at `addr` and clear `lazyFree` on mapped bytes. -/
def write8 (fm : FastMem) (addr : BitVec 64) (val : BitVec 8) : FastMem :=
  match fm with
  | ⟨lines, sb, top⟩ =>
    let a := addr.toNat
    let hi := Nat.div a 64
    let ln0 := (btGet 58 lines hi).getD .empty
    mkFastMem (btSet58Line lines hi (writeLineByte sb top a ln0 (Nat.mod a 64) val)) sb top

def write8? (fm : FastMem) (addr : BitVec 64) (val : BitVec 8) : Option FastMem :=
  some (fm.write8 addr val)

theorem write8_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (addr : BitVec 64) (val : BitVec 8) :
    (fm.write8 addr val).Agrees (m.write8 addr val) := by
  have heq_sc : fm.write8 addr val =
      fm.setCell addr (match fm.rawPerm addr with
        | some (p, v) => some (p, { v with lazyFree := false })
        | none => none, val) := by
    rcases fm with ⟨lines, sb, top⟩
    have hd : Nat.div addr.toNat 64 = addr.toNat / 64 := rfl
    have hm : Nat.mod addr.toNat 64 = addr.toNat % 64 := rfl
    simp only [write8, mkFastMem_eq, btSet58Line_eq, writeLineByte, btSet6Cell_eq, hd, hm,
      lineCellWritePerm_eq ⟨lines, sb, top⟩ addr, setCell, setRawCell, withForcedCell_eq, withForcedBinTree_eq]
  intro a
  rw [heq_sc, Mem.write8, rawPerm_eq h addr]
  by_cases heq : a = addr
  · subst heq; simp only [↓reduceIte, cellAt_setCell_same]
    rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, _⟩ <;> rfl
  · simp only [heq, ↓reduceIte]; rw [cellAt_setCell_ne _ _ heq, h a]

theorem writeLineByte_step_agrees {lines : BinTree Line64} {sb top : Nat} {m : Memory}
    {addr : BitVec 64} {k : Nat} (hk : addr.toNat % 64 + k < 64) (ln : Line64) (b : BitVec 8)
    (h : (⟨btSet 58 lines (addr.toNat / 64) ln, sb, top⟩ : FastMem).Agrees m) :
    (⟨btSet 58 lines (addr.toNat / 64)
      (writeLineByte sb top (addr.toNat + k) ln (addr.toNat % 64 + k) b), sb, top⟩ : FastMem).Agrees
      (m.write8 (addr + BitVec.ofNat 64 k) b) := by
  have ha := addr.isLt
  set ak := addr + BitVec.ofNat 64 k
  have htoNat : ak.toNat = addr.toNat + k := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdiv : Nat.div (addr.toNat + k) 64 = addr.toNat / 64 := by change (addr.toNat + k) / 64 = _; omega
  have hrem : Nat.mod (addr.toNat + k) 64 = addr.toNat % 64 + k := by change (addr.toNat + k) % 64 = _; omega
  have hw := write8_agrees h ak b
  simp only [write8, mkFastMem_eq, btSet58Line_eq, htoNat, hdiv, hrem, btGet_btSet_same',
    Option.getD_some] at hw
  intro x
  rw [← hw x]
  dsimp only [cellAt, rawCellAt]
  rw [btGet_btSet_btSet_same_key 58 (addr.toNat / 64) (x.toNat / 64) lines ln _
    (div64_lt_2pow58 ha) (div64_lt_2pow58 x.isLt)]

@[inline] def withForcedLineOpt {α : Type} (ln : Option Line64) (k : Option Line64 → α) : α :=
  match ln with | none => k none | some t => withForcedBinTree t fun t' => k (some t')

@[simp] theorem withForcedLineOpt_eq {α : Type} (ln : Option Line64) (k : Option Line64 → α) :
    withForcedLineOpt ln k = k ln := by cases ln <;> simp [withForcedLineOpt]

def readBytesCached (fm : FastMem) (curHi : Nat) (curLine : Option Line64)
    (base : BitVec 64) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 =>
    let addr := base.toNat
    let hi := addr / 64
    let lo := addr % 64
    withForcedLineOpt (if hi == curHi then curLine else btGet 58 fm.lines hi) fun lineOpt =>
      let b := match lineOpt with
        | some line => match btGet 6 line lo with | some (_, byte) => byte | none => 0#8
        | none => 0#8
      withForcedBV (base + 1#64) fun base' => b :: readBytesCached fm hi lineOpt base' n

def readBytes (fm : FastMem) (base : BitVec 64) (count : Nat) : List (BitVec 8) :=
  match count with
  | 0 => []
  | _ + 1 =>
    let hi := base.toNat / 64
    withForcedLineOpt (btGet 58 fm.lines hi) fun ln => readBytesCached fm hi ln base count

theorem readBytesCached_eq (fm : FastMem) {m : Memory} (h : fm.Agrees m) :
    ∀ (n : Nat) (base : BitVec 64) (curHi : Nat) (curLine : Option Line64),
      curLine = btGet 58 fm.lines curHi →
      readBytesCached fm curHi curLine base n = m.readBytes base n
  | 0, _, _, _, _ => rfl
  | n + 1, base, curHi, curLine, hcur => by
    simp only [readBytesCached, withForcedLineOpt_eq, withForcedBV_eq, Mem.readBytes]
    rw [cachedLine_eq fm.lines (base.toNat / 64) curHi curLine hcur]
    have hb : (match btGet 58 fm.lines (base.toNat / 64) with
        | some line => match btGet 6 line (base.toNat % 64) with | some (_, byte) => byte | none => 0#8
        | none => 0#8) = m.read8 base := by
      rw [← read8_eq h base]
      simp only [read8, rawCellAt]
      cases btGet 58 fm.lines (base.toNat / 64) <;> rfl
    rw [hb, readBytesCached_eq fm h n (base + 1#64) (base.toNat / 64) _ rfl]

theorem readBytes_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (base : BitVec 64) (n : Nat) :
    fm.readBytes base n = m.readBytes base n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [readBytes, withForcedLineOpt_eq]
    exact readBytesCached_eq fm h (n + 1) base (base.toNat / 64) _ rfl

def cellAtWithLine (fm : FastMem) (addr : Nat) (lineOpt : Option Line64) : Option Cell :=
  match lineOpt with
  | some line =>
    match btGet 6 line (addr % 64) with
    | some c => some c
    | none =>
      if fm.stackBase ≤ addr && addr < fm.stackTop then some (some (Perm.rw, {}), 0#8) else none
  | none =>
    if fm.stackBase ≤ addr && addr < fm.stackTop then some (some (Perm.rw, {}), 0#8) else none

theorem cellAtWithLine_eq (fm : FastMem) (a : BitVec 64) :
    cellAtWithLine fm a.toNat (btGet 58 fm.lines (a.toNat / 64)) = fm.cellAt a := by
  simp only [cellAtWithLine, cellAt, rawCellAt]
  cases btGet 58 fm.lines (a.toNat / 64) <;> rfl

/-- Build updated cells for `writeBytes` in one cached-line pass when `addr + bs.length ≤ 2 ^ 64`. -/
def buildWriteCells (fm : FastMem) (curHi : Nat) (curLine : Option Line64)
    (addr : Nat) : List (BitVec 8) → List Cell
  | [] => []
  | b :: bs =>
    let hi := addr / 64
    withForcedLineOpt (if hi == curHi then curLine else btGet 58 fm.lines hi) fun lineOpt =>
      let p' := match cellAtWithLine fm addr lineOpt with
        | some (some (p, v), _) => some (p, { v with lazyFree := false })
        | _ => none
      withForcedNat (addr + 1) fun addr' => (p', b) :: buildWriteCells fm hi lineOpt addr' bs

theorem buildWriteCells_length (fm : FastMem) :
    ∀ (bs : List (BitVec 8)) (curHi : Nat) (curLine : Option Line64) (addr : Nat),
      (buildWriteCells fm curHi curLine addr bs).length = bs.length
  | [], _, _, _ => rfl
  | _ :: bs, curHi, curLine, addr => by
    simp only [buildWriteCells, withForcedLineOpt_eq, withForcedNat_eq, List.length_cons,
      buildWriteCells_length fm bs]

theorem buildWriteCells_getElem (fm : FastMem) :
    ∀ (bs : List (BitVec 8)) (curHi : Nat) (curLine : Option Line64) (addr : Nat),
      curLine = btGet 58 fm.lines curHi →
      addr + bs.length ≤ 2 ^ 64 →
      ∀ (i : Nat) (hi : i < bs.length),
        (buildWriteCells fm curHi curLine addr bs)[i]'(by rw [buildWriteCells_length]; exact hi) =
          (match fm.rawPerm (BitVec.ofNat 64 (addr + i)) with
           | some (p, v) => some (p, { v with lazyFree := false })
           | none => none, bs[i]'hi)
  | [], _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | b :: bs, curHi, curLine, addr, hcur, hwrap, i, hi => by
    simp only [List.length_cons] at hwrap hi
    cases i with
    | zero =>
      simp only [buildWriteCells, withForcedLineOpt_eq, withForcedNat_eq, List.getElem_cons_zero, Nat.add_zero]
      rw [cachedLine_eq fm.lines (addr / 64) curHi curLine hcur]
      have hadr : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt (by omega)
      have hc := cellAtWithLine_eq fm (BitVec.ofNat 64 addr)
      rw [hadr] at hc
      rw [hc, rawPerm]
      rcases fm.cellAt (BitVec.ofNat 64 addr) with _ | ⟨_ | ⟨p, v⟩, _⟩ <;> rfl
    | succ j =>
      have hj : j < bs.length := by omega
      have hline := cachedLine_eq fm.lines (addr / 64) curHi curLine hcur
      have hrec := buildWriteCells_getElem fm bs (addr / 64)
        (if addr / 64 == curHi then curLine else btGet 58 fm.lines (addr / 64))
        (addr + 1) hline (by omega) j hj
      have hadd : addr + 1 + j = addr + (j + 1) := by omega
      simp only [buildWriteCells, withForcedLineOpt_eq, withForcedNat_eq, List.getElem_cons_succ]
      simpa only [hadd] using hrec

/-- Byte-by-byte fallback for wrap-around writes (`base.toNat + bs.length > 2 ^ 64`). -/
def writeBytesSlow (fm : FastMem) (base : BitVec 64) : List (BitVec 8) → FastMem
  | [] => fm
  | b :: rest => (fm.write8 base b).writeBytesSlow (base + 1#64) rest

theorem writeBytesSlow_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (bs : List (BitVec 8)) :
    (fm.writeBytesSlow base bs).Agrees (m.writeBytes base bs) := by
  induction bs generalizing fm m base with
  | nil => exact h
  | cons b rest ih => exact ih (write8_agrees h base b) (base + 1#64)

/-- Write `bs` at `base`, batched by 64-byte cache line when `base.toNat + bs.length ≤ 2 ^ 64`. -/
def writeBytes (fm : FastMem) (base : BitVec 64) (bs : List (BitVec 8)) : FastMem :=
  match bs with
  | [] => fm
  | _ :: _ =>
    if base.toNat + bs.length ≤ 2 ^ 64 then
      match fm with
      | ⟨lines, sb, top⟩ =>
        let hi := base.toNat / 64
        withForcedLineOpt (btGet 58 lines hi) fun ln =>
          let cs := buildWriteCells ⟨lines, sb, top⟩ hi ln base.toNat bs
          withForcedBinTree (setCellsAt lines base.toNat cs) fun lines' =>
            ⟨lines', sb, top⟩
    else
      fm.writeBytesSlow base bs

theorem writeBytes_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (bs : List (BitVec 8)) :
    (fm.writeBytes base bs).Agrees (m.writeBytes base bs) := by
  cases bs with
  | nil => exact h
  | cons b rest =>
    simp only [writeBytes]; split
    · rename_i hwrap; rcases fm with ⟨lines, sb, top⟩
      simp only [withForcedLineOpt_eq, withForcedBinTree_eq]; intro a
      rw [memory_writeBytes_cells_noWrap m base (b :: rest) hwrap a]
      set cs := buildWriteCells ⟨lines, sb, top⟩ (base.toNat / 64) (btGet 58 lines (base.toNat / 64)) base.toNat (b :: rest)
      have hlen : cs.length = (b :: rest).length := buildWriteCells_length _ _ _ _ _
      have hraw : rawCellAt (setCellsAt lines base.toNat cs) a.toNat =
          if h : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + cs.length then some (cs[a.toNat - base.toNat]'(by omega))
          else rawCellAt lines a.toNat :=
        (linesEq_setCellsAt lines base.toNat cs a.toNat a.isLt).trans
          (rawCellAt_foldSetRawCell_noWrap lines base.toNat cs (by rw [hlen]; exact hwrap) a.toNat a.isLt)
      dsimp only [cellAt]; rw [hraw]
      by_cases hrng : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + (b :: rest).length
      · have hrng1 : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + cs.length := by rw [hlen]; exact hrng
        rw [dite_eq_left_of_eq_true (eq_true hrng1), dite_eq_left_of_eq_true (eq_true hrng)]; dsimp only; congr 1
        have hget := buildWriteCells_getElem ⟨lines, sb, top⟩ (b :: rest) (base.toNat / 64)
          (btGet 58 lines (base.toNat / 64)) base.toNat rfl hwrap (a.toNat - base.toNat) (by omega)
        rw [hget]
        have ha_eq : BitVec.ofNat 64 (base.toNat + (a.toNat - base.toNat)) = a := by
          apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        rw [ha_eq, rawPerm_eq h a]; rcases m.cells a with _ | ⟨_ | ⟨p, v⟩, _⟩ <;> rfl
      · have hrng1 : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + cs.length) := by rw [hlen]; exact hrng
        rw [dite_eq_right_of_eq_false (eq_false hrng1), dite_eq_right_of_eq_false (eq_false hrng)]; exact h a
    · exact writeBytesSlow_agrees h base (b :: rest)

@[inline] def lineByte (lineOpt : Option Line64) (lo : Nat) : BitVec 8 :=
  match lineOpt with
  | some line => match btGet 6 line lo with | some (_, b) => b | none => 0#8
  | none => 0#8

theorem lineByte_eq_read8 (fm : FastMem) (addr : BitVec 64) (k : Nat)
    (hmod : addr.toNat % 64 + k < 64) :
    lineByte (btGet 58 fm.lines (addr.toNat / 64)) (addr.toNat % 64 + k) =
      fm.read8 (addr + BitVec.ofNat 64 k) := by
  have ha := addr.isLt
  have htoNat : (addr + BitVec.ofNat 64 k).toNat = addr.toNat + k := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hdiv : (addr.toNat + k) / 64 = addr.toNat / 64 := by omega
  have hrem : (addr.toNat + k) % 64 = addr.toNat % 64 + k := by omega
  simp only [read8, rawCellAt, htoNat, hdiv, hrem, lineByte]
  rcases btGet 58 fm.lines (addr.toNat / 64) with _ | line
  · rfl
  · rcases btGet 6 line (addr.toNat % 64 + k) with _ | ⟨_, _⟩ <;> rfl

def read16 (fm : FastMem) (addr : BitVec 64) : BitVec 16 :=
  let a := addr.toNat; let lo := Nat.mod a 64
  if Nat.ble lo 62 then
    let ln := btGet 58 fm.lines (Nat.div a 64)
    lineByte ln (lo + 1) ++ lineByte ln (lo + 0)
  else (fm.read8 (addr + 1#64)) ++ (fm.read8 (addr + 0#64))

def write16 (fm : FastMem) (addr : BitVec 64) (val : BitVec 16) : FastMem :=
  let a := addr.toNat; let lo := Nat.mod a 64
  if Nat.ble lo 62 then
    match fm with
    | ⟨lines, sb, top⟩ =>
      let hi := Nat.div a 64; let ln0 := (btGet 58 lines hi).getD .empty
      let ln1 := writeLineByte sb top a       ln0 lo       (val.extractLsb' 0 8)
      let ln2 := writeLineByte sb top (a + 1) ln1 (lo + 1) (val.extractLsb' 8 8)
      mkFastMem (btSet58Line lines hi ln2) sb top
  else (fm.write8 addr (val.extractLsb' 0 8)).write8 (addr + 1#64) (val.extractLsb' 8 8)

def read32 (fm : FastMem) (addr : BitVec 64) : BitVec 32 :=
  let a := addr.toNat; let lo := Nat.mod a 64
  if Nat.ble lo 60 then
    let ln := btGet 58 fm.lines (Nat.div a 64)
    lineByte ln (lo + 3) ++ lineByte ln (lo + 2) ++ lineByte ln (lo + 1) ++ lineByte ln (lo + 0)
  else
    (fm.read8 (addr + 3#64)) ++ (fm.read8 (addr + 2#64)) ++
    (fm.read8 (addr + 1#64)) ++ (fm.read8 (addr + 0#64))

def write32 (fm : FastMem) (addr : BitVec 64) (val : BitVec 32) : FastMem :=
  let a := addr.toNat; let lo := Nat.mod a 64
  if Nat.ble lo 60 then
    match fm with
    | ⟨lines, sb, top⟩ =>
      let hi := Nat.div a 64; let ln0 := (btGet 58 lines hi).getD .empty
      let ln1 := writeLineByte sb top a       ln0 lo       (val.extractLsb' 0  8)
      let ln2 := writeLineByte sb top (a + 1) ln1 (lo + 1) (val.extractLsb' 8  8)
      let ln3 := writeLineByte sb top (a + 2) ln2 (lo + 2) (val.extractLsb' 16 8)
      let ln4 := writeLineByte sb top (a + 3) ln3 (lo + 3) (val.extractLsb' 24 8)
      mkFastMem (btSet58Line lines hi ln4) sb top
  else
    (((fm.write8 addr (val.extractLsb' 0 8)).write8 (addr + 1#64) (val.extractLsb' 8 8)).write8
      (addr + 2#64) (val.extractLsb' 16 8)).write8 (addr + 3#64) (val.extractLsb' 24 8)

def read64 (fm : FastMem) (addr : BitVec 64) : BitVec 64 :=
  let a := addr.toNat; let lo := Nat.mod a 64
  if Nat.ble lo 56 then
    let ln := btGet 58 fm.lines (Nat.div a 64)
    lineByte ln (lo + 7) ++ lineByte ln (lo + 6) ++ lineByte ln (lo + 5) ++ lineByte ln (lo + 4) ++
    lineByte ln (lo + 3) ++ lineByte ln (lo + 2) ++ lineByte ln (lo + 1) ++ lineByte ln (lo + 0)
  else
    (fm.read8 (addr + 7#64)) ++ (fm.read8 (addr + 6#64)) ++
    (fm.read8 (addr + 5#64)) ++ (fm.read8 (addr + 4#64)) ++
    (fm.read8 (addr + 3#64)) ++ (fm.read8 (addr + 2#64)) ++
    (fm.read8 (addr + 1#64)) ++ (fm.read8 (addr + 0#64))

def write64 (fm : FastMem) (addr : BitVec 64) (val : BitVec 64) : FastMem :=
  let a := addr.toNat; let lo := Nat.mod a 64
  if Nat.ble lo 56 then
    match fm with
    | ⟨lines, sb, top⟩ =>
      let hi := Nat.div a 64; let ln0 := (btGet 58 lines hi).getD .empty
      let ln1 := writeLineByte sb top a       ln0 lo       (val.extractLsb' 0  8)
      let ln2 := writeLineByte sb top (a + 1) ln1 (lo + 1) (val.extractLsb' 8  8)
      let ln3 := writeLineByte sb top (a + 2) ln2 (lo + 2) (val.extractLsb' 16 8)
      let ln4 := writeLineByte sb top (a + 3) ln3 (lo + 3) (val.extractLsb' 24 8)
      let ln5 := writeLineByte sb top (a + 4) ln4 (lo + 4) (val.extractLsb' 32 8)
      let ln6 := writeLineByte sb top (a + 5) ln5 (lo + 5) (val.extractLsb' 40 8)
      let ln7 := writeLineByte sb top (a + 6) ln6 (lo + 6) (val.extractLsb' 48 8)
      let ln8 := writeLineByte sb top (a + 7) ln7 (lo + 7) (val.extractLsb' 56 8)
      mkFastMem (btSet58Line lines hi ln8) sb top
  else
    (((((((fm.write8 addr (val.extractLsb' 0 8)).write8 (addr + 1#64) (val.extractLsb' 8 8)).write8
      (addr + 2#64) (val.extractLsb' 16 8)).write8 (addr + 3#64) (val.extractLsb' 24 8)).write8
      (addr + 4#64) (val.extractLsb' 32 8)).write8 (addr + 5#64) (val.extractLsb' 40 8)).write8
      (addr + 6#64) (val.extractLsb' 48 8)).write8 (addr + 7#64) (val.extractLsb' 56 8)

def readSized (fm : FastMem) (sz : MemWidth) (signed : Bool) (addr : BitVec 64) : BitVec 64 :=
  match sz with
  | .B8  => let b := fm.read8 addr;  if signed then b.signExtend 64 else b.zeroExtend 64
  | .H16 => let w := fm.read16 addr; if signed then w.signExtend 64 else w.zeroExtend 64
  | .W32 => let w := fm.read32 addr; if signed then w.signExtend 64 else w.zeroExtend 64
  | .X64 => fm.read64 addr

def writeSized (fm : FastMem) (sz : MemWidth) (addr : BitVec 64) (val : BitVec 64) : FastMem :=
  match sz with
  | .B8  => fm.write8 addr (val.truncate 8)
  | .H16 => fm.write16 addr (val.truncate 16)
  | .W32 => fm.write32 addr (val.truncate 32)
  | .X64 => fm.write64 addr val

def read128 (fm : FastMem) (addr : BitVec 64) : BitVec 128 :=
  (fm.read64 (addr + 8#64)) ++ (fm.read64 addr)

def write128 (fm : FastMem) (addr : BitVec 64) (val : BitVec 128) : FastMem :=
  (fm.write64 addr (val.extractLsb' 0 64)).write64 (addr + 8#64) (val.extractLsb' 64 64)

def readSimdSized (fm : FastMem) (sz : SimdMemSize) (addr : BitVec 64) : BitVec 128 :=
  match sz with
  | .B8   => (fm.read8 addr).zeroExtend 128
  | .H16  => (fm.read16 addr).zeroExtend 128
  | .S32  => (fm.read32 addr).zeroExtend 128
  | .D64  => (fm.read64 addr).zeroExtend 128
  | .Q128 => fm.read128 addr

def writeSimdSized (fm : FastMem) (sz : SimdMemSize) (addr : BitVec 64) (val : BitVec 128) : FastMem :=
  match sz with
  | .B8   => fm.write8 addr (val.truncate 8)
  | .H16  => fm.write16 addr (val.truncate 16)
  | .S32  => fm.write32 addr (val.truncate 32)
  | .D64  => fm.write64 addr (val.truncate 64)
  | .Q128 => fm.write128 addr val


end FastMem

end Symbolic.BugInjection.Proofs.CliExec.RadixMem
