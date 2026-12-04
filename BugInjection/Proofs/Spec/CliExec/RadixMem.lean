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
public import BugInjection.Proofs.Spec.CliExec.RadixMemCore

/-!
# Sparse 64-Bit Radix-Tree Memory Agreement and Range Permissions

Agreement theorems for multi-byte and SIMD reads/writes, bulk range mapping (`mapFresh`, `mapZero`),
and range permission queries (`allPerm`, `allNoLazyFree`, `canRead`, `canWrite`, `canExec`, `canMap`)
on `FastMem`, re-exporting `RadixMemCore`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.RadixMem

open Arm64

namespace FastMem
theorem read16_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) :
    fm.read16 a = m.read16 a := by
  unfold read16
  have hd : Nat.div a.toNat 64 = a.toNat / 64 := rfl; have hm : Nat.mod a.toNat 64 = a.toNat % 64 := rfl
  dsimp only; rw [hd, hm]
  cases hb : Nat.ble (a.toNat % 64) 62
  · simp only [Bool.false_eq_true, ↓reduceIte, Mem.read16, read8_eq h]
  · have hlo := Nat.ble_eq.mp hb
    simp only [↓reduceIte, lineByte_eq_read8 fm a 1 (by omega), lineByte_eq_read8 fm a 0 (by omega), Mem.read16, read8_eq h]

theorem write16_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) (v : BitVec 16) :
    (fm.write16 a v).Agrees (m.write16 a v) := by
  unfold write16 Mem.write16
  have hd : Nat.div a.toNat 64 = a.toNat / 64 := rfl; have hm : Nat.mod a.toNat 64 = a.toNat % 64 := rfl
  dsimp only; rw [hd, hm]
  cases hb : Nat.ble (a.toNat % 64) 62
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    exact write8_agrees (write8_agrees h _ _) _ _
  · have hlo := Nat.ble_eq.mp hb
    rcases fm with ⟨lines, sb, top⟩; simp only [↓reduceIte, mkFastMem_eq, btSet58Line_eq]
    have h0 : (⟨btSet 58 lines (a.toNat / 64) (writeLineByte sb top a.toNat ((btGet 58 lines (a.toNat / 64)).getD .empty) (a.toNat % 64) (v.extractLsb' 0 8)), sb, top⟩ : FastMem).Agrees (m.write8 (a + 0#64) (v.extractLsb' 0 8)) := by
      simpa only [BitVec.add_zero, write8, mkFastMem_eq, btSet58Line_eq, hd, hm] using write8_agrees h (a + 0#64) (v.extractLsb' 0 8)
    exact writeLineByte_step_agrees (k := 1) (by omega) _ _ h0

theorem read32_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) :
    fm.read32 a = m.read32 a := by
  unfold read32
  have hd : Nat.div a.toNat 64 = a.toNat / 64 := rfl; have hm : Nat.mod a.toNat 64 = a.toNat % 64 := rfl
  dsimp only; rw [hd, hm]
  cases hb : Nat.ble (a.toNat % 64) 60
  · simp only [Bool.false_eq_true, ↓reduceIte, Mem.read32, read8_eq h]
  · have hlo := Nat.ble_eq.mp hb
    simp only [↓reduceIte, lineByte_eq_read8 fm a 3 (by omega), lineByte_eq_read8 fm a 2 (by omega),
      lineByte_eq_read8 fm a 1 (by omega), lineByte_eq_read8 fm a 0 (by omega), Mem.read32, read8_eq h]

theorem write32_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) (v : BitVec 32) :
    (fm.write32 a v).Agrees (m.write32 a v) := by
  unfold write32 Mem.write32
  have hd : Nat.div a.toNat 64 = a.toNat / 64 := rfl; have hm : Nat.mod a.toNat 64 = a.toNat % 64 := rfl
  dsimp only; rw [hd, hm]
  cases hb : Nat.ble (a.toNat % 64) 60
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    exact write8_agrees (write8_agrees (write8_agrees (write8_agrees h _ _) _ _) _ _) _ _
  · have hlo := Nat.ble_eq.mp hb
    rcases fm with ⟨lines, sb, top⟩; simp only [↓reduceIte, mkFastMem_eq, btSet58Line_eq]
    have h0 : (⟨btSet 58 lines (a.toNat / 64) (writeLineByte sb top a.toNat ((btGet 58 lines (a.toNat / 64)).getD .empty) (a.toNat % 64) (v.extractLsb' 0 8)), sb, top⟩ : FastMem).Agrees (m.write8 (a + 0#64) (v.extractLsb' 0 8)) := by
      simpa only [BitVec.add_zero, write8, mkFastMem_eq, btSet58Line_eq, hd, hm] using write8_agrees h (a + 0#64) (v.extractLsb' 0 8)
    exact writeLineByte_step_agrees (k := 3) (by omega) _ _
      (writeLineByte_step_agrees (k := 2) (by omega) _ _
      (writeLineByte_step_agrees (k := 1) (by omega) _ _ h0))

theorem read64_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) :
    fm.read64 a = m.read64 a := by
  unfold read64
  have hd : Nat.div a.toNat 64 = a.toNat / 64 := rfl; have hm : Nat.mod a.toNat 64 = a.toNat % 64 := rfl
  dsimp only; rw [hd, hm]
  cases hb : Nat.ble (a.toNat % 64) 56
  · simp only [Bool.false_eq_true, ↓reduceIte, Mem.read64, read8_eq h]
  · have hlo := Nat.ble_eq.mp hb
    simp only [↓reduceIte, lineByte_eq_read8 fm a 7 (by omega), lineByte_eq_read8 fm a 6 (by omega),
      lineByte_eq_read8 fm a 5 (by omega), lineByte_eq_read8 fm a 4 (by omega),
      lineByte_eq_read8 fm a 3 (by omega), lineByte_eq_read8 fm a 2 (by omega),
      lineByte_eq_read8 fm a 1 (by omega), lineByte_eq_read8 fm a 0 (by omega), Mem.read64, read8_eq h]

theorem write64_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) (v : BitVec 64) :
    (fm.write64 a v).Agrees (m.write64 a v) := by
  unfold write64 Mem.write64
  have hd : Nat.div a.toNat 64 = a.toNat / 64 := rfl; have hm : Nat.mod a.toNat 64 = a.toNat % 64 := rfl
  dsimp only; rw [hd, hm]
  cases hb : Nat.ble (a.toNat % 64) 56
  · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.add_zero]
    exact write8_agrees (write8_agrees (write8_agrees (write8_agrees (write8_agrees (write8_agrees (write8_agrees (write8_agrees h _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
  · have hlo := Nat.ble_eq.mp hb
    rcases fm with ⟨lines, sb, top⟩; simp only [↓reduceIte, mkFastMem_eq, btSet58Line_eq]
    have h0 : (⟨btSet 58 lines (a.toNat / 64) (writeLineByte sb top a.toNat ((btGet 58 lines (a.toNat / 64)).getD .empty) (a.toNat % 64) (v.extractLsb' 0 8)), sb, top⟩ : FastMem).Agrees (m.write8 (a + 0#64) (v.extractLsb' 0 8)) := by
      simpa only [BitVec.add_zero, write8, mkFastMem_eq, btSet58Line_eq, hd, hm] using write8_agrees h (a + 0#64) (v.extractLsb' 0 8)
    exact writeLineByte_step_agrees (k := 7) (by omega) _ _
      (writeLineByte_step_agrees (k := 6) (by omega) _ _
      (writeLineByte_step_agrees (k := 5) (by omega) _ _
      (writeLineByte_step_agrees (k := 4) (by omega) _ _
      (writeLineByte_step_agrees (k := 3) (by omega) _ _
      (writeLineByte_step_agrees (k := 2) (by omega) _ _
      (writeLineByte_step_agrees (k := 1) (by omega) _ _ h0))))))

theorem readSized_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (sz : MemWidth) (signed : Bool) (a : BitVec 64) :
    fm.readSized sz signed a = m.readSized sz signed a := by
  cases sz <;> simp only [readSized, Mem.readSized, read8_eq h, read16_eq h, read32_eq h, read64_eq h]

theorem writeSized_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (sz : MemWidth) (a : BitVec 64) (v : BitVec 64) :
    (fm.writeSized sz a v).Agrees (m.writeSized sz a v) := by
  cases sz with
  | B8 => exact write8_agrees h _ _ | H16 => exact write16_agrees h _ _
  | W32 => exact write32_agrees h _ _ | X64 => exact write64_agrees h _ _

theorem read128_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) :
    fm.read128 a = m.read128 a := by simp only [read128, Mem.read128, read64_eq h]

theorem write128_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m) (a : BitVec 64) (v : BitVec 128) :
    (fm.write128 a v).Agrees (m.write128 a v) := by
  unfold write128 Mem.write128; exact write64_agrees (write64_agrees h _ _) _ _

theorem readSimdSized_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (sz : SimdMemSize) (a : BitVec 64) :
    fm.readSimdSized sz a = m.readSimdSized sz a := by
  cases sz <;> simp only [readSimdSized, Mem.readSimdSized, read8_eq h, read16_eq h, read32_eq h, read64_eq h, read128_eq h]

theorem writeSimdSized_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (sz : SimdMemSize) (a : BitVec 64) (v : BitVec 128) :
    (fm.writeSimdSized sz a v).Agrees (m.writeSimdSized sz a v) := by
  cases sz with
  | B8 => exact write8_agrees h _ _ | H16 => exact write16_agrees h _ _ | S32 => exact write32_agrees h _ _
  | D64 => exact write64_agrees h _ _ | Q128 => exact write128_agrees h _ _

/-- Build updated cells for `mapFresh` / `mapZero` in one cached-line pass. -/
def buildMapCells (fm : FastMem) (zeroFill : Bool) (p : Perm)
    (curHi : Nat) (curLine : Option Line64) (addr : Nat) : Nat → List Cell
  | 0 => []
  | n + 1 =>
    let hi := addr / 64
    let lineOpt := if hi == curHi then curLine else btGet 58 fm.lines hi
    let cell := match cellAtWithLine fm addr lineOpt with
      | some (some q, b) => (some q, b)
      | some (none, b) => (some (p, {}), if zeroFill then 0#8 else b)
      | none => (some (p, {}), 0#8)
    withForcedNat (addr + 1) fun addr' => cell :: buildMapCells fm zeroFill p hi lineOpt addr' n

private theorem buildMapCells_length (fm : FastMem) (zeroFill : Bool) (p : Perm) :
    ∀ (n curHi : Nat) (curLine : Option Line64) (addr : Nat),
      (buildMapCells fm zeroFill p curHi curLine addr n).length = n
  | 0, _, _, _ => rfl
  | n + 1, curHi, curLine, addr => by
    simp only [buildMapCells, withForcedNat_eq, List.length_cons, buildMapCells_length fm zeroFill p n]

private theorem buildMapCells_getElem (fm : FastMem) (zeroFill : Bool) (p : Perm) :
    ∀ (n curHi : Nat) (curLine : Option Line64) (addr : Nat),
      curLine = btGet 58 fm.lines curHi →
      addr + n ≤ 2 ^ 64 →
      ∀ (i : Nat) (hi : i < n),
        some ((buildMapCells fm zeroFill p curHi curLine addr n)[i]'(by rw [buildMapCells_length]; exact hi)) =
          let a := BitVec.ofNat 64 (addr + i)
          if !(fm.perm a).mapped then
            some (some (p, {}), if zeroFill then 0#8 else fm.read8 a)
          else
            fm.cellAt a
  | 0, _, _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, curHi, curLine, addr, hcur, hwrap, i, hi => by
    cases i with
    | zero =>
      simp only [buildMapCells, withForcedNat_eq, List.getElem_cons_zero, Nat.add_zero]
      rw [cachedLine_eq fm.lines (addr / 64) curHi curLine hcur]
      have hadr : (BitVec.ofNat 64 addr).toNat = addr := Nat.mod_eq_of_lt (by omega)
      have hc := cellAtWithLine_eq fm (BitVec.ofNat 64 addr)
      rw [hadr] at hc
      rw [hc, read8_eq_of_cellAt, perm]
      rcases fm.cellAt (BitVec.ofNat 64 addr) with _ | ⟨_ | ⟨q, v⟩, b⟩
      · cases zeroFill <;> rfl
      · rfl
      · rfl
    | succ j =>
      have hj : j < n := by omega
      have hline := cachedLine_eq fm.lines (addr / 64) curHi curLine hcur
      have hrec := buildMapCells_getElem fm zeroFill p n (addr / 64)
        (if addr / 64 == curHi then curLine else btGet 58 fm.lines (addr / 64))
        (addr + 1) hline (by omega) j hj
      have hadd : addr + 1 + j = addr + (j + 1) := by omega
      simp only [buildMapCells, withForcedNat_eq, List.getElem_cons_succ]
      simpa only [hadd] using hrec

/-- Byte-by-byte fallback for `mapFresh` and `mapZero` when `base.toNat + len > 2 ^ 64`. -/
def mapRangeSlow (fm : FastMem) (zeroFill : Bool) (p : Perm)
    (base : BitVec 64) : Nat → FastMem
  | 0 => fm
  | n + 1 =>
    let fm' := if !(fm.perm base).mapped then
      fm.setCell base (some (p, {}), if zeroFill then 0#8 else fm.read8 base)
    else fm
    mapRangeSlow fm' zeroFill p (base + 1#64) n

private theorem mapRangeSlow_cellAt (fm : FastMem) (zeroFill : Bool) (p : Perm)
    (base : BitVec 64) (len : Nat) (hmax : len ≤ 2 ^ 64) (a : BitVec 64) :
    (mapRangeSlow fm zeroFill p base len).cellAt a =
      if (a - base).toNat < len && !(fm.perm a).mapped then
        some (some (p, {}), if zeroFill then 0#8 else fm.read8 a)
      else
        fm.cellAt a := by
  induction len generalizing fm base with
  | zero => simp [mapRangeSlow]
  | succ n ih =>
    simp only [mapRangeSlow]
    set fm' := if !(fm.perm base).mapped then
      fm.setCell base (some (p, {}), if zeroFill then 0#8 else fm.read8 base) else fm
    have hperm_other : ∀ x : BitVec 64, x ≠ base → fm'.cellAt x = fm.cellAt x := by
      intro x hx; dsimp only [fm']; split
      · exact cellAt_setCell_ne fm _ hx
      · rfl
    rw [ih fm' (base + 1#64) (by omega)]
    by_cases heq : a = base
    · subst heq
      have hnot_rest : ¬ ((a - (a + 1#64)).toNat < n) := by
        have hsub : (a - (a + 1#64)).toNat = 2 ^ 64 - 1 := by
          have ha := a.isLt; simp only [BitVec.toNat_sub, BitVec.toNat_add]
          have h1 : (1#64).toNat = 1 := rfl; rw [h1]
          by_cases htop : a.toNat + 1 = 2 ^ 64
          · rw [htop, Nat.mod_self, Nat.sub_zero, Nat.add_mod_left, Nat.mod_eq_of_lt ha]; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        omega
      have hzero : (a - a).toNat < n + 1 := by simp
      simp only [hnot_rest, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        hzero, decide_true, Bool.true_and, fm']
      by_cases hm : (!(fm.perm a).mapped) = true
      · simp only [hm, ↓reduceIte, cellAt_setCell_same]
      · simp only [Bool.not_eq_true] at hm; simp only [hm, Bool.false_eq_true, ↓reduceIte]
    · have hsub_step := toNat_sub_succ_base heq
      have hc_eq := hperm_other a heq
      have hp_eq : fm'.perm a = fm.perm a := by simp only [perm, hc_eq]
      have hr_eq : fm'.read8 a = fm.read8 a := by
        rw [read8_eq_of_cellAt, read8_eq_of_cellAt, hc_eq]
      rw [hc_eq, hp_eq, hr_eq]
      have hlt_iff : ((a - (base + 1#64)).toNat < n) ↔ ((a - base).toNat < n + 1) := by omega
      by_cases hlt : (a - (base + 1#64)).toNat < n
      · simp only [hlt, hlt_iff.mp hlt, decide_true, Bool.true_and]
      · have hlt2 : ¬ ((a - base).toNat < n + 1) := fun h2 => hlt (hlt_iff.mpr h2)
        simp only [hlt, hlt2, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Map unmapped bytes in `[base, base + len)` with permission `p` (`Memory.mapFresh`). -/
def mapFresh (fm : FastMem) (base : BitVec 64) (len : Nat) (p : Perm) : FastMem :=
  let clen := min len (2 ^ 64)
  if clen == 0 then fm
  else if base.toNat + clen ≤ 2 ^ 64 then
    match fm with
    | ⟨lines, sb, top⟩ =>
      let hi := base.toNat / 64
      let cs := buildMapCells ⟨lines, sb, top⟩ false p hi (btGet 58 lines hi) base.toNat clen
      withForcedBinTree (setCellsAt lines base.toNat cs) fun lines' => ⟨lines', sb, top⟩
  else
    mapRangeSlow fm false p base clen

/-- Map unmapped bytes in `[base, base + len)` read-write and zero-filled (`Memory.mapZero`). -/
def mapZero (fm : FastMem) (base : BitVec 64) (len : Nat) : FastMem :=
  let clen := min len (2 ^ 64)
  if clen == 0 then fm
  else if base.toNat + clen ≤ 2 ^ 64 then
    match fm with
    | ⟨lines, sb, top⟩ =>
      let hi := base.toNat / 64
      let cs := buildMapCells ⟨lines, sb, top⟩ true Perm.rw hi (btGet 58 lines hi) base.toNat clen
      withForcedBinTree (setCellsAt lines base.toNat cs) fun lines' => ⟨lines', sb, top⟩
  else
    mapRangeSlow fm true Perm.rw base clen

private theorem mapRange_agrees_aux {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (zeroFill : Bool) (p : Perm) (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (let clen := min len (2 ^ 64)
     if clen == 0 then fm
     else if base.toNat + clen ≤ 2 ^ 64 then
       match fm with
       | ⟨lines, sb, top⟩ =>
         let hi := base.toNat / 64
         let cs := buildMapCells ⟨lines, sb, top⟩ zeroFill p hi (btGet 58 lines hi) base.toNat clen
         withForcedBinTree (setCellsAt lines base.toNat cs) fun lines' => ⟨lines', sb, top⟩
     else
       mapRangeSlow fm zeroFill p base clen).cellAt a =
      if (a - base).toNat < len && !(m.perm a).mapped then
        some (some (p, {}), if zeroFill then 0#8 else m.read8 a)
      else
        m.cells a := by
  simp only [withForcedBinTree_eq]
  have hclen_iff : ((a - base).toNat < min len (2 ^ 64)) ↔ ((a - base).toNat < len) := by
    have := (a - base).isLt
    omega
  by_cases hz : (min len (2 ^ 64) == 0) = true
  · simp only [hz, ↓reduceIte]
    have hz0 : min len (2 ^ 64) = 0 := beq_iff_eq.mp hz
    have hnot : ¬ ((a - base).toNat < len) := by omega
    simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, h a]
  · simp only [Bool.not_eq_true] at hz
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hwrap
      set cs := buildMapCells fm zeroFill p (base.toNat / 64) (btGet 58 fm.lines (base.toNat / 64))
        base.toNat (min len (2 ^ 64))
      have hlen : cs.length = min len (2 ^ 64) :=
        buildMapCells_length fm zeroFill p (min len (2 ^ 64)) _ _ _
      have hraw : rawCellAt (setCellsAt fm.lines base.toNat cs) a.toNat =
          if h : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + cs.length then
            some (cs[a.toNat - base.toNat]'(by omega))
          else
            rawCellAt fm.lines a.toNat :=
        (linesEq_setCellsAt fm.lines base.toNat cs a.toNat a.isLt).trans
          (rawCellAt_foldSetRawCell_noWrap fm.lines base.toNat cs (by rw [hlen]; exact hwrap) a.toNat a.isLt)
      dsimp only [cellAt]
      rw [hraw]
      have hrng_iff := sub_lt_iff_range hwrap (a := a)
      by_cases hrng : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + min len (2 ^ 64)
      · have hrng1 : base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + cs.length := by
          rw [hlen]; exact hrng
        rw [dite_eq_left_of_eq_true (eq_true hrng1)]
        dsimp only
        have hlt_len : (a - base).toNat < len := hclen_iff.mp (hrng_iff.mpr hrng)
        simp only [hlt_len, decide_true, Bool.true_and]
        have hget := buildMapCells_getElem fm zeroFill p (min len (2 ^ 64))
          (base.toNat / 64) (btGet 58 fm.lines (base.toNat / 64)) base.toNat rfl hwrap
          (a.toNat - base.toNat) (by omega)
        have ha_eq : BitVec.ofNat 64 (base.toNat + (a.toNat - base.toNat)) = a := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          omega
        dsimp only at hget
        rw [ha_eq] at hget
        rw [hget, perm_eq h a, read8_eq h a, h a]
      · have hrng1 : ¬ (base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + cs.length) := by
          rw [hlen]; exact hrng
        rw [dite_eq_right_of_eq_false (eq_false hrng1)]
        have hnot_len : ¬ ((a - base).toNat < len) :=
          fun hl => hrng (hrng_iff.mp (hclen_iff.mpr hl))
        simp only [hnot_len, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact h a
    · rw [mapRangeSlow_cellAt fm zeroFill p base (min len (2 ^ 64)) (Nat.min_le_right _ _) a,
        perm_eq h a, read8_eq h a, h a]
      by_cases hl : (a - base).toNat < len
      · simp only [hl, hclen_iff.mpr hl, decide_true, Bool.true_and]
      · have hl' : ¬ ((a - base).toNat < min len (2 ^ 64)) := fun h1 => hl (hclen_iff.mp h1)
        simp only [hl, hl', decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

theorem mapFresh_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (len : Nat) (p : Perm) :
    (fm.mapFresh base len p).Agrees (m.mapFresh base len p) := by
  intro a
  simpa only [mapFresh, Mem.mapFresh, Bool.false_eq_true, ↓reduceIte,
    show (VmMeta.defaultMeta : LinuxVmMeta) = {} from rfl] using
    mapRange_agrees_aux h false p base len a

theorem mapZero_agrees {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (base : BitVec 64) (len : Nat) :
    (fm.mapZero base len).Agrees (m.mapZero base len) := by
  intro a
  simpa only [mapZero, Mem.mapZero, ↓reduceIte,
    show (VmMeta.defaultMeta : LinuxVmMeta) = {} from rfl] using
    mapRange_agrees_aux h true Perm.rw base len a

/-- Map unmapped bytes in `[addr, addr + size)` with `Perm.rw` and write `bs` at `addr`. -/
def allocBytes (fm : FastMem) (addr : BitVec 64) (size : Nat) (bs : List (BitVec 8)) : FastMem :=
  (fm.mapFresh addr size Perm.rw).writeBytes addr bs

def allocBytes? (fm : FastMem) (addr : BitVec 64) (size : Nat) (bs : List (BitVec 8)) : Option FastMem :=
  some (fm.allocBytes addr size bs)

def allPermCached (fm : FastMem) (pred : Option Perm → Bool)
    (curHi : Nat) (curLine : Option Line64) (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let a := addr.toNat
    let hi := a / 64
    withForcedLineOpt (if hi == curHi then curLine else btGet 58 fm.lines hi) fun lineOpt =>
      let p := match cellAtWithLine fm a lineOpt with
        | some (some (q, _), _) => some q
        | _ => none
      withForcedBV (addr + 1#64) fun addr' => pred p && allPermCached fm pred hi lineOpt addr' n

def allPerm (fm : FastMem) (pred : Option Perm → Bool) (addr : BitVec 64) (n : Nat) : Bool :=
  match n with
  | 0 => true
  | _ + 1 =>
    let hi := addr.toNat / 64
    withForcedLineOpt (btGet 58 fm.lines hi) fun ln => allPermCached fm pred hi ln addr n

private theorem allPermCached_eq (fm : FastMem) {m : Memory} (h : fm.Agrees m)
    (pred : Option Perm → Bool) :
    ∀ (n : Nat) (addr : BitVec 64) (curHi : Nat) (curLine : Option Line64),
      curLine = btGet 58 fm.lines curHi →
      allPermCached fm pred curHi curLine addr n = m.allPerm pred addr n
  | 0, _, _, _, _ => rfl
  | n + 1, addr, curHi, curLine, hcur => by
    simp only [allPermCached, withForcedLineOpt_eq, withForcedBV_eq, Mem.allPerm]
    rw [cachedLine_eq fm.lines (addr.toNat / 64) curHi curLine hcur, cellAtWithLine_eq fm addr,
      allPermCached_eq fm h pred n (addr + 1#64) (addr.toNat / 64) _ rfl,
      ← perm_eq h addr, perm]
    rcases fm.cellAt addr with _ | ⟨_ | ⟨q, v⟩, _⟩ <;> rfl

theorem allPerm_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m)
    (pred : Option Perm → Bool) (addr : BitVec 64) (n : Nat) :
    fm.allPerm pred addr n = m.allPerm pred addr n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [allPerm, withForcedLineOpt_eq]
    exact allPermCached_eq fm h pred (n + 1) addr (addr.toNat / 64) _ rfl

def allNoLazyFreeCached (fm : FastMem) (curHi : Nat) (curLine : Option Line64)
    (addr : BitVec 64) : Nat → Bool
  | 0 => true
  | n + 1 =>
    let a := addr.toNat
    let hi := a / 64
    withForcedLineOpt (if hi == curHi then curLine else btGet 58 fm.lines hi) fun lineOpt =>
      let lf := match cellAtWithLine fm a lineOpt with
        | some (some (_, v), _) => v.lazyFree
        | _ => false
      withForcedBV (addr + 1#64) fun addr' => !lf && allNoLazyFreeCached fm hi lineOpt addr' n

def allNoLazyFree (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  match n with
  | 0 => true
  | _ + 1 =>
    let hi := addr.toNat / 64
    withForcedLineOpt (btGet 58 fm.lines hi) fun ln => allNoLazyFreeCached fm hi ln addr n

private theorem allNoLazyFreeCached_eq (fm : FastMem) {m : Memory} (h : fm.Agrees m) :
    ∀ (n : Nat) (addr : BitVec 64) (curHi : Nat) (curLine : Option Line64),
      curLine = btGet 58 fm.lines curHi →
      allNoLazyFreeCached fm curHi curLine addr n = m.allNoLazyFree addr n
  | 0, _, _, _, _ => rfl
  | n + 1, addr, curHi, curLine, hcur => by
    simp only [allNoLazyFreeCached, withForcedLineOpt_eq, withForcedBV_eq, Mem.allNoLazyFree]
    rw [cachedLine_eq fm.lines (addr.toNat / 64) curHi curLine hcur, cellAtWithLine_eq fm addr,
      allNoLazyFreeCached_eq fm h n (addr + 1#64) (addr.toNat / 64) _ rfl,
      ← isLazyFree_eq h addr, isLazyFree]
    rcases fm.cellAt addr with _ | ⟨_ | ⟨q, v⟩, _⟩ <;> rfl

theorem allNoLazyFree_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (addr : BitVec 64) (n : Nat) :
    fm.allNoLazyFree addr n = m.allNoLazyFree addr n := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [allNoLazyFree, withForcedLineOpt_eq]
    exact allNoLazyFreeCached_eq fm h (n + 1) addr (addr.toNat / 64) _ rfl

private theorem allMetaReadable_eq_allNoLazyFree (m : Memory) :
    ∀ (addr : BitVec 64) (n : Nat), m.allMetaReadable addr n = m.allNoLazyFree addr n
  | _, 0 => rfl
  | addr, n + 1 => by
    simp only [Mem.allMetaReadable, Mem.allNoLazyFree, allMetaReadable_eq_allNoLazyFree m (addr + 1#64) n]
    congr 1
    dsimp only [Mem.metaReadable, Mem.isLazyFree]
    rcases m.cells addr with _ | ⟨_ | ⟨p, v⟩, _⟩ <;> rfl

private theorem lineByteCanRead_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (addr : BitVec 64) :
    lineByteCanRead fm.stackBase fm.stackTop addr.toNat
      ((btGet 58 fm.lines (addr.toNat / 64)).getD .empty) (addr.toNat % 64) =
      ((m.perm addr).r && !m.isLazyFree addr) := by
  rw [← perm_eq h addr, ← isLazyFree_eq h addr]
  simp only [lineByteCanRead, perm, isLazyFree, cellAt, rawCellAt, ble_eq_decide, blt_eq_decide]
  cases h58 : btGet 58 fm.lines (addr.toNat / 64) with
  | none =>
    simp only [Option.getD_none, btGet_empty]
    cases decide (fm.stackBase ≤ addr.toNat) && decide (addr.toNat < fm.stackTop) <;> rfl
  | some ln =>
    simp only [Option.getD_some]
    cases h6 : btGet 6 ln (addr.toNat % 64) with
    | none => cases decide (fm.stackBase ≤ addr.toNat) && decide (addr.toNat < fm.stackTop) <;> rfl
    | some c => rcases c with ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

private theorem lineByteCanWrite_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (addr : BitVec 64) :
    lineByteCanWrite fm.stackBase fm.stackTop addr.toNat
      ((btGet 58 fm.lines (addr.toNat / 64)).getD .empty) (addr.toNat % 64) =
      ((m.perm addr).w && !(m.perm addr).x) := by
  rw [← perm_eq h addr]
  simp only [lineByteCanWrite, perm, cellAt, rawCellAt, ble_eq_decide, blt_eq_decide]
  cases h58 : btGet 58 fm.lines (addr.toNat / 64) with
  | none =>
    simp only [Option.getD_none, btGet_empty]
    cases decide (fm.stackBase ≤ addr.toNat) && decide (addr.toNat < fm.stackTop) <;> rfl
  | some ln =>
    simp only [Option.getD_some]
    cases h6 : btGet 6 ln (addr.toNat % 64) with
    | none => cases decide (fm.stackBase ≤ addr.toNat) && decide (addr.toNat < fm.stackTop) <;> rfl
    | some c => rcases c with ⟨_ | ⟨p, v⟩, b⟩ <;> rfl

private theorem lineCanReadAux_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) :
    ∀ (n : Nat) (addr : BitVec 64) (_hlo : addr.toNat % 64 + n ≤ 64),
      lineCanReadAux fm.stackBase fm.stackTop ((btGet 58 fm.lines (addr.toNat / 64)).getD .empty)
        addr.toNat (addr.toNat % 64) n = m.canRead addr n
  | 0, _, _ => rfl
  | 1, addr, _ => by
    simp only [lineCanReadAux, lineByteCanRead_eq h addr, Mem.canRead, Mem.allPerm,
      allMetaReadable_eq_allNoLazyFree, Mem.allNoLazyFree, Bool.and_true]
  | n + 2, addr, hlo => by
    have ha := addr.isLt; have hlt2 : addr.toNat + 1 < 2 ^ 64 := by omega
    have htoNat : (addr + 1#64).toNat = addr.toNat + 1 := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hlt2
    have hdiv : (addr + 1#64).toNat / 64 = addr.toNat / 64 := by rw [htoNat]; omega
    have hrem : (addr + 1#64).toNat % 64 = addr.toNat % 64 + 1 := by rw [htoNat]; omega
    have ih := lineCanReadAux_eq h (n + 1) (addr + 1#64) (by rw [hrem]; omega); rw [hdiv, hrem, htoNat] at ih
    rw [Mem.canRead, allMetaReadable_eq_allNoLazyFree] at ih ⊢
    change (lineByteCanRead fm.stackBase fm.stackTop addr.toNat ((btGet 58 fm.lines (addr.toNat / 64)).getD .empty) (addr.toNat % 64) &&
      lineCanReadAux fm.stackBase fm.stackTop ((btGet 58 fm.lines (addr.toNat / 64)).getD .empty) (addr.toNat + 1) (addr.toNat % 64 + 1) (n + 1)) =
      (((m.perm addr).r && m.allPerm (·.r) (addr + 1#64) (n + 1)) && (!m.isLazyFree addr && m.allNoLazyFree (addr + 1#64) (n + 1)))
    rw [lineByteCanRead_eq h addr, ih]
    cases (m.perm addr).r <;> cases (!m.isLazyFree addr) <;> simp

private theorem lineCanWriteAux_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) :
    ∀ (n : Nat) (addr : BitVec 64) (_hlo : addr.toNat % 64 + n ≤ 64),
      lineCanWriteAux fm.stackBase fm.stackTop ((btGet 58 fm.lines (addr.toNat / 64)).getD .empty)
        addr.toNat (addr.toNat % 64) n = m.canWrite addr n
  | 0, _, _ => rfl
  | 1, addr, _ => by
    simp only [lineCanWriteAux, lineByteCanWrite_eq h addr, Mem.canWrite, Mem.allPerm, Bool.and_true]
  | n + 2, addr, hlo => by
    have ha := addr.isLt; have hlt2 : addr.toNat + 1 < 2 ^ 64 := by omega
    have htoNat : (addr + 1#64).toNat = addr.toNat + 1 := by rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt hlt2
    have hdiv : (addr + 1#64).toNat / 64 = addr.toNat / 64 := by rw [htoNat]; omega
    have hrem : (addr + 1#64).toNat % 64 = addr.toNat % 64 + 1 := by rw [htoNat]; omega
    have ih := lineCanWriteAux_eq h (n + 1) (addr + 1#64) (by rw [hrem]; omega); rw [hdiv, hrem, htoNat] at ih
    change (lineByteCanWrite fm.stackBase fm.stackTop addr.toNat ((btGet 58 fm.lines (addr.toNat / 64)).getD .empty) (addr.toNat % 64) &&
      lineCanWriteAux fm.stackBase fm.stackTop ((btGet 58 fm.lines (addr.toNat / 64)).getD .empty) (addr.toNat + 1) (addr.toNat % 64 + 1) (n + 1)) =
      (((m.perm addr).w && !(m.perm addr).x) && m.canWrite (addr + 1#64) (n + 1))
    rw [lineByteCanWrite_eq h addr, ih]

def canRead (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  let a := addr.toNat; let lo := Nat.mod a 64
  if Nat.ble (Nat.add lo n) 64 then
    lineCanReadAux fm.stackBase fm.stackTop ((btGet 58 fm.lines (Nat.div a 64)).getD .empty) a lo n
  else fm.allPerm (·.r) addr n && fm.allNoLazyFree addr n

def canWrite (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool :=
  let a := addr.toNat; let lo := Nat.mod a 64
  if Nat.ble (Nat.add lo n) 64 then
    lineCanWriteAux fm.stackBase fm.stackTop ((btGet 58 fm.lines (Nat.div a 64)).getD .empty) a lo n
  else fm.allPerm (fun p => p.w && !p.x) addr n

def canExec (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool := fm.allPerm (·.x) addr n
def canMap (fm : FastMem) (addr : BitVec 64) (n : Nat) : Bool := fm.allPerm (fun p => !p.mapped) addr n

theorem canRead_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (addr : BitVec 64) (n : Nat) :
    fm.canRead addr n = m.canRead addr n := by
  unfold canRead
  have hd : Nat.div addr.toNat 64 = addr.toNat / 64 := rfl
  have hm : Nat.mod addr.toNat 64 = addr.toNat % 64 := rfl
  have ha : Nat.add (addr.toNat % 64) n = addr.toNat % 64 + n := rfl
  dsimp only; rw [hd, hm, ha]
  cases hb : Nat.ble (addr.toNat % 64 + n) 64
  · simp only [Bool.false_eq_true, ↓reduceIte, Mem.canRead, allMetaReadable_eq_allNoLazyFree, allPerm_eq h, allNoLazyFree_eq h]
  · simp only [↓reduceIte, lineCanReadAux_eq h n addr (Nat.ble_eq.mp hb)]

theorem canWrite_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (addr : BitVec 64) (n : Nat) :
    fm.canWrite addr n = m.canWrite addr n := by
  unfold canWrite
  have hd : Nat.div addr.toNat 64 = addr.toNat / 64 := rfl
  have hm : Nat.mod addr.toNat 64 = addr.toNat % 64 := rfl
  have ha : Nat.add (addr.toNat % 64) n = addr.toNat % 64 + n := rfl
  dsimp only; rw [hd, hm, ha]
  cases hb : Nat.ble (addr.toNat % 64 + n) 64
  · simp only [Bool.false_eq_true, ↓reduceIte, Mem.canWrite, allPerm_eq h]
  · simp only [↓reduceIte, lineCanWriteAux_eq h n addr (Nat.ble_eq.mp hb)]

theorem canExec_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (addr : BitVec 64) (n : Nat) :
    fm.canExec addr n = m.canExec addr n := by simp only [canExec, Mem.canExec, allPerm_eq h]

theorem canMap_eq {fm : FastMem} {m : Memory} (h : fm.Agrees m) (addr : BitVec 64) (n : Nat) :
    fm.canMap addr n = m.canMap addr n := by simp only [canMap, Mem.canMap, allPerm_eq h]

end FastMem

export Symbolic.BugInjection.Proofs.CliExec.RadixMemLine (
  loadRegionsLines rawCellAt_loadRegionsLines baseRegions_mapZero_cells_eq
)

end Symbolic.BugInjection.Proofs.CliExec.RadixMem
