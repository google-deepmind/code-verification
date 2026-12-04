/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import Mathlib.Tactic.Set
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import BugInjection.Proofs.Spec.CliExec.RadixMemAux
public import BugInjection.Proofs.Spec.CliExec.RadixMem
public import BugInjection.Proofs.Spec.CliExec.FastFs
public import BugInjection.Proofs.Spec.CliExec.FastState
public import BugInjection.Proofs.Spec.CliExec.PlacedExecCore
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSound
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlacedCore
public import BugInjection.Proofs.Spec.CliExec.PrebuildPlaced
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecPlaced

/-!
# Soundness of `Program.pureMem` `FastState` Initialization (`InitPlacedSound`)

Proves that `initFastStateFromBasePlacedProcess` and `initFastStateFromBasePlaced` construct an
initial `FastState` agreeing directly with `elf.loadState` witness `s0`, together with
`FastProgSoundPlaced pb.prog s0.mem`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.CliExec.InitPlacedSound

open Arm64 Arm64.Mem Arm64.Process
open CryptoVerification.SignalSession (Inputs cliProcessInputs)
open Symbolic.BugInjection.Proofs.CliExec.RadixMemAux (BinTree Cell FastRegs Line64 btGet
  linesEq_setCellsAt rawCellAt rawCellAt_foldSetRawCell_noWrap regionToCells setCellsAt
  sub_lt_iff_range withForcedBinTree_eq)
open Symbolic.BugInjection.Proofs.CliExec.RadixMem (FastMem)
open Symbolic.BugInjection.Proofs.CliExec.FastFs (initFastFs initFastFs_agrees)
open Symbolic.BugInjection.Proofs.CliExec.FastState (FastState)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecCore (PrebuiltElfPlaced
  decodeStepFromLinePlaced initFastStateFromBasePlaced initFastStateFromBasePlacedProcess
  lookupStepEntryPlaced)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSound (FastProgSoundPlaced
  decodeStepFromLinePlaced_fetchMem decodeStepFromLinePlaced_valid)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlacedCore (ElfFullSpecPlaced
  prebuiltOfFullPlaced)
open Symbolic.BugInjection.Proofs.CliExec.PrebuildPlaced (PrebuildSpecPlaced
  prebuildElfPlaced_sound)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecPlaced (ElfFullValidPlaced)

private theorem pow60_lt_pow64 : 2 ^ 60 < 2 ^ 64 :=
  Nat.pow_lt_pow_right (by decide) (by decide)

private theorem regionToCells_length' (perm : Perm) (nonAnonLen : Nat) :
    ∀ (i : Nat) (bs : List (BitVec 8)), (regionToCells perm nonAnonLen i bs).length = bs.length
  | _, [] => rfl
  | i, _ :: bs => by
    simp only [regionToCells, List.length_cons,
      regionToCells_length' perm nonAnonLen (i + 1) bs]

private theorem regionToCells_getElem' (perm : Perm) (nonAnonLen : Nat) :
    ∀ (i : Nat) (bs : List (BitVec 8)) (k : Nat) (hk : k < bs.length),
      (regionToCells perm nonAnonLen i bs)[k]'(by rw [regionToCells_length']; exact hk) =
        (some (perm, { lazyFree := false, anon := if i + k < nonAnonLen then false else true }),
          bs[k]'hk)
  | _, [], _, hk => absurd hk (Nat.not_lt_zero _)
  | i, b :: bs, k, hk => by
    simp only [List.length_cons] at hk
    cases k with
    | zero => simp [regionToCells]
    | succ j =>
      simp only [regionToCells, List.getElem_cons_succ]
      have hrec := regionToCells_getElem' perm nonAnonLen (i + 1) bs j (by omega)
      have hadd : i + 1 + j = i + (j + 1) := by omega
      simpa only [hadd] using hrec

private theorem loadCellAt_singleton (r : Snapshot.Region) (a : BitVec 64) :
    Snapshot.loadCellAt [r] a =
      if h : (a - r.start).toNat < r.bytes.length then
        let vm : LinuxVmMeta := {
          lazyFree := false
          anon := if (a - r.start).toNat < r.nonAnonLen then false else true }
        some (some (r.perm, vm), r.bytes[(a - r.start).toNat])
      else none := by
  simp [Snapshot.loadCellAt]

private theorem loadCellAt_cons (r : Snapshot.Region) (rs : List Snapshot.Region) (a : BitVec 64) :
    Snapshot.loadCellAt (r :: rs) a = (Snapshot.loadCellAt [r] a).or (Snapshot.loadCellAt rs a) := by
  simp only [Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil]
  split <;> rfl

private theorem rawCellAt_setRegion (lines : BinTree Line64) (r : Snapshot.Region)
    (hwrap : r.start.toNat + r.bytes.length ≤ 2 ^ 64) (a : BitVec 64) :
    rawCellAt (setCellsAt lines r.start.toNat (regionToCells r.perm r.nonAnonLen 0 r.bytes)) a.toNat =
      (Snapshot.loadCellAt [r] a).or (rawCellAt lines a.toNat) := by
  set cs := regionToCells r.perm r.nonAnonLen 0 r.bytes
  have hlen : cs.length = r.bytes.length := regionToCells_length' r.perm r.nonAnonLen 0 r.bytes
  rw [linesEq_setCellsAt _ _ cs a.toNat a.isLt,
    rawCellAt_foldSetRawCell_noWrap _ _ cs (by rw [hlen]; exact hwrap) a.toNat a.isLt,
    loadCellAt_singleton r a]
  have hrng_iff := sub_lt_iff_range hwrap (a := a)
  by_cases hlt : (a - r.start).toNat < r.bytes.length
  · have hrng : r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + cs.length := by
      rw [hlen]; exact hrng_iff.mp hlt
    rw [dite_eq_left_of_eq_true (eq_true hrng), dite_eq_left_of_eq_true (eq_true hlt), Option.some_or]
    have hidx : a.toNat - r.start.toNat = (a - r.start).toNat := by
      simp only [BitVec.toNat_sub]
      have heq : 2 ^ 64 - r.start.toNat + a.toNat = 2 ^ 64 + (a.toNat - r.start.toNat) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hget := regionToCells_getElem' r.perm r.nonAnonLen 0 r.bytes
      (a.toNat - r.start.toNat) (by omega)
    dsimp only [cs]
    rw [hget]
    simp only [Nat.zero_add, hidx]
  · have hrng : ¬ (r.start.toNat ≤ a.toNat ∧ a.toNat < r.start.toNat + cs.length) := by
      rw [hlen]; exact fun h1 => hlt (hrng_iff.mpr h1)
    rw [dite_eq_right_of_eq_false (eq_false hrng), dite_eq_right_of_eq_false (eq_false hlt),
      Option.none_or]

private theorem loadCellAt_eq_none_of_ge {regions : List Snapshot.Region} {bound : Nat}
    (hbnd : ∀ r ∈ regions, r.start.toNat + r.bytes.length ≤ bound)
    {a : BitVec 64} (ha : bound ≤ a.toNat) :
    Snapshot.loadCellAt regions a = none := by
  induction regions with
  | nil => rfl
  | cons r rs ih =>
    have hr := hbnd r (List.mem_cons_self ..)
    have hr_wrap : r.start.toNat + r.bytes.length ≤ 2 ^ 64 := by have := a.isLt; omega
    have hrng_iff := sub_lt_iff_range hr_wrap (a := a)
    have hnot_lt : ¬ ((a - r.start).toNat < r.bytes.length) := by
      intro hlt; have := hrng_iff.mp hlt; omega
    rw [loadCellAt_cons, loadCellAt_singleton, dite_eq_right_of_eq_false (eq_false hnot_lt),
      Option.none_or]
    exact ih (fun q hq => hbnd q (List.mem_cons_of_mem _ hq))

private theorem cellAt_eq_none_of_lt {r : Snapshot.Region} {a : BitVec 64}
    (hwrap : r.start.toNat + r.bytes.length ≤ 2 ^ 64) (ha : a.toNat < r.start.toNat) :
    Snapshot.loadCellAt [r] a = none := by
  have hrng_iff := sub_lt_iff_range hwrap (a := a)
  have hnot_lt : ¬ ((a - r.start).toNat < r.bytes.length) := by
    intro hlt; have := hrng_iff.mp hlt; omega
  rw [loadCellAt_singleton, dite_eq_right_of_eq_false (eq_false hnot_lt)]

private theorem loadCellAt_append_singleton (regions : List Snapshot.Region) (r : Snapshot.Region)
    (a : BitVec 64) :
    Snapshot.loadCellAt (regions ++ [r]) a =
      (Snapshot.loadCellAt regions a).or (Snapshot.loadCellAt [r] a) := by
  induction regions with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.cons_append]
    rw [loadCellAt_cons q (qs ++ [r]), loadCellAt_cons q qs, ih, Option.or_assoc]

private theorem loadCellAt_perm_mapped_of_some' {regions : List Snapshot.Region} {a : BitVec 64}
    {c : Cell} (h : Snapshot.loadCellAt regions a = some c) :
    ∃ p b, c = (some p, b) := by
  induction regions with
  | nil => nomatch h
  | cons r rs ih =>
    rw [loadCellAt_cons, loadCellAt_singleton] at h
    by_cases hlt : (a - r.start).toNat < r.bytes.length
    · rw [dite_eq_left_of_eq_true (eq_true hlt), Option.some_or] at h
      injection h with h
      exact ⟨_, _, h.symm⟩
    · rw [dite_eq_right_of_eq_false (eq_false hlt), Option.none_or] at h
      exact ih h

private theorem loadState_ok_of_checks
    {elf : ElfImage} {pinputs : ProcessInputs} {sp : BitVec 64} {stackRegion : Snapshot.Region}
    (hwf : elf.WellFormed = true)
    (hdirs : pinputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d) = false)
    (hfiles : pinputs.files.any (fun (p, bs) =>
      hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE)) = false)
    (hstk : buildInitialStack elf pinputs = .ok (sp, stackRegion)) :
    elf.loadState pinputs = .ok {
      regs := RegFile.empty, vregs := VRegFile.empty, sp := sp, pc := elf.entry,
      pstate := PState.zero,
      mem := (⟨Snapshot.loadCellAt (elf.segments ++ [stackRegion])⟩ : Memory).mapZero
               (BitVec.ofNat 64 (pinputs.init.stackTop.toNat - pinputs.init.stackSize))
               pinputs.init.stackSize,
      tpidrEl0 := 0#64,
      exclFails := pinputs.init.oracle.exclFails, status := .Running,
      symtab := fun _ name => (elf.symbols.find? (·.1 == name)).map (·.2),
      os := {
        brkStart := elf.brkStart, brk := elf.brkStart,
        physMemAvail := pinputs.init.physMemAvail, fs := initFsState pinputs,
        oracle := pinputs.init.oracle, oracleIdx := 0,
        trace := [], sigMask := 0#64, sigPending := 0#64 } } := by
  simp only [ElfImage.loadState, hwf, hdirs, hfiles, hstk,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem sb_bv_rng_iff {top sz : Nat} (hsz_top : sz ≤ top) (htop_lt : top < 2 ^ 64)
    (a : BitVec 64) :
    (a - BitVec.ofNat 64 (top - sz)).toNat < sz ↔ (top - sz ≤ a.toNat ∧ a.toNat < top) := by
  have hsb_lt : top - sz < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le top sz) htop_lt
  have hsbBv_nat : (BitVec.ofNat 64 (top - sz)).toNat = top - sz := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsb_lt]
  have hsum : (top - sz) + sz = top := Nat.sub_add_cancel hsz_top
  have hw : (BitVec.ofNat 64 (top - sz)).toNat + sz ≤ 2 ^ 64 := by
    rw [hsbBv_nat, hsum]; exact Nat.le_of_lt htop_lt
  have hr := sub_lt_iff_range hw (a := a)
  rwa [hsbBv_nat, hsum] at hr

private theorem mapZero_stack_below {segments : List Snapshot.Region} {stackRegion : Snapshot.Region}
    {top sz : Nat} (hsz_top : sz ≤ top) (htop_lt : top < 2 ^ 64)
    (hsb_stk : top - sz ≤ stackRegion.start.toNat)
    (hstk_wrap : stackRegion.start.toNat + stackRegion.bytes.length ≤ 2 ^ 64)
    {a : BitVec 64} (ha : a.toNat < top - sz) :
    ((⟨Snapshot.loadCellAt (segments ++ [stackRegion])⟩ : Memory).mapZero
      (BitVec.ofNat 64 (top - sz)) sz).cells a = Snapshot.loadCellAt segments a := by
  dsimp only [Mem.mapZero]
  have hnot_sb : decide ((a - BitVec.ofNat 64 (top - sz)).toNat < sz) = false :=
    decide_eq_false (fun hlt =>
      Nat.not_le.mpr ha ((sb_bv_rng_iff hsz_top htop_lt a).mp hlt).1)
  simp only [hnot_sb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [loadCellAt_append_singleton,
    cellAt_eq_none_of_lt hstk_wrap (Nat.lt_of_lt_of_le ha hsb_stk), Option.or_none]

private theorem fastMem_cellAt_eq (lines : BinTree Line64) (sb top : Nat) (a : BitVec 64) :
    FastMem.cellAt { lines := lines, stackBase := sb, stackTop := top } a =
      (rawCellAt lines a.toNat).or
        (if decide (sb ≤ a.toNat) && decide (a.toNat < top) then
          some (some (Perm.rw, {}), 0#8) else none) := by
  simp only [FastMem.cellAt]
  cases rawCellAt lines a.toNat <;> rfl

private theorem mapZero_stack_above {segments : List Snapshot.Region} {stackRegion : Snapshot.Region}
    {top sz : Nat} (hsz_top : sz ≤ top) (htop_lt : top < 2 ^ 64)
    {a : BitVec 64} (ha_ge : top - sz ≤ a.toNat)
    (hseg_none : Snapshot.loadCellAt segments a = none) :
    (Snapshot.loadCellAt [stackRegion] a).or
      (if decide (top - sz ≤ a.toNat) && decide (a.toNat < top) then
        some (some (Perm.rw, {}), 0#8) else none) =
    ((⟨Snapshot.loadCellAt (segments ++ [stackRegion])⟩ : Memory).mapZero
      (BitVec.ofNat 64 (top - sz)) sz).cells a := by
  have hload_above : Snapshot.loadCellAt (segments ++ [stackRegion]) a =
      Snapshot.loadCellAt [stackRegion] a := by
    rw [loadCellAt_append_singleton, hseg_none, Option.none_or]
  dsimp only [Mem.mapZero]
  rw [hload_above]
  cases hcell_stk : Snapshot.loadCellAt [stackRegion] a with
  | some c =>
    obtain ⟨p, b, rfl⟩ := loadCellAt_perm_mapped_of_some' hcell_stk
    have hm : (!(Mem.perm ⟨Snapshot.loadCellAt (segments ++ [stackRegion])⟩ a).mapped) = false := by
      dsimp only [Mem.perm]; rw [hload_above, hcell_stk]; rfl
    rw [hm, Bool.and_false]; rfl
  | none =>
    have hm : (!(Mem.perm ⟨Snapshot.loadCellAt (segments ++ [stackRegion])⟩ a).mapped) = true := by
      dsimp only [Mem.perm]; rw [hload_above, hcell_stk]; rfl
    rw [hm, Bool.and_true, Option.none_or]
    by_cases hlt_top : a.toNat < top
    · have hc1 : (decide (top - sz ≤ a.toNat) && decide (a.toNat < top)) = true := by
        simp [ha_ge, hlt_top]
      have hc2 : decide ((a - BitVec.ofNat 64 (top - sz)).toNat < sz) = true :=
        decide_eq_true ((sb_bv_rng_iff hsz_top htop_lt a).mpr ⟨ha_ge, hlt_top⟩)
      rw [hc1, hc2]; rfl
    · have hc1 : (decide (top - sz ≤ a.toNat) && decide (a.toNat < top)) = false := by
        simp [hlt_top]
      have hc2 : decide ((a - BitVec.ofNat 64 (top - sz)).toNat < sz) = false :=
        decide_eq_false (fun hl => hlt_top ((sb_bv_rng_iff hsz_top htop_lt a).mp hl).2)
      rw [hc1, hc2]; rfl

private theorem initStackOverlay_mem_agrees
    {segments : List Snapshot.Region} {brk : Nat}
    {baseLines : BinTree Line64} {stackRegion : Snapshot.Region}
    {top sz : Nat} (hsz_top : sz ≤ top) (htop_lt : top < 2 ^ 64)
    (hseg_brk : ∀ r ∈ segments, r.start.toNat + r.bytes.length ≤ brk)
    (hbrk_sb : brk ≤ top - sz) (hsb_stk : top - sz ≤ stackRegion.start.toNat)
    (hstk_top : stackRegion.start.toNat + stackRegion.bytes.length ≤ top)
    (hbase_raw : ∀ a : BitVec 64, rawCellAt baseLines a.toNat = Snapshot.loadCellAt segments a)
    {s0Mem : Memory}
    (hs0Mem : ∀ a : BitVec 64, s0Mem.cells a =
      ((⟨Snapshot.loadCellAt (segments ++ [stackRegion])⟩ : Memory).mapZero
        (BitVec.ofNat 64 (top - sz)) sz).cells a) :
    FastMem.Agrees
      { lines := setCellsAt baseLines stackRegion.start.toNat
          (regionToCells stackRegion.perm stackRegion.nonAnonLen 0 stackRegion.bytes)
        stackBase := top - sz, stackTop := top }
      s0Mem ∧
    (∀ a : BitVec 64, a.toNat < top - sz → s0Mem.cells a = rawCellAt baseLines a.toNat) := by
  have hstk_wrap : stackRegion.start.toNat + stackRegion.bytes.length ≤ 2 ^ 64 :=
    Nat.le_trans hstk_top (Nat.le_of_lt htop_lt)
  have hs0Mem_below : ∀ a : BitVec 64, a.toNat < top - sz →
      s0Mem.cells a = Snapshot.loadCellAt segments a :=
    fun a ha => (hs0Mem a).trans (mapZero_stack_below hsz_top htop_lt hsb_stk hstk_wrap ha)
  refine ⟨fun a => ?_, fun a ha => (hs0Mem_below a ha).trans (hbase_raw a).symm⟩
  rw [fastMem_cellAt_eq, rawCellAt_setRegion baseLines stackRegion hstk_wrap a, hbase_raw a]
  by_cases ha_sb : a.toNat < top - sz
  · rw [cellAt_eq_none_of_lt hstk_wrap (Nat.lt_of_lt_of_le ha_sb hsb_stk),
      Option.none_or, ← hs0Mem_below a ha_sb]
    have hnot : (decide (top - sz ≤ a.toNat) && decide (a.toNat < top)) = false := by
      simp [Nat.not_le.mpr ha_sb]
    simp only [hnot, Bool.false_eq_true, ↓reduceIte, Option.or_none]
  · have ha_ge : top - sz ≤ a.toNat := Nat.le_of_not_lt ha_sb
    have hseg_none := loadCellAt_eq_none_of_ge hseg_brk (Nat.le_trans hbrk_sb ha_ge)
    rw [hseg_none, Option.or_none, hs0Mem a]
    exact mapZero_stack_above (stackRegion := stackRegion) hsz_top htop_lt ha_ge hseg_none

private theorem rawCellAt_baseLines_eq_none_of_brk_le
    {elf : ElfImage} {pb : PrebuiltElfPlaced}
    (hspec : PrebuildSpecPlaced elf pb)
    {a : BitVec 64} (ha : elf.brkStart.toNat ≤ a.toNat) :
    rawCellAt pb.baseLines a.toNat = none :=
  (hspec.cells a).trans (loadCellAt_eq_none_of_ge hspec.seg_le_brk ha)

/-- Derive `FastProgSoundPlaced` across the full 64-bit address space from cell agreement with
`pb.baseLines` below `elf.brkStart.toNat`. -/
theorem fastProgSoundPlaced_of_baseLines_agree
    {elf : ElfImage} {pb : PrebuiltElfPlaced} {m0 : Memory}
    (hspec : PrebuildSpecPlaced elf pb)
    (hm0 : ∀ a : BitVec 64, a.toNat < elf.brkStart.toNat →
      m0.cells a = rawCellAt pb.baseLines a.toNat) :
    FastProgSoundPlaced pb.prog m0 := by
  intro pc m hkf hmod4
  unfold lookupStepEntryPlaced
  rw [hspec.rxLines_eq]
  have hdiv_eq : Nat.div (pc.toNat / 4) 16 = (pc.toNat / 4) / 16 := rfl
  have hmod_eq : Nat.mod (pc.toNat / 4) 16 = (pc.toNat / 4) % 16 := rfl
  rw [hdiv_eq, hmod_eq]
  cases hline : btGet 58 pb.baseLines ((pc.toNat / 4) / 16) with
  | none => trivial
  | some line =>
    dsimp only
    have hv := decodeStepFromLinePlaced_valid pb.baseLines
      ((pc.toNat / 4) / 16) ((pc.toNat / 4) % 16) line hline (by omega)
    cases hdec : decodeStepFromLinePlaced line ((pc.toNat / 4) % 16) with
    | unmapped => trivial
    | instr inst =>
      rw [hdec] at hv
      rcases hv with ⟨p0, b0, p1, b1, p2, b2, p3, b3,
        ⟨hc0, _, _⟩, ⟨hc1, _, _⟩, ⟨hc2, _, _⟩, ⟨hc3, _, _⟩, _⟩
      have hpc_lt : pc.toNat < 2 ^ 64 := pc.isLt
      have hbase_eq : 64 * ((pc.toNat / 4) / 16) + 4 * ((pc.toNat / 4) % 16) = pc.toNat := by omega
      rw [hbase_eq] at hc0 hc1 hc2 hc3
      have htoNat_j : ∀ j < 4, (pc + BitVec.ofNat 64 j).toNat = pc.toNat + j := by
        intro j hj
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hsome_j : ∀ j < 4, rawCellAt pb.baseLines (pc + BitVec.ofNat 64 j).toNat ≠ none := by
        intro j hj
        rw [htoNat_j j hj]
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
        · rw [Nat.add_zero, hc0]; exact fun h => nomatch h
        · rw [hc1]; exact fun h => nomatch h
        · rw [hc2]; exact fun h => nomatch h
        · rw [hc3]; exact fun h => nomatch h
      have hlt_brk : ∀ j < 4, (pc + BitVec.ofNat 64 j).toNat < elf.brkStart.toNat := by
        intro j hj
        by_contra hge
        exact hsome_j j hj
          (rawCellAt_baseLines_eq_none_of_brk_le hspec (Nat.le_of_not_lt hge))
      exact decodeStepFromLinePlaced_fetchMem
        (fun j hj => hm0 (pc + BitVec.ofNat 64 j) (hlt_brk j hj))
        hkf hmod4 hline hdec

/-- If `initFastStateFromBasePlacedProcess` returns `some fs0`, then `elf.loadState pinputs`
succeeds with a state `s0` such that `fs0.Agrees s0` and `FastProgSoundPlaced pb.prog s0.mem`. -/
theorem initFastStateFromBasePlacedProcess_sound
    {elf : ElfImage} {pb : PrebuiltElfPlaced} {pinputs : ProcessInputs} {fs0 : FastState}
    (hspec : PrebuildSpecPlaced elf pb)
    (hinit : initFastStateFromBasePlacedProcess elf pb pinputs = some fs0) :
    ∃ s0 : State,
      elf.loadState pinputs = .ok s0 ∧
      fs0.Agrees s0 ∧
      FastProgSoundPlaced pb.prog s0.mem := by
  unfold initFastStateFromBasePlacedProcess at hinit
  cases hdirs : pinputs.dirs.any (fun d => hasLeadingSlash d || hasDotDot d)
  · simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hinit
    cases hfiles : pinputs.files.any (fun (p, bs) =>
        hasLeadingSlash p || hasDotDot p || !decide (bs.length ≤ MAX_LFS_FILESIZE))
    · simp only [hfiles, Bool.false_eq_true, ↓reduceIte] at hinit
      cases hstk : buildInitialStack elf pinputs with
      | error _ => rw [hstk] at hinit; nomatch hinit
      | ok pair =>
        rcases pair with ⟨sp, stackRegion⟩
        rw [hstk] at hinit; dsimp only at hinit
        rw [Symbolic.BugInjection.Proofs.CliExec.RadixMemAux.withForcedNat_eq] at hinit
        split at hinit
        · rename_i hsz_top
          split at hinit
          · rename_i hstack_bnds
            simp only [withForcedBinTree_eq] at hinit
            injection hinit with hinit; subst hinit
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hstack_bnds
            rcases hstack_bnds with ⟨⟨⟨hbrk_sb, hsb_stk⟩, hstk_top⟩, htop_60⟩
            have hload_ok := loadState_ok_of_checks hspec.wellFormed hdirs hfiles hstk
            generalize hs0Mem_eq :
              ((⟨Snapshot.loadCellAt (elf.segments ++ [stackRegion])⟩ : Memory).mapZero
                (BitVec.ofNat 64 (pinputs.init.stackTop.toNat - pinputs.init.stackSize))
                pinputs.init.stackSize) = s0Mem at hload_ok
            have htop_lt : pinputs.init.stackTop.toNat < 2 ^ 64 :=
              Nat.lt_of_le_of_lt htop_60 pow60_lt_pow64
            obtain ⟨hmem_ag, hbelow_ag⟩ :=
              initStackOverlay_mem_agrees hsz_top htop_lt hspec.seg_le_brk hbrk_sb hsb_stk hstk_top
                hspec.cells (s0Mem := s0Mem)
                (fun a => congrArg (fun m : Memory => m.cells a) hs0Mem_eq.symm)
            refine ⟨_, hload_ok, ?_, ?_⟩
            · exact {
                regs := FastRegs.empty_agrees, sp := rfl, pc := rfl, pstate := rfl,
                mem := hmem_ag, tpidrEl0 := rfl, fpsr := rfl,
                brkStart := rfl, brk := rfl, physMemAvail := rfl, fs := initFastFs_agrees pinputs,
                oracle := rfl, oracleIdx := rfl, exclFails := rfl, trace := rfl,
                status := rfl, sigAltStack := rfl }
            · exact fastProgSoundPlaced_of_baseLines_agree hspec
                (fun a ha_brk => hbelow_ag a (Nat.lt_of_lt_of_le ha_brk hbrk_sb))
          · nomatch hinit
        · nomatch hinit
    · simp only [hfiles, ↓reduceIte] at hinit; nomatch hinit
  · simp only [hdirs, ↓reduceIte] at hinit; nomatch hinit

theorem initFastStateFromBasePlaced_sound
    {elf : ElfImage} {pb : PrebuiltElfPlaced} {inp : Inputs} {fs0 : FastState}
    (hspec : PrebuildSpecPlaced elf pb)
    (hinit : initFastStateFromBasePlaced elf pb inp = some fs0) :
    ∃ s0 : State,
      elf.loadState (cliProcessInputs inp) = .ok s0 ∧
      fs0.Agrees s0 ∧
      FastProgSoundPlaced pb.prog s0.mem :=
  initFastStateFromBasePlacedProcess_sound hspec hinit

/-- Combine `ElfFullValidPlaced elf fs` and `initFastStateFromBasePlaced = some fs0` to obtain the
initial `elf.loadState` witness `s0`, `FastState.Agrees`, and `FastProgSoundPlaced`. -/
theorem initFastStateFromBasePlaced_sound_of_valid
    {elf : ElfImage} {fs : ElfFullSpecPlaced} {inp : Inputs} {fs0 : FastState}
    (hv : ElfFullValidPlaced elf fs)
    (hinit : initFastStateFromBasePlaced elf (prebuiltOfFullPlaced fs) inp = some fs0) :
    ∃ s0 : State,
      elf.loadState (cliProcessInputs inp) = .ok s0 ∧
      fs0.Agrees s0 ∧
      FastProgSoundPlaced (prebuiltOfFullPlaced fs).prog s0.mem :=
  initFastStateFromBasePlaced_sound (prebuildElfPlaced_sound hv.prebuild_eq) hinit

end Symbolic.BugInjection.Proofs.CliExec.InitPlacedSound
