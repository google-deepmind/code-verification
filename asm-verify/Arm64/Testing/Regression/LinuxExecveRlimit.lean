/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted
import Arm64.Trusted.Process

/-!
# Linux `execve` Stack Layout, `RLIMIT_{AS,DATA,FSIZE}`, `VM_STACK`, & 8-Bit `exit` Tests

Kernel-checked regression suite covering:
1. Unified `StackInfoLayout` (`.linux aslrShift` vs `.qemu`) alignment and rejection bounds;
2. `ElfImage.loadState` initial `RLIMIT_AS`/`RLIMIT_DATA` accounting (`PT_LOAD + initialMappedStackBytes`)
   and exact initial stack mapping under finite `RLIMIT_AS`;
3. `VM_STACK` (`isStackByte`) exclusion from `dataVm` across `mprotect`, `munmap`, `MAP_FIXED`,
   and `mremap`;
4. `RLIMIT_AS` / `RLIMIT_DATA` enforcement across `mmap`, `munmap`, `brk`, `mprotect`, and `mremap`;
5. `RLIMIT_FSIZE` clamping and `SIGXFSZ` handling in `write` and `writev` (including multi-iovec
   short-writes and blocked `SIG_IGN` fail-closed behavior);
6. 8-bit `exit` / `exit_group` status masking (`args.a0 &&& 0xff#64`).
-/

set_option autoImplicit false

namespace Arm64.Testing.Regression.LinuxExecveRlimit

open Arm64 Arm64.Process

/-! ## Helpers -/

private def sampleImg : ElfImage where
  entry := 0x400000#64
  brkStart := 0x402000#64
  segments :=
    [ { start := 0x400000#64, perm := Perm.rx, bytes := List.replicate 4096 0#8, nonAnonLen := 4096 }
    , { start := 0x401000#64, perm := Perm.rw, bytes := List.replicate 4096 0#8, nonAnonLen := 4096 } ]
  phdrVaddr := 0x400040#64
  phent := 56
  phnum := 2

private def sampleInputs (layout : StackInfoLayout := .linux 0)
    (rlimits : ResourceLimits := {}) (stackSize : Nat := 0x800000) : ProcessInputs :=
  { argv := [[0x61#8, 0x62#8, 0x63#8]]
    envp := [[0x58#8, 0x3d#8, 0x31#8]]
    execfn := [0x2f#8, 0x61#8]
    init :=
      { stackTop := 0x7ffff000#64
        stackSize := stackSize
        stackLayout := layout
        physMemAvail := 16 * 1024 * 1024
        rlimits := rlimits } }

private def readU64LE (m : Memory) (a : BitVec 64) : BitVec 64 :=
  (m.read8 a).zeroExtend 64 |||
  ((m.read8 (a + 1#64)).zeroExtend 64 <<< 8) |||
  ((m.read8 (a + 2#64)).zeroExtend 64 <<< 16) |||
  ((m.read8 (a + 3#64)).zeroExtend 64 <<< 24) |||
  ((m.read8 (a + 4#64)).zeroExtend 64 <<< 32) |||
  ((m.read8 (a + 5#64)).zeroExtend 64 <<< 40) |||
  ((m.read8 (a + 6#64)).zeroExtend 64 <<< 48) |||
  ((m.read8 (a + 7#64)).zeroExtend 64 <<< 56)

/-- Scan the initial `auxv` table starting at `sp + 8 * (argc + envc + 3)` for tag `tag`. -/
private def findAuxv (m : Memory) (sp : BitVec 64) (argc envc : Nat) (tag : BitVec 64) :
    Option (BitVec 64) :=
  let base := sp + BitVec.ofNat 64 (8 * (argc + envc + 3))
  let rec go : Nat → BitVec 64 → Option (BitVec 64)
    | 0, _ => none
    | n + 1, p =>
      let t := readU64LE m p
      let v := readU64LE m (p + 8#64)
      if t == 0#64 then none
      else if t == tag then some v
      else go n (p + 16#64)
  go 32 base

private def mkSysState (m : Memory) (os : LinuxOsState) (nr a0 a1 a2 a3 a4 a5 : BitVec 64) : State :=
  let r := RegFile.empty
  let r := r.write 0#5 a0
  let r := r.write 1#5 a1
  let r := r.write 2#5 a2
  let r := r.write 3#5 a3
  let r := r.write 4#5 a4
  let r := r.write 5#5 a5
  let r := r.write 8#5 nr
  { regs := r, pc := 0x10000#64, sp := 0x7fffe000#64, mem := m, status := .Running, os := os }

/-! ## Algebraic Memory & Loader Helpers -/

private theorem bv64_add_one_add (a : BitVec 64) (k : Nat) :
    a + 1#64 + BitVec.ofNat 64 k = a + BitVec.ofNat 64 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem sub_add_ofNat_toNat (base : BitVec 64) (k : Nat) (hk : k < 2 ^ 64) :
    ((base + BitVec.ofNat 64 k) - base).toNat = k := by
  simp [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem add_ofNat_toNat (base : BitVec 64) (k : Nat) (h : base.toNat + k < 2 ^ 64) :
    (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem sub_toNat_ge_of_disjoint (base1 base2 : BitVec 64) (len1 k : Nat)
    (h1 : base1.toNat + len1 ≤ base2.toNat) (h2 : base2.toNat + k < 2 ^ 64) :
    ¬(((base2 + BitVec.ofNat 64 k) - base1).toNat < len1) := by
  rw [BitVec.toNat_sub, add_ofNat_toNat base2 k h2]
  omega

private theorem sub_toNat_ge_of_lt (base1 base2 : BitVec 64) (len1 k : Nat)
    (hLt : base2.toNat + k < base1.toNat) (h1 : base1.toNat + len1 ≤ 2 ^ 64) :
    ¬(((base2 + BitVec.ofNat 64 k) - base1).toNat < len1) := by
  rw [BitVec.toNat_sub, add_ofNat_toNat base2 k (by omega)]
  omega

private theorem perm_mapZero_in (m : Memory) (base a : BitVec 64) (len : Nat)
    (hIn : (a - base).toNat < len) (hUnmapped : m.perm a = none) :
    (m.mapZero base len).perm a = some Perm.rw := by
  dsimp only [Mem.mapZero]
  rw [Mem.perm]
  dsimp only
  rw [decide_eq_true hIn, hUnmapped]
  rfl

private theorem perm_mapZero_out (m : Memory) (base a : BitVec 64) (len : Nat)
    (hOut : ¬((a - base).toNat < len)) :
    (m.mapZero base len).perm a = m.perm a := by
  simp only [Mem.perm, Mem.mapZero, decide_eq_false hOut, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem perm_setPermNonFrozen_in (m : Memory) (base a : BitVec 64) (len : Nat) (p q : Perm)
    (hIn : (a - base).toNat < len) (hPerm : m.perm a = some q) (hNf : q.frozen = false) :
    (m.setPermNonFrozen base len p).perm a = some p := by
  dsimp only [Mem.setPermNonFrozen]
  rw [Mem.perm]
  dsimp only
  rw [decide_eq_true hIn, hPerm]
  simp only [Option.mapped, Option.frozen, Option.isSome_some, hNf]
  rfl

private theorem perm_setPermNonFrozen_out (m : Memory) (base a : BitVec 64) (len : Nat) (p : Perm)
    (hOut : ¬((a - base).toNat < len)) :
    (m.setPermNonFrozen base len p).perm a = m.perm a := by
  simp only [Mem.perm, Mem.setPermNonFrozen, decide_eq_false hOut, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem perm_unmapNonFrozen_out (m : Memory) (base a : BitVec 64) (len : Nat)
    (hOut : ¬((a - base).toNat < len)) :
    (m.unmapNonFrozen base len).perm a = m.perm a := by
  simp only [Mem.perm, Mem.unmapNonFrozen, decide_eq_false hOut, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

private theorem isStackByte_clearStackRange_false (os : LinuxOsState) (base a : BitVec 64) (len : Nat)
    (h : os.isStackByte a = false) :
    (os.clearStackRange base len).isStackByte a = false := by
  unfold AsmCore.LinuxOsState.clearStackRange
  dsimp only
  split
  · rfl
  · exact h

private theorem allPerm_eq_true_of_forall (m : Memory) (p : Option Perm → Bool)
    (addr : BitVec 64) (n : Nat)
    (h : ∀ k < n, p (m.perm (addr + BitVec.ofNat 64 k)) = true) :
    m.allPerm p addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.allPerm, Bool.and_eq_true]
    refine ⟨by simpa using h 0 (Nat.zero_lt_succ n), ih (addr + 1#64) fun k hk => ?_⟩
    rw [bv64_add_one_add]
    exact h (k + 1) (Nat.add_lt_add_right hk 1)

private theorem countPerm_eq_zero_of_forall (m : Memory) (p : Option Perm → Bool)
    (addr : BitVec 64) (n : Nat)
    (h : ∀ k < n, p (m.perm (addr + BitVec.ofNat 64 k)) = false) :
    m.countPerm p addr n = 0 := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.countPerm]
    have h0 : p (m.perm addr) = false := by simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0, ih (addr + 1#64) fun k hk => by rw [bv64_add_one_add]; exact h (k + 1) (Nat.add_lt_add_right hk 1)]
    rfl

private theorem countPerm_eq_len_of_forall (m : Memory) (p : Option Perm → Bool)
    (addr : BitVec 64) (n : Nat)
    (h : ∀ k < n, p (m.perm (addr + BitVec.ofNat 64 k)) = true) :
    m.countPerm p addr n = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Mem.countPerm]
    have h0 : p (m.perm addr) = true := by simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0, ih (addr + 1#64) fun k hk => by rw [bv64_add_one_add]; exact h (k + 1) (Nat.add_lt_add_right hk 1)]
    simp [Nat.add_comm]

private theorem countDataRw_eq_zero_of_forall (m : Memory) (isStack : BitVec 64 → Bool)
    (addr : BitVec 64) (n : Nat)
    (h : ∀ k < n,
      ((match m.perm (addr + BitVec.ofNat 64 k) with | some p => p.w | none => false) &&
        !isStack (addr + BitVec.ofNat 64 k)) = false) :
    m.countDataRw isStack addr n = 0 := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    unfold AsmCore.Mem.countDataRw
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [BitVec.add_zero] at h0
    rw [ih (addr + 1#64) fun k hk => by rw [bv64_add_one_add]; exact h (k + 1) (Nat.add_lt_add_right hk 1)]
    cases hP : m.perm addr with
    | none => rfl
    | some p =>
      simp only [hP] at h0 ⊢
      rw [h0]
      rfl

private theorem countDataRw_eq_len_of_forall (m : Memory) (isStack : BitVec 64 → Bool)
    (addr : BitVec 64) (n : Nat)
    (h : ∀ k < n,
      ((match m.perm (addr + BitVec.ofNat 64 k) with | some p => p.w | none => false) &&
        !isStack (addr + BitVec.ofNat 64 k)) = true) :
    m.countDataRw isStack addr n = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    unfold AsmCore.Mem.countDataRw
    have h0 := h 0 (Nat.zero_lt_succ n)
    simp only [BitVec.add_zero] at h0
    rw [ih (addr + 1#64) fun k hk => by rw [bv64_add_one_add]; exact h (k + 1) (Nat.add_lt_add_right hk 1)]
    cases hP : m.perm addr with
    | none => simp only [hP, Bool.false_and, Bool.false_eq_true] at h0
    | some p =>
      simp only [hP] at h0 ⊢
      rw [h0]
      exact Nat.add_comm 1 n

private theorem countDataMapped_eq_zero_of_forall (m : Memory) (isStack : BitVec 64 → Bool)
    (addr : BitVec 64) (n : Nat)
    (h : ∀ k < n,
      ((m.perm (addr + BitVec.ofNat 64 k)).mapped &&
        !isStack (addr + BitVec.ofNat 64 k)) = false) :
    m.countDataMapped isStack addr n = 0 := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    unfold AsmCore.Mem.countDataMapped
    have h0 : ((m.perm addr).mapped && !isStack addr) = false := by
      simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0, ih (addr + 1#64) fun k hk => by rw [bv64_add_one_add]; exact h (k + 1) (Nat.add_lt_add_right hk 1)]
    rfl

private theorem countDataMapped_eq_len_of_forall (m : Memory) (isStack : BitVec 64 → Bool)
    (addr : BitVec 64) (n : Nat)
    (h : ∀ k < n,
      ((m.perm (addr + BitVec.ofNat 64 k)).mapped &&
        !isStack (addr + BitVec.ofNat 64 k)) = true) :
    m.countDataMapped isStack addr n = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    unfold AsmCore.Mem.countDataMapped
    have h0 : ((m.perm addr).mapped && !isStack addr) = true := by
      simpa using h 0 (Nat.zero_lt_succ n)
    rw [h0, ih (addr + 1#64) fun k hk => by rw [bv64_add_one_add]; exact h (k + 1) (Nat.add_lt_add_right hk 1)]
    simp [Nat.add_comm]

private theorem sampleImg_segments :
    sampleImg.segments =
      [ { start := 0x400000#64, perm := Perm.rx, bytes := List.replicate 4096 0#8, nonAnonLen := 4096 }
      , { start := 0x401000#64, perm := Perm.rw, bytes := List.replicate 4096 0#8, nonAnonLen := 4096 } ] := rfl

private theorem regionAlignedValidFor_of_len (cfg : ElfArchConfig) (r : Snapshot.Region) (len : Nat)
    (hLen : r.bytes.length = len) :
    regionAlignedValidFor cfg r =
      (r.start.toNat ≥ Obj.pageSize &&
       r.start.toNat % Obj.pageSize == 0 &&
       len > 0 &&
       len % Obj.pageSize == 0 &&
       r.start.toNat + len ≤ cfg.vaLimit.toNat &&
       !(r.perm.w && r.perm.x) &&
       (r.perm.r || r.perm.w || r.perm.x)) := by
  unfold regionAlignedValidFor
  rw [hLen]

private theorem wellFormed_two_segs (cfg : ElfArchConfig) (img : ElfImage) (r1 r2 : Snapshot.Region)
    (len1 len2 : Nat)
    (hSegs : img.segments = [r1, r2])
    (hL1 : r1.bytes.length = len1) (hL2 : r2.bytes.length = len2) :
    img.WellFormedFor cfg =
      (img.phent == 56 &&
       (regionAlignedValidFor cfg r1 &&
        r1.start.toNat + len1 ≤ r2.start.toNat &&
        regionAlignedValidFor cfg r2) &&
       ((cfg.entryAlign == 0 || img.entry.toNat % cfg.entryAlign == 0) &&
        ((r1.perm.x && r1.start.toNat ≤ img.entry.toNat && img.entry.toNat + cfg.entryMinBytes ≤ r1.start.toNat + len1) ||
         (r2.perm.x && r2.start.toNat ≤ img.entry.toNat && img.entry.toNat + cfg.entryMinBytes ≤ r2.start.toNat + len2))) &&
       img.brkStart.toNat % Obj.pageSize == 0 &&
       (decide (r1.start.toNat + len1 ≤ img.brkStart.toNat) &&
        decide (r2.start.toNat + len2 ≤ img.brkStart.toNat))) := by
  unfold ElfImage.WellFormedFor regionsDisjointAndAlignedFor entryInExecRegionFor
  rw [hSegs]
  simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, regionsDisjointAndAlignedFor,
    List.any_cons, List.any_nil, Bool.or_false, List.all_cons, List.all_nil, Bool.and_true,
    hL1, hL2]

private theorem sampleImg_wellFormed : sampleImg.WellFormed = true := by
  unfold ElfImage.WellFormed
  rw [wellFormed_two_segs arm64ElfCfg sampleImg _ _ 4096 4096 sampleImg_segments
        (List.length_replicate) (List.length_replicate),
      regionAlignedValidFor_of_len arm64ElfCfg _ 4096 (List.length_replicate),
      regionAlignedValidFor_of_len arm64ElfCfg _ 4096 (List.length_replicate)]
  have hPhent : sampleImg.phent = 56 := rfl
  have hEntry : sampleImg.entry = 0x400000#64 := rfl
  have hBrk : sampleImg.brkStart = 0x402000#64 := rfl
  rw [hPhent, hEntry, hBrk]
  decide

private theorem foldl_len_two (r1 r2 : Snapshot.Region) :
    [r1, r2].foldl (fun acc r => acc + r.bytes.length) 0 = r1.bytes.length + r2.bytes.length := by
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add]

private theorem foldl_dataLen_two (r1 r2 : Snapshot.Region) :
    [r1, r2].foldl (fun acc r => if r.perm.w then acc + r.bytes.length else acc) 0 =
      (if r2.perm.w then (if r1.perm.w then 0 + r1.bytes.length else 0) + r2.bytes.length
       else (if r1.perm.w then 0 + r1.bytes.length else 0)) := by
  simp only [List.foldl_cons, List.foldl_nil]

private theorem sampleImg_ptLoadBytes :
    sampleImg.segments.foldl (fun acc r => acc + r.bytes.length) 0 = 8192 := by
  rw [sampleImg_segments, foldl_len_two]
  simp only [List.length_replicate]

private theorem sampleImg_ptLoadDataBytes :
    sampleImg.segments.foldl (fun acc r => if r.perm.w then acc + r.bytes.length else acc) 0 = 4096 := by
  rw [sampleImg_segments, foldl_dataLen_two]
  simp only [List.length_replicate, Perm.rx, Perm.rw, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]

private theorem sampleImg_loadState_eq (inputs : ProcessInputs)
    (hDirs : inputs.dirs = []) (hFiles : inputs.files = []) :
    sampleImg.loadState inputs =
      (match buildInitialStack sampleImg inputs with
       | .error e => .error e
       | .ok (sp, stackRegion) =>
         let initStackMapped := initialMappedStackBytes inputs sp.toNat
         let initTotalVm := 8192 + initStackMapped
         let rlimAsExceeds : Bool := match inputs.init.rlimits.rlimAs with
           | some lim => decide (initTotalVm > (lim / Obj.pageSize) * Obj.pageSize)
           | none => false
         if rlimAsExceeds then
           .error "ElfImage.loadState: initial virtual mappings exceed RLIMIT_AS"
         else
           let rlimDataExceeds : Bool := match inputs.init.rlimits.rlimData with
             | some lim => decide (4096 > (lim / Obj.pageSize) * Obj.pageSize)
             | none => false
           if rlimDataExceeds then
             .error "ElfImage.loadState: initial data mappings exceed RLIMIT_DATA"
           else
             let mappedStackSize :=
               if inputs.init.rlimits.rlimAs.isSome then initStackMapped else inputs.init.stackSize
             let stackLo := inputs.init.stackTop.toNat - mappedStackSize
             let initStackFloor := inputs.init.stackTop.toNat - initStackMapped
             let stackBase := BitVec.ofNat 64 stackLo
             let baseMem : Memory := ⟨Snapshot.loadCellAt (sampleImg.segments ++ [stackRegion])⟩
             let mem := baseMem.mapZero stackBase mappedStackSize
             .ok {
               regs         := RegFile.empty
               vregs        := VRegFile.empty
               sp           := sp
               pc           := sampleImg.entry
               pstate       := PState.zero
               mem          := mem
               tpidrEl0     := 0#64
               fpcr         := 0#32
               tbi0         := true
               exclFails    := inputs.init.exclFails
               exclMon      := none
               cpu          := .baseline
               sve          := SveState.ofVlLen CpuProfile.baseline.sveVl.toVlLen
               status       := .Running
               os           := {
                 brkStart     := sampleImg.brkStart
                 brk          := sampleImg.brkStart
                 physMemAvail := inputs.init.physMemAvail
                 rlimits      := inputs.init.rlimits
                 totalVm      := initTotalVm
                 dataVm       := 4096
                 dataSegBytes := 4096
                 isStackByte    := fun a => decide (stackLo ≤ a.toNat ∧ a.toNat < inputs.init.stackTop.toNat)
                 initStackFloor := initStackFloor
                 fs           := initFsState inputs
                 trace        := []
                 sigMask      := inputs.init.initSigMask &&& ~~~0x40100#64
                 sigPending   := 0#64
               } }) := by
  unfold ElfImage.loadState
  rw [sampleImg_wellFormed, hDirs, hFiles]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.any_nil,
    bind, Except.bind, pure, Except.pure]
  cases hB : buildInitialStack sampleImg inputs with
  | error e => rfl
  | ok p =>
    rcases p with ⟨sp, stackRegion⟩
    dsimp only
    simp only [sampleImg_ptLoadBytes, sampleImg_ptLoadDataBytes]
    cases inputs.init.rlimits.rlimAs <;> cases inputs.init.rlimits.rlimData <;> rfl

private theorem loadCellAt_cons_skip (r : Snapshot.Region) (rs : List Snapshot.Region) (a : BitVec 64)
    (hOut : ¬((a - r.start).toNat < r.bytes.length)) :
    Snapshot.loadCellAt (r :: rs) a = Snapshot.loadCellAt rs a := by
  simp only [Snapshot.loadCellAt, List.findSome?_cons, hOut, ↓reduceDIte]

private theorem loadCellAt_sampleImg_hi (sr : Snapshot.Region) (a : BitVec 64)
    (hHi : 0x402000 ≤ a.toNat) :
    Snapshot.loadCellAt (sampleImg.segments ++ [sr]) a = Snapshot.loadCellAt [sr] a := by
  have h400 : (0x400000#64 : BitVec 64).toNat = 0x400000 := rfl
  have h401 : (0x401000#64 : BitVec 64).toNat = 0x401000 := rfl
  have h0 : ¬((a - 0x400000#64).toNat < 4096) := by
    rw [BitVec.toNat_sub, h400]; have := a.isLt; omega
  have h1 : ¬((a - 0x401000#64).toNat < 4096) := by
    rw [BitVec.toNat_sub, h401]; have := a.isLt; omega
  rw [sampleImg_segments, List.cons_append, List.cons_append, List.nil_append,
      loadCellAt_cons_skip _ _ a (by rw [List.length_replicate]; exact h0),
      loadCellAt_cons_skip _ _ a (by rw [List.length_replicate]; exact h1)]

private theorem mem_mapZero_cells_congr
    (f1 f2 : BitVec 64 → Option (Option (Perm × LinuxVmMeta) × BitVec 8))
    (base a : BitVec 64) (len : Nat) (h : f1 a = f2 a) :
    ((⟨f1⟩ : Memory).mapZero base len).cells a = ((⟨f2⟩ : Memory).mapZero base len).cells a := by
  have hPerm : (⟨f1⟩ : Memory).perm a = (⟨f2⟩ : Memory).perm a := by simp only [Mem.perm, h]
  change (if (decide ((a - base).toNat < len) && !((⟨f1⟩ : Memory).perm a).mapped) = true then
      some (some (Perm.rw, VmMeta.defaultMeta), 0#8) else f1 a) =
    (if (decide ((a - base).toNat < len) && !((⟨f2⟩ : Memory).perm a).mapped) = true then
      some (some (Perm.rw, VmMeta.defaultMeta), 0#8) else f2 a)
  rw [hPerm, h]

private theorem mem_cells_sampleImg_hi (sr : Snapshot.Region) (stackBase : BitVec 64)
    (mappedStackSize : Nat) (a : BitVec 64) (hHi : 0x402000 ≤ a.toNat) :
    ((⟨Snapshot.loadCellAt (sampleImg.segments ++ [sr])⟩ : Memory).mapZero stackBase mappedStackSize).cells a =
      ((⟨Snapshot.loadCellAt [sr]⟩ : Memory).mapZero stackBase mappedStackSize).cells a :=
  mem_mapZero_cells_congr (Snapshot.loadCellAt (sampleImg.segments ++ [sr]))
    (Snapshot.loadCellAt [sr]) stackBase a mappedStackSize (loadCellAt_sampleImg_hi sr a hHi)

private theorem mem_perm_sampleImg_hi (sr : Snapshot.Region) (stackBase : BitVec 64)
    (mappedStackSize : Nat) (a : BitVec 64) (hHi : 0x402000 ≤ a.toNat) :
    ((⟨Snapshot.loadCellAt (sampleImg.segments ++ [sr])⟩ : Memory).mapZero stackBase mappedStackSize).perm a =
      ((⟨Snapshot.loadCellAt [sr]⟩ : Memory).mapZero stackBase mappedStackSize).perm a := by
  simp only [Mem.perm, mem_cells_sampleImg_hi sr stackBase mappedStackSize a hHi]

private theorem mem_read8_sampleImg_hi (sr : Snapshot.Region) (stackBase : BitVec 64)
    (mappedStackSize : Nat) (a : BitVec 64) (hHi : 0x402000 ≤ a.toNat) :
    ((⟨Snapshot.loadCellAt (sampleImg.segments ++ [sr])⟩ : Memory).mapZero stackBase mappedStackSize).read8 a =
      ((⟨Snapshot.loadCellAt [sr]⟩ : Memory).mapZero stackBase mappedStackSize).read8 a := by
  simp only [Mem.read8, mem_cells_sampleImg_hi sr stackBase mappedStackSize a hHi]

/-! ## 1. `StackInfoLayout`: Linux vs QEMU Initial Stack Alignment -/

private theorem sampleInputs_rlimAs (layout : StackInfoLayout) (rl : ResourceLimits) (sz : Nat) :
    (sampleInputs layout rl sz).init.rlimits.rlimAs = rl.rlimAs := rfl

private theorem sampleInputs_rlimData (layout : StackInfoLayout) (rl : ResourceLimits) (sz : Nat) :
    (sampleInputs layout rl sz).init.rlimits.rlimData = rl.rlimData := rfl

private theorem sampleInputs_stackTop (layout : StackInfoLayout) (rl : ResourceLimits) (sz : Nat) :
    (sampleInputs layout rl sz).init.stackTop = 0x7ffff000#64 := rfl

private theorem sampleInputs_stackSize (layout : StackInfoLayout) (rl : ResourceLimits) (sz : Nat) :
    (sampleInputs layout rl sz).init.stackSize = sz := rfl

private theorem length_flatMap_bytesLE8 (ws : List (BitVec 64)) :
    (ws.flatMap (Obj.bytesLE 8)).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have h8 : (Obj.bytesLE 8 w).length = 8 := rfl
    omega

private theorem getElem_flatMap_bytesLE8 :
    ∀ (ws : List (BitVec 64)) (k j : Nat) (hk : k < ws.length) (hj : j < 8)
      (h : 8 * k + j < (ws.flatMap (Obj.bytesLE 8)).length),
      (ws.flatMap (Obj.bytesLE 8))[8 * k + j] = (Obj.bytesLE 8 ws[k])[j]'(by simp [Obj.bytesLE]; omega)
  | [], k, _, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | w :: ws, 0, j, _, hj, h => by
    simp only [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero]
    rw [List.getElem_append_left (by have : (Obj.bytesLE 8 w).length = 8 := rfl; omega)]
  | w :: ws, k + 1, j, hk, hj, h => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    have h8 : (Obj.bytesLE 8 w).length = 8 := rfl
    rw [List.getElem_append_right (by omega)]
    have hIdx : 8 * (k + 1) + j - (Obj.bytesLE 8 w).length = 8 * k + j := by omega
    simp only [hIdx]
    have hk' : k < ws.length := Nat.lt_of_succ_lt_succ hk
    exact getElem_flatMap_bytesLE8 ws k j hk' hj (by rw [length_flatMap_bytesLE8]; omega)

private theorem getLsbD_byteLane (w : BitVec 64) (b i : Nat) (hi : i < 64) :
    (((w.extractLsb' b 8).zeroExtend 64 <<< b).getLsbD i) = (decide (b ≤ i ∧ i < b + 8) && w.getLsbD i) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  by_cases h : b ≤ i ∧ i < b + 8
  · have h1 : ¬(i < b) := by omega
    have h2 : i - b < 64 := by omega
    have h3 : i - b < 8 := by omega
    have h4 : b + (i - b) = i := by omega
    simp only [h, h1, h2, h3, h4, and_self, decide_true, decide_false, Bool.not_false, Bool.true_and]
  · simp only [h, decide_false, Bool.false_and]
    by_cases h1 : i < b
    · simp only [h1, decide_true, Bool.not_true, Bool.false_and]
    · have h2 : ¬(i - b < 8) := by omega
      simp only [h1, h2, decide_false, Bool.not_false, Bool.false_and, Bool.and_false]

private theorem fromBytesLE8_bytesLE8 (w : BitVec 64) :
    ((w.extractLsb' 0 8).zeroExtend 64 |||
     ((w.extractLsb' 8 8).zeroExtend 64 <<< 8) |||
     ((w.extractLsb' 16 8).zeroExtend 64 <<< 16) |||
     ((w.extractLsb' 24 8).zeroExtend 64 <<< 24) |||
     ((w.extractLsb' 32 8).zeroExtend 64 <<< 32) |||
     ((w.extractLsb' 40 8).zeroExtend 64 <<< 40) |||
     ((w.extractLsb' 48 8).zeroExtend 64 <<< 48) |||
     ((w.extractLsb' 56 8).zeroExtend 64 <<< 56)) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h0 : ((w.extractLsb' 0 8).zeroExtend 64).getLsbD i = (decide (0 ≤ i ∧ i < 8) && w.getLsbD i) := by
    simpa using getLsbD_byteLane w 0 i hi
  simp only [BitVec.getLsbD_or, h0, getLsbD_byteLane w _ i hi]
  cases w.getLsbD i
  · simp only [Bool.and_false, Bool.or_self]
  · simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]; omega

private theorem read8_stackWords (ws : List (BitVec 64)) (tail : List (BitVec 8))
    (sp stackBase : BitVec 64) (mappedStackSize k j : Nat)
    (hk : k < ws.length) (hj : j < 8) (hNoWrap : 8 * ws.length < 2 ^ 64) :
    let sr : Snapshot.Region := { start := sp, perm := Perm.rw, bytes := ws.flatMap (Obj.bytesLE 8) ++ tail }
    let m := (⟨Snapshot.loadCellAt [sr]⟩ : Memory).mapZero stackBase mappedStackSize
    m.read8 (sp + BitVec.ofNat 64 (8 * k + j)) = ws[k].extractLsb' (8 * j) 8 := by
  intro sr m
  have hSub : ((sp + BitVec.ofNat 64 (8 * k + j)) - sp).toNat = 8 * k + j :=
    sub_add_ofNat_toNat sp (8 * k + j) (by omega)
  have hLenF : (ws.flatMap (Obj.bytesLE 8)).length = 8 * ws.length := length_flatMap_bytesLE8 ws
  have hLtF : 8 * k + j < (ws.flatMap (Obj.bytesLE 8)).length := by omega
  have hLtSr : ((sp + BitVec.ofNat 64 (8 * k + j)) - sr.start).toNat < sr.bytes.length := by
    change ((sp + BitVec.ofNat 64 (8 * k + j)) - sp).toNat < (ws.flatMap (Obj.bytesLE 8) ++ tail).length
    rw [hSub, List.length_append, hLenF]; omega
  have hLoad : Snapshot.loadCellAt [sr] (sp + BitVec.ofNat 64 (8 * k + j)) =
      some (some (sr.perm, { lazyFree := false, anon := if ((sp + BitVec.ofNat 64 (8 * k + j)) - sr.start).toNat < sr.nonAnonLen then false else true }),
        sr.bytes[((sp + BitVec.ofNat 64 (8 * k + j)) - sr.start).toNat]'hLtSr) := by
    simp only [Snapshot.loadCellAt, List.findSome?_cons, hLtSr, ↓reduceDIte]
  have hMapped : ((⟨Snapshot.loadCellAt [sr]⟩ : Memory).perm (sp + BitVec.ofNat 64 (8 * k + j))).mapped = true := by
    simp only [Mem.perm, hLoad]; rfl
  have hCells : m.cells (sp + BitVec.ofNat 64 (8 * k + j)) =
      Snapshot.loadCellAt [sr] (sp + BitVec.ofNat 64 (8 * k + j)) := by
    change (if (decide _ && !((⟨Snapshot.loadCellAt [sr]⟩ : Memory).perm _).mapped) = true then _ else _) = _
    rw [hMapped]
    simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  simp only [Mem.read8, hCells, hLoad]
  have hEqIdx : ((sp + BitVec.ofNat 64 (8 * k + j)) - sr.start).toNat = 8 * k + j := hSub
  simp only [sr, hEqIdx]
  rw [List.getElem_append_left hLtF, getElem_flatMap_bytesLE8 ws k j hk hj hLtF]
  simp only [Obj.bytesLE, List.getElem_map, List.getElem_range]

private theorem bv64_add_add_ofNat (a : BitVec 64) (m n : Nat) :
    a + BitVec.ofNat 64 m + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem readU64LE_of_words (m : Memory) (ws : List (BitVec 64)) (sp : BitVec 64) (k : Nat)
    (hk : k < ws.length)
    (hm : ∀ (k' : Nat) (hk' : k' < ws.length), ∀ j < 8,
      m.read8 (sp + BitVec.ofNat 64 (8 * k' + j)) = (ws[k']'hk').extractLsb' (8 * j) 8) :
    readU64LE m (sp + BitVec.ofNat 64 (8 * k)) = ws[k] := by
  unfold readU64LE
  have h0 : m.read8 (sp + BitVec.ofNat 64 (8 * k)) = ws[k].extractLsb' 0 8 := by
    simpa using hm k hk 0 (by omega)
  have hStep : ∀ j < 8, m.read8 (sp + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 j) = ws[k].extractLsb' (8 * j) 8 := by
    intro j hj
    rw [bv64_add_add_ofNat]
    exact hm k hk j hj
  rw [h0, hStep 1 (by omega), hStep 2 (by omega), hStep 3 (by omega),
      hStep 4 (by omega), hStep 5 (by omega), hStep 6 (by omega), hStep 7 (by omega)]
  exact fromBytesLE8_bytesLE8 ws[k]

private def scanAuxvWords : Nat → List (BitVec 64) → BitVec 64 → Option (BitVec 64)
  | 0, _, _ => none
  | n + 1, t :: v :: rest, tag =>
    if t == 0#64 then none
    else if t == tag then some v
    else scanAuxvWords n rest tag
  | _, _, _ => none

private def AuxvTerminates (ws : List (BitVec 64)) (k : Nat) : Prop :=
  ∃ j, ∃ h : k + 2 * j + 1 < ws.length, ws[k + 2 * j]'(by omega) = 0#64

private theorem findAuxv_go_of_words (m : Memory) (ws : List (BitVec 64)) (sp tag : BitVec 64)
    (hm : ∀ (k' : Nat) (hk' : k' < ws.length), ∀ j < 8,
      m.read8 (sp + BitVec.ofNat 64 (8 * k' + j)) = (ws[k']'hk').extractLsb' (8 * j) 8) :
    ∀ (n k : Nat), AuxvTerminates ws k →
      findAuxv.go m tag n (sp + BitVec.ofNat 64 (8 * k)) = scanAuxvWords n (ws.drop k) tag
  | 0, _, _ => rfl
  | n + 1, k, ⟨j, hjLt, hjZero⟩ => by
    have hk1 : k + 1 < ws.length := by omega
    have hk0 : k < ws.length := by omega
    have hDrop : ws.drop k = ws[k] :: ws[k + 1] :: ws.drop (k + 2) := by
      rw [List.drop_eq_getElem_cons hk0, List.drop_eq_getElem_cons hk1]
    rw [hDrop]
    unfold findAuxv.go scanAuxvWords
    have ht : readU64LE m (sp + BitVec.ofNat 64 (8 * k)) = ws[k] :=
      readU64LE_of_words m ws sp k hk0 hm
    have hv : readU64LE m (sp + BitVec.ofNat 64 (8 * k) + 8#64) = ws[k + 1] := by
      have h8 : sp + BitVec.ofNat 64 (8 * k) + 8#64 = sp + BitVec.ofNat 64 (8 * (k + 1)) := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_add_ofNat]
        exact congrArg (fun x => sp + BitVec.ofNat 64 x) (by omega)
      rw [h8]
      exact readU64LE_of_words m ws sp (k + 1) hk1 hm
    rw [ht, hv]
    cases hZero : (ws[k] == 0#64)
    · simp only [hZero, Bool.false_eq_true, ↓reduceIte]
      cases (ws[k] == tag)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hTerm' : AuxvTerminates ws (k + 2) := by
          cases j with
          | zero =>
            simp only [Nat.mul_zero, Nat.add_zero] at hjZero
            rw [hjZero] at hZero
            cases hZero
          | succ j' =>
            exact ⟨j', by omega, by simpa [show k + 2 + 2 * j' = k + 2 * (j' + 1) by omega] using hjZero⟩
        have h16 : sp + BitVec.ofNat 64 (8 * k) + 16#64 = sp + BitVec.ofNat 64 (8 * (k + 2)) := by
          rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_add_ofNat]
          exact congrArg (fun x => sp + BitVec.ofNat 64 x) (by omega)
        rw [h16]
        exact findAuxv_go_of_words m ws sp tag hm n (k + 2) hTerm'
      · simp only [↓reduceIte]
    · simp only [hZero, ↓reduceIte]

private theorem findAuxv_of_words (m : Memory) (ws : List (BitVec 64)) (sp tag : BitVec 64)
    (hm : ∀ (k' : Nat) (hk' : k' < ws.length), ∀ j < 8,
      m.read8 (sp + BitVec.ofNat 64 (8 * k' + j)) = (ws[k']'hk').extractLsb' (8 * j) 8)
    (hTerm : AuxvTerminates ws 5) :
    findAuxv m sp 1 1 tag = scanAuxvWords 32 (ws.drop 5) tag := by
  unfold findAuxv
  exact findAuxv_go_of_words m ws sp tag hm 32 5 hTerm

private theorem read8_sampleImg_stackWords (ws : List (BitVec 64)) (tail : List (BitVec 8))
    (sp stackBase : BitVec 64) (mappedStackSize : Nat)
    (hLo : 0x402000 ≤ sp.toNat) (hHi : sp.toNat + 8 * ws.length < 2 ^ 64) :
    let sr : Snapshot.Region := { start := sp, perm := Perm.rw, bytes := ws.flatMap (Obj.bytesLE 8) ++ tail }
    let m := (⟨Snapshot.loadCellAt (sampleImg.segments ++ [sr])⟩ : Memory).mapZero stackBase mappedStackSize
    ∀ (k' : Nat) (hk' : k' < ws.length), ∀ j < 8,
      m.read8 (sp + BitVec.ofNat 64 (8 * k' + j)) = (ws[k']'hk').extractLsb' (8 * j) 8 := by
  intro sr m k' hk' j hj
  have hAddrHi : 0x402000 ≤ (sp + BitVec.ofNat 64 (8 * k' + j)).toNat := by
    rw [add_ofNat_toNat sp (8 * k' + j) (by omega)]; omega
  rw [mem_read8_sampleImg_hi sr stackBase mappedStackSize _ hAddrHi]
  exact read8_stackWords ws tail sp stackBase mappedStackSize k' j hk' hj (by omega)

private theorem loadCellAt_singleton_none (sr : Snapshot.Region) (a : BitVec 64)
    (hOut : ¬((a - sr.start).toNat < sr.bytes.length)) :
    Snapshot.loadCellAt [sr] a = none := by
  simp only [Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil, hOut, ↓reduceDIte]

private def sampleStackSpec (layout : StackInfoLayout) :
    Nat × Nat × Nat × List (BitVec 64) × List (BitVec 8) :=
  let (padBelow, padAbove) := stackInfoPadding 0x7ffff000 19 8 layout
  let infoLen := 16 + padBelow + 8 + padAbove + 19
  let infoBaseNat := 0x7ffff000 - infoLen
  let infoBase := BitVec.ofNat 64 infoBaseNat
  let randomAddr := infoBase
  let platformAddr := infoBase + BitVec.ofNat 64 (16 + padBelow)
  let argvBase := platformAddr + BitVec.ofNat 64 (8 + padAbove)
  let envpBase := argvBase + 4#64
  let execfnAddr := envpBase + 4#64
  let infoBytes : List (BitVec 8) :=
    List.replicate 16 0#8 ++ List.replicate padBelow 0#8 ++
    arm64ElfCfg.platformBytes ++ List.replicate padAbove 0#8 ++
    [0x61#8, 0x62#8, 0x63#8, 0#8] ++ [0x58#8, 0x3d#8, 0x31#8, 0#8] ++
    [0x2f#8, 0x61#8, 0#8] ++ List.replicate 8 0#8
  let auxvPairs : List (BitVec 64 × BitVec 64) :=
    [ (AuxvTag.phdr,     0x400040#64)
    , (AuxvTag.phent,    BitVec.ofNat 64 56)
    , (AuxvTag.phnum,    BitVec.ofNat 64 2)
    , (AuxvTag.pagesz,   BitVec.ofNat 64 Obj.pageSize)
    , (AuxvTag.base,     0#64)
    , (AuxvTag.flags,    0#64)
    , (AuxvTag.entry,    0x400000#64)
    , (AuxvTag.uid,      1000#64)
    , (AuxvTag.euid,     1000#64)
    , (AuxvTag.gid,      1000#64)
    , (AuxvTag.egid,     1000#64)
    , (AuxvTag.platform, platformAddr)
    , (AuxvTag.hwcap,    3#64)
    , (AuxvTag.clktck,   100#64)
    , (AuxvTag.secure,   0#64)
    , (AuxvTag.random,   randomAddr)
    , (AuxvTag.hwcap2,   0#64)
    , (AuxvTag.execfn,   execfnAddr)
    , (AuxvTag.null,     0#64) ]
  let unpaddedWords : List (BitVec 64) :=
    [1#64, argvBase, 0#64, envpBase, 0#64] ++ auxvPairs.flatMap fun (t, v) => [t, v]
  let spUnaligned := infoBaseNat - 344
  let tablePadLen := spUnaligned % 16
  let spNat := spUnaligned - tablePadLen
  (spNat, infoLen, tablePadLen, unpaddedWords, infoBytes)

private theorem sampleUnpaddedWords_length (argc a b c d e : BitVec 64) :
    (argc :: a :: 0#64 :: b :: 0#64 ::
     ([ (AuxvTag.phdr,     0x400040#64)
      , (AuxvTag.phent,    BitVec.ofNat 64 56)
      , (AuxvTag.phnum,    BitVec.ofNat 64 2)
      , (AuxvTag.pagesz,   BitVec.ofNat 64 Obj.pageSize)
      , (AuxvTag.base,     0#64)
      , (AuxvTag.flags,    0#64)
      , (AuxvTag.entry,    0x400000#64)
      , (AuxvTag.uid,      1000#64)
      , (AuxvTag.euid,     1000#64)
      , (AuxvTag.gid,      1000#64)
      , (AuxvTag.egid,     1000#64)
      , (AuxvTag.platform, c)
      , (AuxvTag.hwcap,    3#64)
      , (AuxvTag.clktck,   100#64)
      , (AuxvTag.secure,   0#64)
      , (AuxvTag.random,   d)
      , (AuxvTag.hwcap2,   0#64)
      , (AuxvTag.execfn,   e)
      , (AuxvTag.null,     0#64) ].flatMap fun (t, v) => [t, v])).length = 43 := rfl

private theorem sampleInfoBytes_length (p1 p2 : Nat) :
    (List.replicate 16 0#8 ++ List.replicate p1 0#8 ++
     arm64ElfCfg.platformBytes ++ List.replicate p2 0#8 ++
     [0x61#8, 0x62#8, 0x63#8, 0#8] ++ [0x58#8, 0x3d#8, 0x31#8, 0#8] ++
     [0x2f#8, 0x61#8, 0#8] ++ List.replicate 8 0#8).length = 16 + p1 + 8 + p2 + 19 := by
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil, arm64ElfCfg]

private theorem packCStringList_one (b : BitVec 64) (s : List (BitVec 8)) :
    packCStringList b [s] = (s.length + 1, s ++ [0#8], [b]) := by
  unfold packCStringList
  simp only [List.foldl_cons, List.foldl_nil, Nat.zero_add, List.nil_append,
    List.length_append, List.length_cons, List.length_nil, BitVec.add_zero]

private theorem buildInitialStack_sampleInputs (layout : StackInfoLayout) (rl : ResourceLimits)
    (hShift : (match layout with | .linux s => s | .qemu => 0) < Obj.pageSize)
    (hPad : let p := stackInfoPadding 0x7ffff000 19 8 layout; p.1 + p.2 < 8192) :
    buildInitialStack sampleImg (sampleInputs layout rl 0x800000) =
      .ok (BitVec.ofNat 64 (sampleStackSpec layout).1,
        { start := BitVec.ofNat 64 (sampleStackSpec layout).1
          perm := Perm.rw
          bytes := (sampleStackSpec layout).2.2.2.1.flatMap (Obj.bytesLE 8) ++
            (List.replicate (sampleStackSpec layout).2.2.1 0#8 ++ (sampleStackSpec layout).2.2.2.2) }) := by
  unfold buildInitialStack buildInitialStackFor
  have hPage : Obj.pageSize = 4096 := rfl
  have hRandLen : ((sampleInputs layout rl 0x800000).init.auxv.randomBytes.length != 16) = false := rfl
  have hArgvNul : ((sampleInputs layout rl 0x800000).argv.any (fun s => s.contains 0#8)) = false := rfl
  have hEnvpNul : ((sampleInputs layout rl 0x800000).envp.any (fun s => s.contains 0#8)) = false := rfl
  have hExecNul : ((sampleInputs layout rl 0x800000).execfn.contains 0#8) = false := rfl
  have hTop : (sampleInputs layout rl 0x800000).init.stackTop.toNat = 0x7ffff000 := rfl
  have hSz : (sampleInputs layout rl 0x800000).init.stackSize = 0x800000 := rfl
  have hLayout : (sampleInputs layout rl 0x800000).init.stackLayout = layout := rfl
  have hBrk : sampleImg.brkStart.toNat = 0x402000 := rfl
  have hPhdr : sampleImg.phdrVaddr = 0x400040#64 := rfl
  have hPhent : sampleImg.phent = 56 := rfl
  have hPhnum : sampleImg.phnum = 2 := rfl
  have hEntry : sampleImg.entry = 0x400000#64 := rfl
  have hTopCond : (0x7ffff000 % Obj.pageSize != 0 || 0x800000 == 0 || 0x800000 % Obj.pageSize != 0) = false := rfl
  have hUnder : ¬(0x800000 > 0x7ffff000) := by omega
  have hOverlap : ¬(0x402000 > 0x7ffff000 - 0x800000) := by omega
  have hStrBlock : (sampleInputs layout rl 0x800000).argv.foldl (fun n s => n + s.length + 1) 0 +
      (sampleInputs layout rl 0x800000).envp.foldl (fun n s => n + s.length + 1) 0 +
      ((sampleInputs layout rl 0x800000).execfn ++ [0#8]).length + (List.replicate 8 0#8).length = 19 := rfl
  have hPlatLen : arm64ElfCfg.platformBytes.length = 8 := rfl
  simp only [hRandLen, hArgvNul, hEnvpNul, hExecNul, hTop, hSz, hLayout, hBrk,
    hPhdr, hPhent, hPhnum, hEntry, hTopCond, hUnder, hOverlap, hStrBlock, hPlatLen,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rw [ite_eq_right_iff.mpr (fun h => by cases layout <;> simp only at hShift h <;> omega),
      ite_eq_right_iff.mpr (fun h => by cases layout <;> simp only at hShift h <;> rw [hPage] at hShift <;> omega)]
  dsimp only [sampleStackSpec]
  generalize hPadEq : stackInfoPadding 0x7ffff000 19 8 layout = pad at hPad ⊢
  rcases pad with ⟨p1, p2⟩
  dsimp only at hPad ⊢
  have hInfoFit : ¬(16 + p1 + 8 + p2 + 19 > 0x800000) := by omega
  have hFit1 : ¬(344 + (16 + p1 + 8 + p2 + 19) > 0x800000) := by omega
  have hFit2 : ¬(344 + (0x7ffff000 - (16 + p1 + 8 + p2 + 19) - 344) % 16 +
      (16 + p1 + 8 + p2 + 19) > 0x800000) := by omega
  dsimp only [sampleInputs]
  simp only [hInfoFit, ↓reduceIte, packCStringList_one, List.append_nil, List.nil_append, List.cons_append]
  have hArgc : ([[0x61#8, 0x62#8, 0x63#8]] : List (List (BitVec 8))).length = 1 := rfl
  simp only [hArgc, length_flatMap_bytesLE8, sampleUnpaddedWords_length, sampleInfoBytes_length]
  simp only [List.length_append, length_flatMap_bytesLE8, sampleUnpaddedWords_length,
    List.length_replicate, Nat.reduceMul, hFit1, hFit2, ↓reduceIte, List.append_assoc]
  rfl

private def sampleLoadedState (layout : StackInfoLayout) (rl : ResourceLimits) : State :=
  let sp := BitVec.ofNat 64 (sampleStackSpec layout).1
  let sr : Snapshot.Region :=
    { start := sp
      perm := Perm.rw
      bytes := (sampleStackSpec layout).2.2.2.1.flatMap (Obj.bytesLE 8) ++
        (List.replicate (sampleStackSpec layout).2.2.1 0#8 ++ (sampleStackSpec layout).2.2.2.2) }
  let initStackMapped := initialMappedStackBytes (sampleInputs layout rl 0x800000) sp.toNat
  let mappedStackSize := if rl.rlimAs.isSome then initStackMapped else 0x800000
  let stackLo := 0x7ffff000 - mappedStackSize
  let initStackFloor := 0x7ffff000 - initStackMapped
  let stackBase := BitVec.ofNat 64 stackLo
  let mem := (⟨Snapshot.loadCellAt (sampleImg.segments ++ [sr])⟩ : Memory).mapZero stackBase mappedStackSize
  { regs         := RegFile.empty
    vregs        := VRegFile.empty
    sp           := sp
    pc           := sampleImg.entry
    pstate       := PState.zero
    mem          := mem
    tpidrEl0     := 0#64
    fpcr         := 0#32
    tbi0         := true
    exclFails    := []
    exclMon      := none
    cpu          := .baseline
    sve          := SveState.ofVlLen CpuProfile.baseline.sveVl.toVlLen
    status       := .Running
    os           := {
      brkStart     := sampleImg.brkStart
      brk          := sampleImg.brkStart
      physMemAvail := 16 * 1024 * 1024
      rlimits      := rl
      totalVm      := 8192 + initStackMapped
      dataVm       := 4096
      dataSegBytes := 4096
      isStackByte    := fun a => decide (stackLo ≤ a.toNat ∧ a.toNat < 0x7ffff000)
      initStackFloor := initStackFloor
      fs           := initFsState (sampleInputs layout rl 0x800000)
      trace        := []
      sigMask      := 0#64
      sigPending   := 0#64
    } }

private theorem sampleImg_loadState_ok (layout : StackInfoLayout) (rl : ResourceLimits)
    (hShift : (match layout with | .linux s => s | .qemu => 0) < Obj.pageSize)
    (hPad : let p := stackInfoPadding 0x7ffff000 19 8 layout; p.1 + p.2 < 8192)
    (hAs : (match rl.rlimAs with
      | some lim => decide (8192 + initialMappedStackBytes (sampleInputs layout rl 0x800000)
          (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat > (lim / Obj.pageSize) * Obj.pageSize)
      | none => false) = false)
    (hData : (match rl.rlimData with
      | some lim => decide (4096 > (lim / Obj.pageSize) * Obj.pageSize)
      | none => false) = false) :
    sampleImg.loadState (sampleInputs layout rl 0x800000) = .ok (sampleLoadedState layout rl) := by
  rw [sampleImg_loadState_eq (sampleInputs layout rl 0x800000) rfl rfl]
  rw [buildInitialStack_sampleInputs layout rl hShift hPad]
  have hTop : (0x7ffff000#64 : BitVec 64).toNat = 0x7ffff000 := rfl
  have hMask : (sampleInputs layout rl 0x800000).init.initSigMask &&& ~~~0x40100#64 = 0#64 := by
    change (0#64 : BitVec 64) &&& ~~~0x40100#64 = 0#64; decide
  simp only [sampleInputs_rlimAs, sampleInputs_rlimData, sampleInputs_stackTop,
    sampleInputs_stackSize, hTop, hAs, hData, hMask, Bool.false_eq_true, ↓reduceIte]
  rfl

private theorem sampleStackSpec_words_length (layout : StackInfoLayout) :
    (sampleStackSpec layout).2.2.2.1.length = 43 := rfl

private theorem sampleStackSpec_auxv_terminates (layout : StackInfoLayout) :
    AuxvTerminates (sampleStackSpec layout).2.2.2.1 5 :=
  ⟨18, by rw [sampleStackSpec_words_length]; omega, rfl⟩

private theorem sampleLoadedState_sp (layout : StackInfoLayout) (rl : ResourceLimits) :
    (sampleLoadedState layout rl).sp = BitVec.ofNat 64 (sampleStackSpec layout).1 := rfl

private theorem sampleLoadedState_totalVm (layout : StackInfoLayout) (rl : ResourceLimits) :
    (sampleLoadedState layout rl).os.totalVm =
      8192 + initialMappedStackBytes (sampleInputs layout rl 0x800000)
        (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat := rfl

private theorem sampleLoadedState_dataVm (layout : StackInfoLayout) (rl : ResourceLimits) :
    (sampleLoadedState layout rl).os.dataVm = 4096 := rfl

private theorem sampleLoadedState_dataSegBytes (layout : StackInfoLayout) (rl : ResourceLimits) :
    (sampleLoadedState layout rl).os.dataSegBytes = 4096 := rfl

private theorem sampleLoadedState_initStackFloor (layout : StackInfoLayout) (rl : ResourceLimits) :
    (sampleLoadedState layout rl).os.initStackFloor =
      0x7ffff000 - initialMappedStackBytes (sampleInputs layout rl 0x800000)
        (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat := rfl

private theorem sampleLoadedState_isStackByte (layout : StackInfoLayout) (rl : ResourceLimits) (a : BitVec 64) :
    (sampleLoadedState layout rl).os.isStackByte a =
      decide (0x7ffff000 - (if rl.rlimAs.isSome then
        initialMappedStackBytes (sampleInputs layout rl 0x800000)
          (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat
        else 0x800000) ≤ a.toNat ∧ a.toNat < 0x7ffff000) := rfl

private theorem sampleLoadedState_read8_words (layout : StackInfoLayout)
    (hLo : 0x402000 ≤ (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat)
    (hHi : (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat + 8 * 43 < 2 ^ 64) :
    ∀ (k' : Nat) (hk' : k' < (sampleStackSpec layout).2.2.2.1.length), ∀ j < 8,
      (sampleLoadedState layout {}).mem.read8
          (BitVec.ofNat 64 (sampleStackSpec layout).1 + BitVec.ofNat 64 (8 * k' + j)) =
        ((sampleStackSpec layout).2.2.2.1[k']'hk').extractLsb' (8 * j) 8 :=
  read8_sampleImg_stackWords (sampleStackSpec layout).2.2.2.1
    (List.replicate (sampleStackSpec layout).2.2.1 0#8 ++ (sampleStackSpec layout).2.2.2.2)
    (BitVec.ofNat 64 (sampleStackSpec layout).1)
    (BitVec.ofNat 64 (0x7ffff000 - 0x800000)) 0x800000 hLo
    (by rw [sampleStackSpec_words_length]; exact hHi)

private theorem sampleLoadedState_readU64LE (layout : StackInfoLayout) (k : Nat)
    (hk : k < (sampleStackSpec layout).2.2.2.1.length)
    (hLo : 0x402000 ≤ (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat)
    (hHi : (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat + 8 * 43 < 2 ^ 64) :
    readU64LE (sampleLoadedState layout {}).mem
      (BitVec.ofNat 64 (sampleStackSpec layout).1 + BitVec.ofNat 64 (8 * k)) =
      (sampleStackSpec layout).2.2.2.1[k]'hk :=
  readU64LE_of_words _ _ _ k hk (sampleLoadedState_read8_words layout hLo hHi)

private theorem sampleLoadedState_findAuxv (layout : StackInfoLayout) (tag : BitVec 64)
    (hLo : 0x402000 ≤ (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat)
    (hHi : (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat + 8 * 43 < 2 ^ 64) :
    findAuxv (sampleLoadedState layout {}).mem
      (BitVec.ofNat 64 (sampleStackSpec layout).1) 1 1 tag =
      scanAuxvWords 32 ((sampleStackSpec layout).2.2.2.1.drop 5) tag :=
  findAuxv_of_words _ _ _ tag (sampleLoadedState_read8_words layout hLo hHi)
    (sampleStackSpec_auxv_terminates layout)

theorem stackLayout_linux_vs_qemu :
    (match sampleImg.loadState (sampleInputs (.linux 0)),
           sampleImg.loadState (sampleInputs (.linux 137)),
           sampleImg.loadState (sampleInputs .qemu) with
     | .ok sLin0, .ok sLin137, .ok sQemu =>
       let argvLin0 := readU64LE sLin0.mem (sLin0.sp + 8#64)
       let argvQemu := readU64LE sQemu.mem (sQemu.sp + 8#64)
       let platLin0 := findAuxv sLin0.mem sLin0.sp 1 1 AuxvTag.platform
       let randLin0 := findAuxv sLin0.mem sLin0.sp 1 1 AuxvTag.random
       let randLin137 := findAuxv sLin137.mem sLin137.sp 1 1 AuxvTag.random
       let randQemu := findAuxv sQemu.mem sQemu.sp 1 1 AuxvTag.random
       sLin0.sp.toNat % 16 == 0 &&
       sLin137.sp.toNat % 16 == 0 &&
       sQemu.sp.toNat % 16 == 0 &&
       argvLin0 == argvQemu &&
       (match platLin0, randLin0, randLin137, randQemu with
        | some p0, some r0, some r137, some rq =>
          p0.toNat % 16 == 8 &&
          r0.toNat % 16 == 8 &&
          r137.toNat % 16 == 8 &&
          r0.toNat - r137.toNat == 128 &&
          rq.toNat % 16 == 0
        | _, _, _, _ => false)
     | _, _, _ => false) = true := by
  rw [sampleImg_loadState_ok (.linux 0) {} (by decide) (by decide) rfl rfl,
      sampleImg_loadState_ok (.linux 137) {} (by decide) (by decide) rfl rfl,
      sampleImg_loadState_ok .qemu {} (by decide) (by decide) rfl rfl]
  dsimp only
  rw [sampleLoadedState_sp, sampleLoadedState_sp, sampleLoadedState_sp]
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 (8 * 1) from rfl]
  rw [sampleLoadedState_readU64LE (.linux 0) 1 (by rw [sampleStackSpec_words_length]; omega) (by decide) (by decide),
      sampleLoadedState_readU64LE .qemu 1 (by rw [sampleStackSpec_words_length]; omega) (by decide) (by decide),
      sampleLoadedState_findAuxv (.linux 0) AuxvTag.platform (by decide) (by decide),
      sampleLoadedState_findAuxv (.linux 0) AuxvTag.random (by decide) (by decide),
      sampleLoadedState_findAuxv (.linux 137) AuxvTag.random (by decide) (by decide),
      sampleLoadedState_findAuxv .qemu AuxvTag.random (by decide) (by decide)]
  decide

theorem stackLayout_linux_invalid_shift_rejected :
    (sampleImg.loadState (sampleInputs (.linux 4096))).isOk = false := by
  rw [sampleImg_loadState_eq (sampleInputs (.linux 4096)) rfl rfl]
  decide +kernel

/-! ## 2. Initial `execve` `RLIMIT_AS` / `RLIMIT_DATA` & Stack VMA Sizing -/

private theorem sampleStackRegion_bytes_length (layout : StackInfoLayout) :
    ((sampleStackSpec layout).2.2.2.1.flatMap (Obj.bytesLE 8) ++
      (List.replicate (sampleStackSpec layout).2.2.1 0#8 ++ (sampleStackSpec layout).2.2.2.2)).length =
      344 + (sampleStackSpec layout).2.2.1 + (sampleStackSpec layout).2.1 := by
  simp only [sampleStackSpec, List.length_append, length_flatMap_bytesLE8, List.length_replicate,
    List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil, arm64ElfCfg]
  omega

private theorem sampleLoadedState_mem_perm_of_hi (layout : StackInfoLayout) (rl : ResourceLimits)
    (a : BitVec 64) (hHi : 0x402000 ≤ a.toNat)
    (hOutSr : ¬((a - BitVec.ofNat 64 (sampleStackSpec layout).1).toNat <
      344 + (sampleStackSpec layout).2.2.1 + (sampleStackSpec layout).2.1)) :
    let mappedStackSize := if rl.rlimAs.isSome then
      initialMappedStackBytes (sampleInputs layout rl 0x800000)
        (BitVec.ofNat 64 (sampleStackSpec layout).1).toNat
      else 0x800000
    (sampleLoadedState layout rl).mem.perm a =
      if (a - BitVec.ofNat 64 (0x7ffff000 - mappedStackSize)).toNat < mappedStackSize then
        some Perm.rw
      else none := by
  intro mappedStackSize
  dsimp only [sampleLoadedState]
  let sr : Snapshot.Region :=
    { start := BitVec.ofNat 64 (sampleStackSpec layout).1
      perm := Perm.rw
      bytes := (sampleStackSpec layout).2.2.2.1.flatMap (Obj.bytesLE 8) ++
        (List.replicate (sampleStackSpec layout).2.2.1 0#8 ++ (sampleStackSpec layout).2.2.2.2) }
  let stackBase := BitVec.ofNat 64 (0x7ffff000 - mappedStackSize)
  rw [mem_perm_sampleImg_hi sr stackBase mappedStackSize a hHi]
  have hCell : Snapshot.loadCellAt [sr] a = none :=
    loadCellAt_singleton_none sr a (by rw [sampleStackRegion_bytes_length layout]; exact hOutSr)
  by_cases hIn : (a - stackBase).toNat < mappedStackSize
  · rw [ite_eq_left_iff.mpr (fun h => absurd hIn h)]
    exact perm_mapZero_in _ stackBase a mappedStackSize hIn (by simp only [Mem.perm, hCell])
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hIn), perm_mapZero_out _ stackBase a mappedStackSize hIn]
    simp only [Mem.perm, hCell]

theorem loadState_finite_rlimAs_charges_only_initial_stack :
    (match sampleImg.loadState (sampleInputs (.linux 0) { rlimAs := some (256 * 1024) } 0x800000) with
     | .ok s0 =>
       let initStk := initialMappedStackBytes (sampleInputs (.linux 0) { rlimAs := some (256 * 1024) } 0x800000) s0.sp.toNat
       let mappedBase := BitVec.ofNat 64 (0x7ffff000 - initStk)
       let belowBase := BitVec.ofNat 64 (0x7ffff000 - initStk - 4096)
       s0.os.totalVm == 8192 + initStk &&
       s0.os.dataVm == 4096 &&
       s0.os.dataSegBytes == 4096 &&
       s0.mem.perm mappedBase == some Perm.rw &&
       s0.os.isStackByte mappedBase &&
       s0.mem.perm belowBase == none &&
       !s0.os.isStackByte belowBase
     | .error _ => false) = true := by
  rw [sampleImg_loadState_ok (.linux 0) { rlimAs := some (256 * 1024) } (by decide) (by decide) (by decide) rfl]
  dsimp only
  rw [sampleLoadedState_sp, sampleLoadedState_totalVm, sampleLoadedState_dataVm,
      sampleLoadedState_dataSegBytes, sampleLoadedState_isStackByte, sampleLoadedState_isStackByte,
      sampleLoadedState_mem_perm_of_hi _ _ _ (by decide) (by decide),
      sampleLoadedState_mem_perm_of_hi _ _ _ (by decide) (by decide)]
  decide

theorem loadState_rlimAs_too_small_fails :
    (sampleImg.loadState (sampleInputs (.linux 0) { rlimAs := some (64 * 1024) } 0x800000)).isOk = false := by
  rw [sampleImg_loadState_eq (sampleInputs (.linux 0) { rlimAs := some (64 * 1024) } 0x800000) rfl rfl]
  rw [buildInitialStack_sampleInputs (.linux 0) { rlimAs := some (64 * 1024) } (by decide) (by decide)]
  decide

theorem loadState_rlimData_too_small_fails :
    (sampleImg.loadState (sampleInputs (.linux 0) { rlimData := some 0 } 0x800000)).isOk = false := by
  rw [sampleImg_loadState_eq (sampleInputs (.linux 0) { rlimData := some 0 } 0x800000) rfl rfl]
  rw [buildInitialStack_sampleInputs (.linux 0) { rlimData := some 0 } (by decide) (by decide)]
  decide

theorem loadState_unlimited_rlimAs_maps_full_stack :
    (match sampleImg.loadState (sampleInputs (.linux 0) {} 0x800000) with
     | .ok s0 =>
       let inputs := sampleInputs (.linux 0) {} 0x800000
       let initStk := initialMappedStackBytes inputs s0.sp.toNat
       let bottom := BitVec.ofNat 64 (0x7ffff000 - 0x800000)
       let belowFloor := BitVec.ofNat 64 (s0.os.initStackFloor - 4096)
       s0.mem.perm bottom == some Perm.rw &&
       s0.os.isStackByte bottom &&
       s0.os.initStackFloor == 0x7ffff000 - initStk &&
       s0.os.touchesUnfaultedStack s0.mem belowFloor 4096 &&
       !s0.os.touchesUnfaultedStack s0.mem (BitVec.ofNat 64 s0.os.initStackFloor) 4096
     | .error _ => false) = true := by
  rw [sampleImg_loadState_ok (.linux 0) {} (by decide) (by decide) rfl rfl]
  dsimp only
  unfold AsmCore.LinuxOsState.touchesUnfaultedStack
  dsimp only
  rw [sampleLoadedState_sp, sampleLoadedState_initStackFloor, sampleLoadedState_isStackByte]
  have hT1 : ((BitVec.ofNat 64 (0x7ffff000 - initialMappedStackBytes (sampleInputs (.linux 0) {} 0x800000)
      (BitVec.ofNat 64 (sampleStackSpec (.linux 0)).1).toNat - 4096)).toNat ≥
      0x7ffff000 - initialMappedStackBytes (sampleInputs (.linux 0) {} 0x800000)
      (BitVec.ofNat 64 (sampleStackSpec (.linux 0)).1).toNat || 4096 == 0) = false := by decide
  have hT2 : ((BitVec.ofNat 64 (0x7ffff000 - initialMappedStackBytes (sampleInputs (.linux 0) {} 0x800000)
      (BitVec.ofNat 64 (sampleStackSpec (.linux 0)).1).toNat)).toNat ≥
      0x7ffff000 - initialMappedStackBytes (sampleInputs (.linux 0) {} 0x800000)
      (BitVec.ofNat 64 (sampleStackSpec (.linux 0)).1).toNat || 4096 == 0) = true := by decide
  have hPages : (min ((BitVec.ofNat 64 (0x7ffff000 - initialMappedStackBytes (sampleInputs (.linux 0) {} 0x800000)
      (BitVec.ofNat 64 (sampleStackSpec (.linux 0)).1).toNat - 4096)).toNat + 4096)
      (0x7ffff000 - initialMappedStackBytes (sampleInputs (.linux 0) {} 0x800000)
      (BitVec.ofNat 64 (sampleStackSpec (.linux 0)).1).toNat) -
      (BitVec.ofNat 64 (0x7ffff000 - initialMappedStackBytes (sampleInputs (.linux 0) {} 0x800000)
      (BitVec.ofNat 64 (sampleStackSpec (.linux 0)).1).toNat - 4096)).toNat + 4095) / 4096 = 1 := by decide
  rw [hT1, hT2, hPages]
  simp only [Bool.false_eq_true, ↓reduceIte, List.range_succ, List.range_zero,
    List.nil_append, List.any_cons, List.any_nil, Bool.or_false]
  rw [sampleLoadedState_isStackByte,
      sampleLoadedState_mem_perm_of_hi _ _ _ (by decide) (by decide),
      sampleLoadedState_mem_perm_of_hi _ _ _ (by decide) (by decide)]
  decide

/-! ## 3. `VM_STACK` (`isStackByte`) Accounting Across `mprotect`, `munmap`, `MAP_FIXED` -/

private theorem execMprotect_protNone_4k (m : Memory) (os : LinuxOsState) (addr : BitVec 64)
    (hUntag : untaggedAddr addr = addr)
    (hAddr : addr.toNat % PAGE_SIZE = 0)
    (hVa : addr.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)
    (hNoWrap : addr.toNat + 4096 < 2 ^ 64)
    (hNf : m.allPerm (fun p => !p.frozen) addr 4096 = true)
    (hMap : m.allPerm (·.mapped) addr 4096 = true)
    (hNoStack : os.touchesUnfaultedStack m addr 4096 = false)
    (oldData : Nat) (hOld : m.countDataRw os.isStackByte addr 4096 = oldData) :
    execMprotect (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64) =
      applySyscallResult (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64)
        (AsmCore.SyscallResult.retVal (m.setPermNonFrozen addr 4096 Perm.protNone)
          (os.setVmAccounting os.totalVm (os.dataVm - oldData)) 0#64) := by
  have hArgs : arm64Args (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64) =
      { a0 := addr, a1 := 4096#64, a2 := MMAP_PROT_NONE, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0x7fffe000#64 } := rfl
  have hMem : (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64).mem = m := rfl
  have hOs : (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64).os = os := rfl
  unfold execMprotect execMprotectDirtySpan
  rw [hArgs, hMem, hOs]
  dsimp only
  have hNotRx : (MMAP_PROT_NONE == MMAP_PROT_RX) = false := rfl
  simp only [hNotRx, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  apply congrArg (applySyscallResult _)
  unfold AsmCore.execMprotect AsmCore.execMprotectMapped
  dsimp only
  rw [hUntag]
  have hLen : (4096#64).toNat = 4096 := rfl
  have hAlign : pageAlignUp 4096 = 4096 := rfl
  rw [hLen, hAlign, hAddr, hNoStack, hNf, hMap, hOld]
  simp only [hNoWrap, hVa, decide_true, Bool.not_true, bne_self_eq_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  simp [PAGE_SIZE, MMAP_PROT_NONE, MMAP_PROT_READ, MMAP_PROT_RX]

private theorem execMprotect_protRw_4k (m : Memory) (os : LinuxOsState) (addr : BitVec 64)
    (hUntag : untaggedAddr addr = addr)
    (hAddr : addr.toNat % PAGE_SIZE = 0)
    (hVa : addr.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)
    (hNoWrap : addr.toNat + 4096 < 2 ^ 64)
    (hNf : m.allPerm (fun p => !p.frozen) addr 4096 = true)
    (hMap : m.allPerm (·.mapped) addr 4096 = true)
    (hNoStack : os.touchesUnfaultedStack m addr 4096 = false)
    (oldRw oldData newData : Nat)
    (hRw : m.countRw addr 4096 = oldRw)
    (hOld : m.countDataRw os.isStackByte addr 4096 = oldData)
    (hNew : m.countDataMapped os.isStackByte addr 4096 = newData) :
    execMprotect (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_RW 0#64 0#64 0#64) =
      applySyscallResult (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
        (let needed := 4096 - oldRw
         let dataGrow := newData - oldData
         if decide (dataGrow > 0) && os.rlimitDataExceeded dataGrow then
           AsmCore.SyscallResult.retVal m os (-ENOMEM)
         else if !decide (needed ≤ os.physMemAvail) then
           AsmCore.SyscallResult.oom m os
         else
           AsmCore.SyscallResult.retVal (m.setPermNonFrozen addr 4096 Perm.rw)
             ((os.setPhysMemAvail (os.physMemAvail - needed)).setVmAccounting os.totalVm (os.dataVm + dataGrow)) 0#64) := by
  have hArgs : arm64Args (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_RW 0#64 0#64 0#64) =
      { a0 := addr, a1 := 4096#64, a2 := MMAP_PROT_RW, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0x7fffe000#64 } := rfl
  have hMem : (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_RW 0#64 0#64 0#64).mem = m := rfl
  have hOs : (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_RW 0#64 0#64 0#64).os = os := rfl
  unfold execMprotect execMprotectDirtySpan
  rw [hArgs, hMem, hOs]
  dsimp only
  have hNotRx : (MMAP_PROT_RW == MMAP_PROT_RX) = false := rfl
  simp only [hNotRx, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  apply congrArg (applySyscallResult _)
  unfold AsmCore.execMprotect AsmCore.execMprotectMapped
  dsimp only
  rw [hUntag]
  have hLen : (4096#64).toNat = 4096 := rfl
  have hAlign : pageAlignUp 4096 = 4096 := rfl
  rw [hLen, hAlign, hAddr, hNoStack, hNf, hMap, hRw, hOld, hNew]
  simp only [hNoWrap, hVa, decide_true, Bool.not_true, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  simp [PAGE_SIZE, MMAP_PROT_NONE, MMAP_PROT_READ, MMAP_PROT_RW, MMAP_PROT_RX]

private theorem execMunmap_4k (m : Memory) (os : LinuxOsState) (addr : BitVec 64)
    (hUntag : untaggedAddr addr = addr)
    (hAddr : addr.toNat % PAGE_SIZE = 0)
    (hVa : addr.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)
    (hNf : m.allPerm (fun p => !p.frozen) addr 4096 = true)
    (unmappedTotal unmappedData reclaimed : Nat)
    (hTot : m.countPerm (·.mapped) addr 4096 = unmappedTotal)
    (hData : m.countDataRw os.isStackByte addr 4096 = unmappedData)
    (hRecl : m.countRw addr 4096 = reclaimed) :
    execMunmap (mkSysState m os SYS_MUNMAP addr 4096#64 0#64 0#64 0#64 0#64) =
      applySyscallResult (mkSysState m os SYS_MUNMAP addr 4096#64 0#64 0#64 0#64 0#64)
        (AsmCore.SyscallResult.retVal (m.unmapNonFrozen addr 4096)
          (((os.setPhysMemAvail (os.physMemAvail + reclaimed)).setVmAccounting
            (os.totalVm - unmappedTotal) (os.dataVm - unmappedData)).clearStackRange addr 4096) 0#64) := by
  have hArgs : arm64Args (mkSysState m os SYS_MUNMAP addr 4096#64 0#64 0#64 0#64 0#64) =
      { a0 := addr, a1 := 4096#64, a2 := 0#64, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0x7fffe000#64 } := rfl
  have hMem : (mkSysState m os SYS_MUNMAP addr 4096#64 0#64 0#64 0#64 0#64).mem = m := rfl
  have hOs : (mkSysState m os SYS_MUNMAP addr 4096#64 0#64 0#64 0#64 0#64).os = os := rfl
  unfold execMunmap
  rw [hArgs, hMem, hOs]
  apply congrArg (applySyscallResult _)
  unfold AsmCore.execMunmap
  dsimp only
  rw [hUntag]
  have hLen : (4096#64).toNat = 4096 := rfl
  have hAlign : pageAlignUp 4096 = 4096 := rfl
  rw [hLen, hAlign, hAddr, hNf, hTot, hData, hRecl]
  simp only [hVa, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  simp

theorem vm_stack_mprotect_munmap_accounting :
    let stkPage : BitVec 64 := 0x7fffa000#64
    let m0 := Mem.empty.mapZero stkPage 4096
    let os0 : LinuxOsState :=
      { physMemAvail := 1024 * 1024
        rlimits := { rlimData := some 4096 }
        totalVm := 16384, dataVm := 4096, dataSegBytes := 4096
        isStackByte := fun a => decide (stkPage.toNat ≤ a.toNat ∧ a.toNat < stkPage.toNat + 4096) }
    let sProtNone := execMprotect (mkSysState m0 os0 SYS_MPROTECT stkPage 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64)
    let sProtRw := execMprotect (mkSysState sProtNone.mem sProtNone.os SYS_MPROTECT stkPage 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
    let sUnmap := execMunmap (mkSysState sProtRw.mem sProtRw.os SYS_MUNMAP stkPage 4096#64 0#64 0#64 0#64 0#64)
    (sProtNone.readReg64 .x0 == 0#64 &&
     sProtNone.os.dataVm == 4096 &&
     sProtRw.readReg64 .x0 == 0#64 &&
     sProtRw.os.dataVm == 4096 &&
     sUnmap.readReg64 .x0 == 0#64 &&
     sUnmap.os.totalVm == 12288 &&
     sUnmap.os.dataVm == 4096 &&
     !sUnmap.os.isStackByte stkPage) = true := by
  intro stkPage m0 os0 sProtNone sProtRw sUnmap
  have hM0Perm : ∀ k < 4096, m0.perm (stkPage + BitVec.ofNat 64 k) = some Perm.rw := by
    intro k hk
    exact perm_mapZero_in Mem.empty stkPage _ 4096
      (by rw [sub_add_ofNat_toNat stkPage k (by omega)]; exact hk) rfl
  have hStk : ∀ k < 4096, os0.isStackByte (stkPage + BitVec.ofNat 64 k) = true := by
    intro k hk
    change decide (stkPage.toNat ≤ (stkPage + BitVec.ofNat 64 k).toNat ∧
      (stkPage + BitVec.ofNat 64 k).toNat < stkPage.toNat + 4096) = true
    rw [add_ofNat_toNat stkPage k (by change 0x7fffa000 + k < 2 ^ 64; omega)]
    exact decide_eq_true (by omega)
  have hS1 : sProtNone = applySyscallResult
      (mkSysState m0 os0 SYS_MPROTECT stkPage 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64)
      (AsmCore.SyscallResult.retVal (m0.setPermNonFrozen stkPage 4096 Perm.protNone)
        (os0.setVmAccounting os0.totalVm (os0.dataVm - 0)) 0#64) :=
    execMprotect_protNone_4k m0 os0 stkPage (by decide) (by decide) (by decide) (by decide)
      (allPerm_eq_true_of_forall m0 _ stkPage 4096 fun k hk => by rw [hM0Perm k hk]; rfl)
      (allPerm_eq_true_of_forall m0 _ stkPage 4096 fun k hk => by rw [hM0Perm k hk]; rfl)
      (by decide) 0
      (countDataRw_eq_zero_of_forall m0 os0.isStackByte stkPage 4096 fun k hk => by
        rw [hM0Perm k hk, hStk k hk]; rfl)
  let m1 := m0.setPermNonFrozen stkPage 4096 Perm.protNone
  let os1 := os0.setVmAccounting os0.totalVm (os0.dataVm - 0)
  have hM1Perm : ∀ k < 4096, m1.perm (stkPage + BitVec.ofNat 64 k) = some Perm.protNone := by
    intro k hk
    exact perm_setPermNonFrozen_in m0 stkPage _ 4096 Perm.protNone Perm.rw
      (by rw [sub_add_ofNat_toNat stkPage k (by omega)]; exact hk) (hM0Perm k hk) rfl
  have hS1Mem : sProtNone.mem = m1 := by rw [hS1]; rfl
  have hS1Os : sProtNone.os = os1 := by rw [hS1]; rfl
  have hS2 : sProtRw = applySyscallResult
      (mkSysState m1 os1 SYS_MPROTECT stkPage 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
      (AsmCore.SyscallResult.retVal (m1.setPermNonFrozen stkPage 4096 Perm.rw)
        ((os1.setPhysMemAvail (os1.physMemAvail - (4096 - 0))).setVmAccounting os1.totalVm (os1.dataVm + (0 - 0))) 0#64) := by
    change execMprotect (mkSysState sProtNone.mem sProtNone.os SYS_MPROTECT stkPage 4096#64 MMAP_PROT_RW 0#64 0#64 0#64) = _
    rw [hS1Mem, hS1Os]
    exact execMprotect_protRw_4k m1 os1 stkPage (by decide) (by decide) (by decide) (by decide)
      (allPerm_eq_true_of_forall m1 _ stkPage 4096 fun k hk => by rw [hM1Perm k hk]; rfl)
      (allPerm_eq_true_of_forall m1 _ stkPage 4096 fun k hk => by rw [hM1Perm k hk]; rfl)
      (by decide) 0 0 0
      (countPerm_eq_zero_of_forall m1 _ stkPage 4096 fun k hk => by rw [hM1Perm k hk]; rfl)
      (countDataRw_eq_zero_of_forall m1 os1.isStackByte stkPage 4096 fun k hk => by
        rw [hM1Perm k hk]; rfl)
      (countDataMapped_eq_zero_of_forall m1 os1.isStackByte stkPage 4096 fun k hk => by
        change ((m1.perm _).mapped && !os0.isStackByte _) = false
        rw [hM1Perm k hk, hStk k hk]; rfl)
  let m2 := m1.setPermNonFrozen stkPage 4096 Perm.rw
  let os2 := (os1.setPhysMemAvail (os1.physMemAvail - (4096 - 0))).setVmAccounting os1.totalVm (os1.dataVm + (0 - 0))
  have hM2Perm : ∀ k < 4096, m2.perm (stkPage + BitVec.ofNat 64 k) = some Perm.rw := by
    intro k hk
    exact perm_setPermNonFrozen_in m1 stkPage _ 4096 Perm.rw Perm.protNone
      (by rw [sub_add_ofNat_toNat stkPage k (by omega)]; exact hk) (hM1Perm k hk) rfl
  have hS2Mem : sProtRw.mem = m2 := by rw [hS2]; rfl
  have hS2Os : sProtRw.os = os2 := by rw [hS2]; rfl
  have hS3 : sUnmap = applySyscallResult
      (mkSysState m2 os2 SYS_MUNMAP stkPage 4096#64 0#64 0#64 0#64 0#64)
      (AsmCore.SyscallResult.retVal (m2.unmapNonFrozen stkPage 4096)
        (((os2.setPhysMemAvail (os2.physMemAvail + 4096)).setVmAccounting
          (os2.totalVm - 4096) (os2.dataVm - 0)).clearStackRange stkPage 4096) 0#64) := by
    change execMunmap (mkSysState sProtRw.mem sProtRw.os SYS_MUNMAP stkPage 4096#64 0#64 0#64 0#64 0#64) = _
    rw [hS2Mem, hS2Os]
    exact execMunmap_4k m2 os2 stkPage (by decide) (by decide) (by decide)
      (allPerm_eq_true_of_forall m2 _ stkPage 4096 fun k hk => by rw [hM2Perm k hk]; rfl)
      4096 0 4096
      (countPerm_eq_len_of_forall m2 _ stkPage 4096 fun k hk => by rw [hM2Perm k hk]; rfl)
      (countDataRw_eq_zero_of_forall m2 os2.isStackByte stkPage 4096 fun k hk => by
        have hOs2 : os2.isStackByte = os0.isStackByte := rfl
        rw [hM2Perm k hk, hOs2, hStk k hk]; rfl)
      (countPerm_eq_len_of_forall m2 _ stkPage 4096 fun k hk => by rw [hM2Perm k hk]; rfl)
  rw [hS1, hS2, hS3]
  decide +kernel

theorem vm_stack_map_fixed_accounting :
    let stkPage : BitVec 64 := 0x7fffa000#64
    let m0 := Mem.empty.mapZero stkPage 4096
    let mkOs := fun lim =>
      ({ physMemAvail := 1024 * 1024
         rlimits := { rlimData := some lim }
         totalVm := 16384, dataVm := 4096, dataSegBytes := 4096
         isStackByte := fun a => decide (stkPage.toNat ≤ a.toNat ∧ a.toNat < stkPage.toNat + 4096) } : LinuxOsState)
    -- Overwriting an already-mapped 4 KiB stack page has `size - oldMapped = 0`, matching Linux
    -- `mm/vma.c:2575` (`may_expand_vm(mm, flags, map->pglen - vms->nr_pages)`): succeeds under
    -- `rlimData = 4096` and updates `dataVm` by `size - oldData = +4096`.
    let sOverwriteOk := applySyscallResult (mkSysState m0 (mkOs 4096) SYS_MMAP stkPage 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON_FIXED 0#64 0#64)
      (AsmCore.execMmapAt m0 (mkOs 4096) stkPage 4096 MMAP_PROT_RW (m0.unmapNonFrozen stkPage 4096) 4096 4096 0)
    -- Expanding past the 4 KiB stack page (`size = 8192, oldMapped = 4096`) checks
    -- `dataVm + (size - oldMapped) = 8192 > 4096`, returning `-ENOMEM` under `rlimData = 4096`
    -- and succeeding under `rlimData = 8192`.
    let sExpandFail := applySyscallResult (mkSysState m0 (mkOs 4096) SYS_MMAP stkPage 8192#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON_FIXED 0#64 0#64)
      (AsmCore.execMmapAt m0 (mkOs 4096) stkPage 8192 MMAP_PROT_RW (m0.unmapNonFrozen stkPage 8192) 4096 4096 0)
    let sExpandOk := applySyscallResult (mkSysState m0 (mkOs 8192) SYS_MMAP stkPage 8192#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON_FIXED 0#64 0#64)
      (AsmCore.execMmapAt m0 (mkOs 8192) stkPage 8192 MMAP_PROT_RW (m0.unmapNonFrozen stkPage 8192) 4096 4096 0)
    (m0.countDataRw (mkOs 4096).isStackByte stkPage 4096 == 0 &&
     sOverwriteOk.readReg64 .x0 == stkPage &&
     sOverwriteOk.os.dataVm == 8192 &&
     !sOverwriteOk.os.isStackByte stkPage &&
     sExpandFail.readReg64 .x0 == -ENOMEM &&
     sExpandOk.readReg64 .x0 == stkPage &&
     sExpandOk.os.dataVm == 12288 &&
     !sExpandOk.os.isStackByte stkPage) = true := by
  intro stkPage m0 mkOs sOverwriteOk sExpandFail sExpandOk
  have hDataZero : m0.countDataRw (mkOs 4096).isStackByte stkPage 4096 = 0 :=
    countDataRw_eq_zero_of_forall m0 (mkOs 4096).isStackByte stkPage 4096 fun k hk => by
      have hStk : (mkOs 4096).isStackByte (stkPage + BitVec.ofNat 64 k) = true := by
        change decide (stkPage.toNat ≤ (stkPage + BitVec.ofNat 64 k).toNat ∧
          (stkPage + BitVec.ofNat 64 k).toNat < stkPage.toNat + 4096) = true
        rw [add_ofNat_toNat stkPage k (by change 0x7fffa000 + k < 2 ^ 64; omega)]
        exact decide_eq_true (by omega)
      simp [hStk]
  rw [hDataZero]
  decide

/-! ## 4. `RLIMIT_AS` / `RLIMIT_DATA` Across `mmap`, `munmap`, `brk`, `mprotect` -/

theorem rlimit_brk_and_mmap_enforcement :
    let os0 : LinuxOsState :=
      { brkStart := 0x402000#64, brk := 0x402000#64, physMemAvail := 1024 * 1024
        rlimits := { rlimAs := some 8192, rlimData := some 4096 }
        totalVm := 0, dataVm := 0, dataSegBytes := 4096 }
    let sBrkFail := execBrk (mkSysState Mem.empty os0 SYS_BRK 0x402001#64 0#64 0#64 0#64 0#64 0#64)
    let sMm1 := execMmapAt (mkSysState Mem.empty os0 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64)
      0x20000#64 4096 MMAP_PROT_RW
    let sMm2Fail := execMmapAt sMm1 0x30000#64 4096 MMAP_PROT_RW
    let sMmNone := execMmapAt sMm1 0x30000#64 4096 MMAP_PROT_NONE
    let sMmAsFail := execMmapAt sMmNone 0x40000#64 4096 MMAP_PROT_NONE
    (sBrkFail.readReg64 .x0 == 0x402000#64 &&
     sMm1.readReg64 .x0 == 0x20000#64 &&
     sMm2Fail.readReg64 .x0 == -ENOMEM &&
     sMmNone.readReg64 .x0 == 0x30000#64 &&
     sMmAsFail.readReg64 .x0 == -ENOMEM) = true := by
  decide +kernel

theorem rlimit_mprotect_and_munmap_refund :
    let m0 := ((Mem.empty.mapZero 0x20000#64 4096).mapZero 0x30000#64 4096).setPermNonFrozen 0x30000#64 4096 Perm.protNone
    let os0 : LinuxOsState :=
      { physMemAvail := 1024 * 1024
        rlimits := { rlimAs := some 8192, rlimData := some 4096 }
        totalVm := 8192, dataVm := 4096, dataSegBytes := 0 }
    let sProtFail := execMprotect (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
    let sUnmap := execMunmap (mkSysState m0 os0 SYS_MUNMAP 0x20000#64 4096#64 0#64 0#64 0#64 0#64)
    let sProtOk := execMprotect (mkSysState sUnmap.mem sUnmap.os SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
    (sProtFail.readReg64 .x0 == -ENOMEM &&
     sUnmap.readReg64 .x0 == 0#64 &&
     sUnmap.os.dataVm == 0 &&
     sUnmap.os.totalVm == 4096 &&
     sProtOk.readReg64 .x0 == 0#64 &&
     sProtOk.os.dataVm == 4096 &&
     sProtOk.os.totalVm == 4096) = true := by
  intro m0 os0 sProtFail sUnmap sProtOk
  have hM0_30 : ∀ k < 4096, m0.perm (0x30000#64 + BitVec.ofNat 64 k) = some Perm.protNone := by
    intro k hk
    have hIn30 : ((0x30000#64 + BitVec.ofNat 64 k) - 0x30000#64).toNat < 4096 := by
      rw [sub_add_ofNat_toNat 0x30000#64 k (by omega)]; exact hk
    have hOut20 : ¬(((0x30000#64 + BitVec.ofNat 64 k) - 0x20000#64).toNat < 4096) :=
      sub_toNat_ge_of_disjoint 0x20000#64 0x30000#64 4096 k (by decide) (by change 0x30000 + k < 2 ^ 64; omega)
    have hPre : ((Mem.empty.mapZero 0x20000#64 4096).mapZero 0x30000#64 4096).perm (0x30000#64 + BitVec.ofNat 64 k) = some Perm.rw :=
      perm_mapZero_in _ 0x30000#64 _ 4096 hIn30 (by rw [perm_mapZero_out _ 0x20000#64 _ 4096 hOut20]; rfl)
    exact perm_setPermNonFrozen_in _ 0x30000#64 _ 4096 Perm.protNone Perm.rw hIn30 hPre rfl
  have hM0_20 : ∀ k < 4096, m0.perm (0x20000#64 + BitVec.ofNat 64 k) = some Perm.rw := by
    intro k hk
    have hIn20 : ((0x20000#64 + BitVec.ofNat 64 k) - 0x20000#64).toNat < 4096 := by
      rw [sub_add_ofNat_toNat 0x20000#64 k (by omega)]; exact hk
    have hOut30 : ¬(((0x20000#64 + BitVec.ofNat 64 k) - 0x30000#64).toNat < 4096) :=
      sub_toNat_ge_of_lt 0x30000#64 0x20000#64 4096 k (by change 0x20000 + k < 0x30000; omega) (by decide)
    rw [perm_setPermNonFrozen_out _ 0x30000#64 _ 4096 Perm.protNone hOut30,
        perm_mapZero_out _ 0x30000#64 _ 4096 hOut30]
    exact perm_mapZero_in Mem.empty 0x20000#64 _ 4096 hIn20 rfl
  have hFail : sProtFail = applySyscallResult
      (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
      (AsmCore.SyscallResult.retVal m0 os0 (-ENOMEM)) := by
    change execMprotect (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64) = _
    rw [execMprotect_protRw_4k m0 os0 0x30000#64 (by decide) (by decide) (by decide) (by decide)
      (allPerm_eq_true_of_forall m0 _ 0x30000#64 4096 fun k hk => by rw [hM0_30 k hk]; rfl)
      (allPerm_eq_true_of_forall m0 _ 0x30000#64 4096 fun k hk => by rw [hM0_30 k hk]; rfl)
      (by decide) 0 0 4096
      (countPerm_eq_zero_of_forall m0 _ 0x30000#64 4096 fun k hk => by rw [hM0_30 k hk]; rfl)
      (countDataRw_eq_zero_of_forall m0 os0.isStackByte 0x30000#64 4096 fun k hk => by rw [hM0_30 k hk]; rfl)
      (countDataMapped_eq_len_of_forall m0 os0.isStackByte 0x30000#64 4096 fun k hk => by rw [hM0_30 k hk]; rfl)]
    have hCond : (decide (4096 - 0 > 0) && os0.rlimitDataExceeded (4096 - 0)) = true := by decide
    simp only [hCond, ↓reduceIte]
  have hUnm : sUnmap = applySyscallResult
      (mkSysState m0 os0 SYS_MUNMAP 0x20000#64 4096#64 0#64 0#64 0#64 0#64)
      (AsmCore.SyscallResult.retVal (m0.unmapNonFrozen 0x20000#64 4096)
        (((os0.setPhysMemAvail (os0.physMemAvail + 4096)).setVmAccounting
          (os0.totalVm - 4096) (os0.dataVm - 4096)).clearStackRange 0x20000#64 4096) 0#64) :=
    execMunmap_4k m0 os0 0x20000#64 (by decide) (by decide) (by decide)
      (allPerm_eq_true_of_forall m0 _ 0x20000#64 4096 fun k hk => by rw [hM0_20 k hk]; rfl)
      4096 4096 4096
      (countPerm_eq_len_of_forall m0 _ 0x20000#64 4096 fun k hk => by rw [hM0_20 k hk]; rfl)
      (countDataRw_eq_len_of_forall m0 os0.isStackByte 0x20000#64 4096 fun k hk => by rw [hM0_20 k hk]; rfl)
      (countPerm_eq_len_of_forall m0 _ 0x20000#64 4096 fun k hk => by rw [hM0_20 k hk]; rfl)
  let m1 := m0.unmapNonFrozen 0x20000#64 4096
  let os1 := ((os0.setPhysMemAvail (os0.physMemAvail + 4096)).setVmAccounting
    (os0.totalVm - 4096) (os0.dataVm - 4096)).clearStackRange 0x20000#64 4096
  have hM1_30 : ∀ k < 4096, m1.perm (0x30000#64 + BitVec.ofNat 64 k) = some Perm.protNone := by
    intro k hk
    have hOut20 : ¬(((0x30000#64 + BitVec.ofNat 64 k) - 0x20000#64).toNat < 4096) :=
      sub_toNat_ge_of_disjoint 0x20000#64 0x30000#64 4096 k (by decide) (by change 0x30000 + k < 2 ^ 64; omega)
    rw [perm_unmapNonFrozen_out m0 0x20000#64 _ 4096 hOut20]
    exact hM0_30 k hk
  have hOs1NotStk : ∀ k < 4096, os1.isStackByte (0x30000#64 + BitVec.ofNat 64 k) = false :=
    fun k _ => isStackByte_clearStackRange_false _ 0x20000#64 _ 4096 rfl
  have hUnmMem : sUnmap.mem = m1 := by rw [hUnm]; rfl
  have hUnmOs : sUnmap.os = os1 := by rw [hUnm]; rfl
  have hOk : sProtOk = applySyscallResult
      (mkSysState m1 os1 SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
      (AsmCore.SyscallResult.retVal (m1.setPermNonFrozen 0x30000#64 4096 Perm.rw)
        ((os1.setPhysMemAvail (os1.physMemAvail - (4096 - 0))).setVmAccounting os1.totalVm (os1.dataVm + (4096 - 0))) 0#64) := by
    change execMprotect (mkSysState sUnmap.mem sUnmap.os SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64) = _
    rw [hUnmMem, hUnmOs]
    rw [execMprotect_protRw_4k m1 os1 0x30000#64 (by decide) (by decide) (by decide) (by decide)
      (allPerm_eq_true_of_forall m1 _ 0x30000#64 4096 fun k hk => by rw [hM1_30 k hk]; rfl)
      (allPerm_eq_true_of_forall m1 _ 0x30000#64 4096 fun k hk => by rw [hM1_30 k hk]; rfl)
      (by decide) 0 0 4096
      (countPerm_eq_zero_of_forall m1 _ 0x30000#64 4096 fun k hk => by rw [hM1_30 k hk]; rfl)
      (countDataRw_eq_zero_of_forall m1 os1.isStackByte 0x30000#64 4096 fun k hk => by rw [hM1_30 k hk]; rfl)
      (countDataMapped_eq_len_of_forall m1 os1.isStackByte 0x30000#64 4096 fun k hk => by
        rw [hM1_30 k hk, hOs1NotStk k hk]; rfl)]
    have hC1 : (decide (4096 - 0 > 0) && os1.rlimitDataExceeded (4096 - 0)) = false := by decide
    have hC2 : (!decide (4096 - 0 ≤ os1.physMemAvail)) = false := by decide
    simp only [hC1, hC2, Bool.false_eq_true, ↓reduceIte]
  rw [hFail, hUnm, hOk]
  decide +kernel

/-! ## 5. `RLIMIT_FSIZE` in `write` and `writev` (Short-Write & `SIGXFSZ`) -/

private def mkFileWriteState (lim : Nat) (pos : Nat) (sigMask : BitVec 64)
    (sigxfszHandler : BitVec 64) : State :=
  let fs0 : FsState := ({} : FsState).setFile "out.bin" (some (.file (List.replicate pos 0x41#8)))
  let outIno := (fs0.tree.lookupName (normalizePath "out.bin")).getD 0
  let fs1 := fs0.setFd 3#64 (some { ino := outIno, accMode := .wronly, append := false, offset := pos, kind := .localFile })
  let os0 : LinuxOsState :=
    { fs := fs1
      rlimits := { rlimFsize := some lim }
      sigMask := sigMask }
  let os1 := os0.setSigAction 25#32 { handler := sigxfszHandler, flags := 0#64, restorer := 0#64, mask := 0#64 }
  let m0 := Mem.empty.mapZero 0x20000#64 4096
  let m1 := m0.writeBytes 0x20000#64 (List.replicate 10 0x42#8)
  let m2 := m1.writeBytes 0x20010#64 (List.replicate 10 0x43#8)
  let iovBytes :=
    Obj.bytesLE 8 0x20000#64 ++ Obj.bytesLE 8 10#64 ++
    Obj.bytesLE 8 0x20010#64 ++ Obj.bytesLE 8 10#64
  let m3 := m2.writeBytes 0x20100#64 iovBytes
  mkSysState m3 os1 SYS_WRITE 3#64 0x20000#64 10#64 0#64 0#64 0#64

/-- `write` clamps to `lim - pos` when `pos < lim < pos + count` (no signal). -/
theorem rlimit_fsize_write_clamps :
    let s := mkFileWriteState 7 2 0#64 0#64
    let s' := execWrite s
    (s'.status == .Running && s'.readReg64 .x0 == 5#64) = true := by
  decide +kernel

/-- `writev(fd, [{b0, 10}, {b1, 10}], 2)` at `pos = 0`, `RLIMIT_FSIZE = 10` short-writes `10`
    without raising `SIGXFSZ` or trapping (Linux `generic_write_check_limits` semantics). -/
theorem rlimit_fsize_writev_short_write_no_signal :
    let s0 := mkFileWriteState 10 0 0#64 0#64
    let s := mkSysState s0.mem s0.os SYS_WRITEV 3#64 0x20100#64 2#64 0#64 0#64 0#64
    let s' := execWritev s
    (s'.status == .Running &&
     s'.readReg64 .x0 == 10#64 &&
     s'.os.fs.entries (normalizePath "out.bin") == some (FsEntry.file (List.replicate 10 0x42#8))) = true := by
  decide +kernel

/-- `write` and `writev` at `pos >= lim`:
    - unblocked `SIG_DFL` -> `.Signaled 25#7` (`SIGXFSZ`);
    - unblocked `SIG_IGN` -> `-EFBIG` (`-27`), `.Running`;
    - blocked `SIG_IGN` -> fail-closed `.Exception` (Linux `sig_ignored()` never ignores blocked signals). -/
theorem rlimit_fsize_sigxfsz_dispositions :
    let sDfl := execWrite (mkFileWriteState 10 10 0#64 0#64)
    let sIgn := execWrite (mkFileWriteState 10 10 0#64 1#64)
    let sigxfszBit : BitVec 64 := 1#64 <<< 24
    let sBlockedIgn := execWrite (mkFileWriteState 10 10 sigxfszBit 1#64)
    let s0Wv := mkFileWriteState 10 10 0#64 1#64
    let sWvIgn := execWritev (mkSysState s0Wv.mem s0Wv.os SYS_WRITEV 3#64 0x20100#64 2#64 0#64 0#64 0#64)
    (sDfl.status == .Signaled 25#7 &&
     sIgn.status == .Running &&
     sIgn.readReg64 .x0 == -EFBIG &&
     (match sBlockedIgn.status with | .Exception _ => true | _ => false) &&
     sWvIgn.status == .Running &&
     sWvIgn.readReg64 .x0 == -EFBIG) = true := by
  decide +kernel

/-! ## 6. 8-Bit `exit` / `exit_group` Status Masking -/

theorem exit_masks_to_low_8_bits :
    let s256 := execExit (mkSysState Mem.empty {} SYS_EXIT_GROUP 256#64 0#64 0#64 0#64 0#64 0#64)
    let sHi  := execExit (mkSysState Mem.empty {} SYS_EXIT 0x10000002a#64 0#64 0#64 0#64 0#64 0#64)
    let sNeg := execExit (mkSysState Mem.empty {} SYS_EXIT_GROUP 0xffffffffffffffff#64 0#64 0#64 0#64 0#64 0#64)
    (s256.status == .Exited 0#64 &&
     sHi.status == .Exited 42#64 &&
     sNeg.status == .Exited 255#64) = true := by
  decide +kernel

/-! ## 7. Eager Stack Floor Fail-Closed Guard (`mprotect`/`madvise`), `MAP_FIXED` `oldMapped`, & Multi-Page `mprotect` `RLIMIT_DATA` -/

private theorem execMprotect_unfaulted_4k (m : Memory) (os : LinuxOsState) (addr : BitVec 64)
    (hUntag : untaggedAddr addr = addr)
    (hAddr : addr.toNat % PAGE_SIZE = 0)
    (hVa : addr.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)
    (hNoWrap : addr.toNat + 4096 < 2 ^ 64)
    (hStack : os.touchesUnfaultedStack m addr 4096 = true) :
    execMprotect (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64) =
      applySyscallResult (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64)
        (AsmCore.SyscallResult.trap m os "mprotect on unfaulted eager stack region") := by
  have hArgs : arm64Args (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64) =
      { a0 := addr, a1 := 4096#64, a2 := MMAP_PROT_NONE, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0x7fffe000#64 } := rfl
  have hMem : (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64).mem = m := rfl
  have hOs : (mkSysState m os SYS_MPROTECT addr 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64).os = os := rfl
  unfold execMprotect execMprotectDirtySpan
  rw [hArgs, hMem, hOs]
  dsimp only
  have hNotRx : (MMAP_PROT_NONE == MMAP_PROT_RX) = false := rfl
  simp only [hNotRx, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  apply congrArg (applySyscallResult _)
  unfold AsmCore.execMprotect AsmCore.execMprotectMapped
  dsimp only
  rw [hUntag]
  have hLen : (4096#64).toNat = 4096 := rfl
  have hAlign : pageAlignUp 4096 = 4096 := rfl
  rw [hLen, hAlign, hAddr, hStack]
  simp only [hNoWrap, hVa, decide_true, Bool.not_true, bne_self_eq_false,
    Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  simp [PAGE_SIZE]

private theorem execMadvise_unfaulted_4k (m : Memory) (os : LinuxOsState) (addr : BitVec 64)
    (hUntag : untaggedAddr addr = addr)
    (hAddr : addr.toNat % PAGE_SIZE = 0)
    (hVa : addr.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)
    (hNoWrap : addr.toNat + 4096 < 2 ^ 64)
    (hStack : os.touchesUnfaultedStack m addr 4096 = true) :
    execMadvise (mkSysState m os SYS_MADVISE addr 4096#64 0#64 0#64 0#64 0#64) =
      applySyscallResult (mkSysState m os SYS_MADVISE addr 4096#64 0#64 0#64 0#64 0#64)
        (AsmCore.SyscallResult.trap m os "madvise on unfaulted eager stack region") := by
  have hArgs : arm64Args (mkSysState m os SYS_MADVISE addr 4096#64 0#64 0#64 0#64 0#64) =
      { a0 := addr, a1 := 4096#64, a2 := 0#64, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0x7fffe000#64 } := rfl
  have hMem : (mkSysState m os SYS_MADVISE addr 4096#64 0#64 0#64 0#64 0#64).mem = m := rfl
  have hOs : (mkSysState m os SYS_MADVISE addr 4096#64 0#64 0#64 0#64 0#64).os = os := rfl
  unfold execMadvise liftHandler
  rw [hArgs, hMem, hOs]
  apply congrArg (applySyscallResult _)
  unfold AsmCore.execMadvise
  dsimp only
  rw [hUntag]
  have hLen : (4096#64).toNat = 4096 := rfl
  have hAlign : pageAlignUp 4096 = 4096 := rfl
  rw [hLen, hAlign, hAddr, hStack]
  simp only [hNoWrap, hVa, decide_true, Bool.not_true, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  simp [PAGE_SIZE, MADV_NORMAL, MADV_DONTNEED, MADV_DONTNEED_LOCKED, MADV_FREE, MADV_WIPEONFORK]

private theorem execMadvise_normal_4k (m : Memory) (os : LinuxOsState) (addr : BitVec 64)
    (hUntag : untaggedAddr addr = addr)
    (hAddr : addr.toNat % PAGE_SIZE = 0)
    (hVa : addr.toNat + 4096 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat)
    (hNoWrap : addr.toNat + 4096 < 2 ^ 64)
    (hNoStack : os.touchesUnfaultedStack m addr 4096 = false)
    (hNf : m.allPerm (fun p => !p.frozen) addr 4096 = true)
    (hMap : m.allPerm (·.mapped) addr 4096 = true) :
    execMadvise (mkSysState m os SYS_MADVISE addr 4096#64 0#64 0#64 0#64 0#64) =
      applySyscallResult (mkSysState m os SYS_MADVISE addr 4096#64 0#64 0#64 0#64 0#64)
        (AsmCore.SyscallResult.retVal m os 0#64) := by
  have hArgs : arm64Args (mkSysState m os SYS_MADVISE addr 4096#64 0#64 0#64 0#64 0#64) =
      { a0 := addr, a1 := 4096#64, a2 := 0#64, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0x7fffe000#64 } := rfl
  have hMem : (mkSysState m os SYS_MADVISE addr 4096#64 0#64 0#64 0#64 0#64).mem = m := rfl
  have hOs : (mkSysState m os SYS_MADVISE addr 4096#64 0#64 0#64 0#64 0#64).os = os := rfl
  unfold execMadvise liftHandler
  rw [hArgs, hMem, hOs]
  apply congrArg (applySyscallResult _)
  unfold AsmCore.execMadvise
  dsimp only
  rw [hUntag]
  have hLen : (4096#64).toNat = 4096 := rfl
  have hAlign : pageAlignUp 4096 = 4096 := rfl
  rw [hLen, hAlign, hAddr, hNoStack, hNf, hMap]
  simp only [hNoWrap, hVa, decide_true, Bool.not_true, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  simp [PAGE_SIZE, MADV_NORMAL, MADV_DONTNEED, MADV_DONTNEED_LOCKED, MADV_FREE, MADV_WIPEONFORK]

/-- When `rlimAs = none`, `loadState` records `initStackFloor = stackTop - initStackMapped` and
    `mprotect`/`madvise` touching unfaulted eager stack below `initStackFloor` trap fail-closed,
    while normal stack reads/writes below `initStackFloor` and `mprotect`/`madvise` on
    `[initStackFloor, stackTop)` succeed. -/
theorem eager_stack_floor_mprotect_madvise_fail_closed :
    let stackTop : BitVec 64 := 0x7ffffff00000#64
    let stackBase : Nat := stackTop.toNat - 8 * 1024 * 1024
    let floor : BitVec 64 := stackTop - BitVec.ofNat 64 (4 * PAGE_SIZE)
    let unfaultedPage : BitVec 64 := floor - BitVec.ofNat 64 PAGE_SIZE
    let mappedPage : BitVec 64 := floor
    let m0 := (Mem.empty.mapZero unfaultedPage PAGE_SIZE).mapZero mappedPage PAGE_SIZE
    let os0 : LinuxOsState :=
      { physMemAvail := 1024 * 1024
        isStackByte := fun a => stackBase ≤ a.toNat && a.toNat < stackTop.toNat
        initStackFloor := floor.toNat }
    let sProtUnfaulted := execMprotect (mkSysState m0 os0 SYS_MPROTECT unfaultedPage 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64)
    let sAdvUnfaulted := execMadvise (mkSysState m0 os0 SYS_MADVISE unfaultedPage 4096#64 0#64 0#64 0#64 0#64)
    let sProtMapped := execMprotect (mkSysState m0 os0 SYS_MPROTECT mappedPage 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64)
    let sAdvMapped := execMadvise (mkSysState m0 os0 SYS_MADVISE mappedPage 4096#64 0#64 0#64 0#64 0#64)
    ((match sProtUnfaulted.status with | .Exception _ => true | _ => false) &&
     (match sAdvUnfaulted.status with | .Exception _ => true | _ => false) &&
     m0.canWrite unfaultedPage 8 &&
     sProtMapped.status == .Running && sProtMapped.readReg64 .x0 == 0#64 &&
     sAdvMapped.status == .Running && sAdvMapped.readReg64 .x0 == 0#64) = true := by
  intro stackTop stackBase floor unfaultedPage mappedPage m0 os0 sProtUnfaulted sAdvUnfaulted sProtMapped sAdvMapped
  have hMP : mappedPage.toNat = 0x7fffffefc000 := by decide +kernel
  have hSB : stackBase = 0x7fffff700000 := by decide +kernel
  have hST : stackTop.toNat = 0x7ffffff00000 := by decide +kernel
  have hM0Mapped : ∀ k < 4096, m0.perm (mappedPage + BitVec.ofNat 64 k) = some Perm.rw := by
    intro k hk
    have hIn : ((mappedPage + BitVec.ofNat 64 k) - mappedPage).toNat < PAGE_SIZE := by
      rw [sub_add_ofNat_toNat mappedPage k (by omega)]; exact hk
    have hOut : ¬(((mappedPage + BitVec.ofNat 64 k) - unfaultedPage).toNat < PAGE_SIZE) :=
      sub_toNat_ge_of_disjoint unfaultedPage mappedPage PAGE_SIZE k (by decide) (by omega)
    exact perm_mapZero_in _ mappedPage _ PAGE_SIZE hIn (by rw [perm_mapZero_out _ unfaultedPage _ PAGE_SIZE hOut]; rfl)
  have hMappedStk : ∀ k < 4096, os0.isStackByte (mappedPage + BitVec.ofNat 64 k) = true := by
    intro k hk
    dsimp only [os0]
    rw [add_ofNat_toNat mappedPage k (by omega), hMP, hSB, hST]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hTouchTrue : os0.touchesUnfaultedStack m0 unfaultedPage 4096 = true := by decide +kernel
  have hTouchFalse : os0.touchesUnfaultedStack m0 mappedPage 4096 = false := by decide +kernel
  have hS1 : sProtUnfaulted = applySyscallResult
      (mkSysState m0 os0 SYS_MPROTECT unfaultedPage 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64)
      (AsmCore.SyscallResult.trap m0 os0 "mprotect on unfaulted eager stack region") :=
    execMprotect_unfaulted_4k m0 os0 unfaultedPage (by decide) (by decide) (by decide) (by decide) hTouchTrue
  have hS2 : sAdvUnfaulted = applySyscallResult
      (mkSysState m0 os0 SYS_MADVISE unfaultedPage 4096#64 0#64 0#64 0#64 0#64)
      (AsmCore.SyscallResult.trap m0 os0 "madvise on unfaulted eager stack region") :=
    execMadvise_unfaulted_4k m0 os0 unfaultedPage (by decide) (by decide) (by decide) (by decide) hTouchTrue
  have hNf : m0.allPerm (fun p => !p.frozen) mappedPage 4096 = true :=
    allPerm_eq_true_of_forall m0 _ mappedPage 4096 fun k hk => by rw [hM0Mapped k hk]; rfl
  have hMap : m0.allPerm (·.mapped) mappedPage 4096 = true :=
    allPerm_eq_true_of_forall m0 _ mappedPage 4096 fun k hk => by rw [hM0Mapped k hk]; rfl
  have hS3 : sProtMapped = applySyscallResult
      (mkSysState m0 os0 SYS_MPROTECT mappedPage 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64)
      (AsmCore.SyscallResult.retVal (m0.setPermNonFrozen mappedPage 4096 Perm.protNone)
        (os0.setVmAccounting os0.totalVm (os0.dataVm - 0)) 0#64) :=
    execMprotect_protNone_4k m0 os0 mappedPage (by decide) (by decide) (by decide) (by decide)
      hNf hMap hTouchFalse 0
      (countDataRw_eq_zero_of_forall m0 os0.isStackByte mappedPage 4096 fun k hk => by
        rw [hM0Mapped k hk, hMappedStk k hk]; rfl)
  have hS4 : sAdvMapped = applySyscallResult
      (mkSysState m0 os0 SYS_MADVISE mappedPage 4096#64 0#64 0#64 0#64 0#64)
      (AsmCore.SyscallResult.retVal m0 os0 0#64) :=
    execMadvise_normal_4k m0 os0 mappedPage (by decide) (by decide) (by decide) (by decide)
      hTouchFalse hNf hMap
  rw [hS1, hS2, hS3, hS4]
  decide +kernel

/-- `MAP_FIXED` over an existing `PROT_NONE` mapping subtracts `oldMapped` (not `oldData`) in the
    `RLIMIT_DATA` check (matching Linux `mm/vma.c` `vms.nr_pages`). -/
theorem map_fixed_over_prot_none_uses_oldMapped :
    let m0 := (Mem.empty.mapZero 0x30000#64 4096).setPermNonFrozen 0x30000#64 4096 Perm.protNone
    let os0 : LinuxOsState :=
      { physMemAvail := 1024 * 1024
        rlimits := { rlimData := some 0 }
        totalVm := 4096, dataVm := 0, dataSegBytes := 0 }
    let sFixed := execMmapAt
      (mkSysState m0 os0 SYS_MMAP 0x30000#64 4096#64 MMAP_PROT_RW
        (MMAP_FLAGS_PRIVATE_ANON ||| MAP_FIXED) 0#64 0#64)
      0x30000#64 4096 MMAP_PROT_RW (baseMem := m0.unmapNonFrozen 0x30000#64 4096)
      (reclaimed := 0) (oldMapped := 4096) (oldData := 0)
    (sFixed.status == .Running &&
     sFixed.readReg64 .x0 == 0x30000#64 &&
     sFixed.os.dataVm == 4096) = true := by
  decide +kernel

/-- `mprotect` exceeding `RLIMIT_DATA` returns `-ENOMEM` on a single page (`4096`) and traps
    fail-closed on multi-page ranges (`8192`) where Linux can partially commit earlier VMAs. -/
theorem mprotect_rlimit_data_multipage_traps :
    let m0 := (Mem.empty.mapZero 0x30000#64 8192).setPermNonFrozen 0x30000#64 8192 Perm.protNone
    let os0 : LinuxOsState :=
      { physMemAvail := 1024 * 1024
        rlimits := { rlimData := some 4096 }
        totalVm := 8192, dataVm := 4096, dataSegBytes := 0 }
    let s1Page := execMprotect (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
    let s2Page := execMprotect (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 8192#64 MMAP_PROT_RW 0#64 0#64 0#64)
    (s1Page.status == .Running &&
     s1Page.readReg64 .x0 == -ENOMEM &&
     (match s2Page.status with | .Exception _ => true | _ => false)) = true := by
  intro m0 os0 s1Page s2Page
  have hM0Perm : ∀ k < 8192, m0.perm (0x30000#64 + BitVec.ofNat 64 k) = some Perm.protNone := by
    intro k hk
    have hIn : ((0x30000#64 + BitVec.ofNat 64 k) - 0x30000#64).toNat < 8192 := by
      rw [sub_add_ofNat_toNat 0x30000#64 k (by omega)]; exact hk
    have hPre : (Mem.empty.mapZero 0x30000#64 8192).perm (0x30000#64 + BitVec.ofNat 64 k) = some Perm.rw :=
      perm_mapZero_in Mem.empty 0x30000#64 _ 8192 hIn rfl
    exact perm_setPermNonFrozen_in _ 0x30000#64 _ 8192 Perm.protNone Perm.rw hIn hPre rfl
  have h1 : s1Page = applySyscallResult
      (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
      (AsmCore.SyscallResult.retVal m0 os0 (-ENOMEM)) := by
    change execMprotect (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64) = _
    rw [execMprotect_protRw_4k m0 os0 0x30000#64 (by decide) (by decide) (by decide) (by decide)
      (allPerm_eq_true_of_forall m0 _ 0x30000#64 4096 fun k hk => by rw [hM0Perm k (by omega)]; rfl)
      (allPerm_eq_true_of_forall m0 _ 0x30000#64 4096 fun k hk => by rw [hM0Perm k (by omega)]; rfl)
      (by decide) 0 0 4096
      (countPerm_eq_zero_of_forall m0 _ 0x30000#64 4096 fun k hk => by rw [hM0Perm k (by omega)]; rfl)
      (countDataRw_eq_zero_of_forall m0 os0.isStackByte 0x30000#64 4096 fun k hk => by rw [hM0Perm k (by omega)]; rfl)
      (countDataMapped_eq_len_of_forall m0 os0.isStackByte 0x30000#64 4096 fun k hk => by rw [hM0Perm k (by omega)]; rfl)]
    have hCond : (decide (4096 - 0 > 0) && os0.rlimitDataExceeded (4096 - 0)) = true := by decide
    simp only [hCond, ↓reduceIte]
  have h2 : s2Page = applySyscallResult
      (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 8192#64 MMAP_PROT_RW 0#64 0#64 0#64)
      (AsmCore.SyscallResult.trap m0 os0
        "mprotect multi-page RLIMIT_DATA failure may partially commit earlier VMAs") := by
    change execMprotect (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 8192#64 MMAP_PROT_RW 0#64 0#64 0#64) = _
    have hArgs : arm64Args (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 8192#64 MMAP_PROT_RW 0#64 0#64 0#64) =
        { a0 := 0x30000#64, a1 := 8192#64, a2 := MMAP_PROT_RW, a3 := 0#64, a4 := 0#64, a5 := 0#64, sp := 0x7fffe000#64 } := rfl
    have hMem : (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 8192#64 MMAP_PROT_RW 0#64 0#64 0#64).mem = m0 := rfl
    have hOs : (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 8192#64 MMAP_PROT_RW 0#64 0#64 0#64).os = os0 := rfl
    unfold execMprotect execMprotectDirtySpan
    rw [hArgs, hMem, hOs]
    dsimp only
    have hNotRx : (MMAP_PROT_RW == MMAP_PROT_RX) = false := rfl
    simp only [hNotRx, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (applySyscallResult _)
    unfold AsmCore.execMprotect AsmCore.execMprotectMapped
    dsimp only
    have hUntag : untaggedAddr (0x30000#64 : BitVec 64) = 0x30000#64 := by decide
    have hAddr : (0x30000#64 : BitVec 64).toNat % PAGE_SIZE = 0 := by decide
    have hVa : (0x30000#64 : BitVec 64).toNat + 8192 ≤ (BitVec.ofNat 64 USER_VA_LIMIT).toNat := by decide
    have hNoWrap : (0x30000#64 : BitVec 64).toNat + 8192 < 2 ^ 64 := by decide
    have hNf : m0.allPerm (fun p => !p.frozen) 0x30000#64 8192 = true :=
      allPerm_eq_true_of_forall m0 _ 0x30000#64 8192 fun k hk => by rw [hM0Perm k hk]; rfl
    have hMap : m0.allPerm (·.mapped) 0x30000#64 8192 = true :=
      allPerm_eq_true_of_forall m0 _ 0x30000#64 8192 fun k hk => by rw [hM0Perm k hk]; rfl
    have hNoStack : os0.touchesUnfaultedStack m0 0x30000#64 8192 = false := by decide
    have hRw : m0.countRw 0x30000#64 8192 = 0 :=
      countPerm_eq_zero_of_forall m0 _ 0x30000#64 8192 fun k hk => by rw [hM0Perm k hk]; rfl
    have hOld : m0.countDataRw os0.isStackByte 0x30000#64 8192 = 0 :=
      countDataRw_eq_zero_of_forall m0 os0.isStackByte 0x30000#64 8192 fun k hk => by rw [hM0Perm k hk]; rfl
    have hNew : m0.countDataMapped os0.isStackByte 0x30000#64 8192 = 8192 :=
      countDataMapped_eq_len_of_forall m0 os0.isStackByte 0x30000#64 8192 fun k hk => by rw [hM0Perm k hk]; rfl
    have hLen : (8192#64).toNat = 8192 := rfl
    have hAlign : pageAlignUp 8192 = 8192 := rfl
    rw [hUntag, hLen, hAlign, hAddr, hNoStack, hNf, hMap, hRw, hOld, hNew]
    simp only [hNoWrap, hVa, decide_true, Bool.not_true, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    have hDataLim : os0.rlimitDataExceeded 8192 = true := by decide
    simp [PAGE_SIZE, MMAP_PROT_NONE, MMAP_PROT_READ, MMAP_PROT_RW, MMAP_PROT_RX, hDataLim]
  rw [h1, h2]
  decide +kernel

end Arm64.Testing.Regression.LinuxExecveRlimit
