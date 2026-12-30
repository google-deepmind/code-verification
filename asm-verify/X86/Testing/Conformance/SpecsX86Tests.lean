/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import SpecsX86

/-!
# `SpecsX86` Non-Vacuity, ABI, & Splice-Safety Verification (`X86.Testing.Conformance.SpecsX86Tests`)

Machine-checked conformance and non-vacuity theorems for `SpecsX86.{SepLogic,Core,Linux,Ct}`:
1. **`EnvModel.linuxAlloc` soundness & non-vacuity (`linuxAlloc_step_refines`,
   `linuxAlloc_valid_nonempty`):** every `EnvModel.linuxAlloc` transition refines
   `X86.Step X86.Program.alloc` (and `EnvModel.linuxAllocRand` refines `X86.Step X86.Program.allocRand`),
   and `AllocOracle.Valid` is inhabited (`∃ oracle, AllocOracle.Valid oracle`).
2. **`AllocQuery.ofState` x86-64 syscall ABI & unused-register masking:** verifies `rax`,
   `rdi, rsi, rdx, r10, r8, r9`, and masking of `r8`/`r9` on anonymous `SYS_mmap` (`9`) and
   non-fixed / fixed `SYS_mremap` (`25`).
3. **`CallEnv` / `SysvEntry` / `TotalOnSecrets` realizability & end-to-end `subroutine_ok`:**
   proves `(mxcsrCtrl &&& 0xFFC0#32) = mxcsrCtrl → (mxcsrCtrl &&& 0xFFFF0000#32) = 0#32`, verifies
   both `TotalOnSecrets` and end-to-end `subroutine_ok` (entry, `ret` step, `Returned`,
   `CallingConventionPreserved`, and exclusive return-slot framing `(s0.rsp ↦₆₄ retAddr) ∗ post ∗ R`)
   on a concrete leaf `ret` encoding with 128-byte SysV Red Zone (`stackFrame s0 128`), and rejects
   encodings that pin `retAddr` or `mxcsrCtrl`.
4. **`ByteLoc` splice safety (`overlapsReturnSlot`, `ByteLoc.read?`, `ByteLoc.writeAt?`):**
   verifies rejection of `.gpr .rsp`, rejection of any write overlapping `[entryRsp, entryRsp + 8)`
   modulo `2^64` (including wraparound and writes via `rbp`/`rdi` after `s.rsp` moves), and
   acceptance of adjacent Red Zone / caller-frame writes.
5. **Variable-length `condBranchInfo?` & 1-byte-aligned `EntryInRx` checks.**
-/

set_option autoImplicit false

namespace X86.Testing.Conformance.SpecsX86Tests

open AsmCore (Perm Mem)
open AsmCore.Process X86 X86.Process SpecsX86
open scoped SpecsX86

/-! ## 1. `EnvModel.linuxAlloc` Soundness & Non-Vacuity -/

/-- Every `EnvModel.linuxAlloc` transition is a genuine `X86.Step X86.Program.alloc` step. -/
public theorem linuxAlloc_step_refines {oracle : AllocOracle} {tr : List Effect} {s s' : State}
    (h : EnvModel.linuxAlloc.step oracle tr s s') :
    Step Program.alloc s s' := h.1

/-- Every `EnvModel.linuxAllocRand` transition is a genuine `X86.Step X86.Program.allocRand` step. -/
public theorem linuxAllocRand_step_refines {oracle : AllocOracle} {tr : List Effect} {s s' : State}
    (h : EnvModel.linuxAllocRand.step oracle tr s s') :
    Step Program.allocRand s s' := h.1

private theorem allPerm_of_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.allPerm f addr n = m₂.allPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [Mem.allPerm, hp addr, allPerm_of_perm_eq hp f (addr + 1#64) n]

private theorem countPerm_of_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (f : Option Perm → Bool) (addr : BitVec 64) :
    ∀ n, m₁.countPerm f addr n = m₂.countPerm f addr n
  | 0 => rfl
  | n + 1 => by simp only [Mem.countPerm, hp addr, countPerm_of_perm_eq hp f (addr + 1#64) n]

private theorem countDataRw_of_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (isStack : BitVec 64 → Bool) (addr : BitVec 64) :
    ∀ n, m₁.countDataRw isStack addr n = m₂.countDataRw isStack addr n
  | 0 => rfl
  | n + 1 => by
    simp only [AsmCore.Mem.countDataRw, hp addr, countDataRw_of_perm_eq hp isStack (addr + 1#64) n]

private theorem validMmapAddr_of_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (vaLim : Nat) (base : BitVec 64) (size : Nat) :
    AsmCore.ValidMmapAddr vaLim m₁ base size ↔ AsmCore.ValidMmapAddr vaLim m₂ base size := by
  simp only [AsmCore.ValidMmapAddr, Mem.canMap, allPerm_of_perm_eq hp]

private def queryMem (q : AllocQuery) : Memory :=
  ⟨fun a => (q.perm a).map fun p => (some (p, { anon := q.isAnon a, lazyFree := false }), 0#8)⟩

private def queryOs (q : AllocQuery) : LinuxOsState :=
  { physMemAvail := q.physMemAvail
    rlimits      := q.rlimits
    totalVm      := q.totalVm
    dataVm       := q.dataVm
    isStackByte  := q.isStackByte }

private theorem queryMem_perm (q : AllocQuery) (a : BitVec 64) :
    (queryMem q).perm a = q.perm a := by
  simp only [queryMem, Mem.perm]
  cases q.perm a <;> rfl

private def wrapSvcPost (sPre sRaw : State) : State :=
  ((wrapSvcState sPre sRaw).writeReg64 .rcx 0#64).writeReg64 .r11 0#64

private theorem matches_wrap_apply_ret {sPre : State} (m : Memory) (os : LinuxOsState)
    (v : BitVec 64) :
    (AllocOutcome.ret v).Matches
      (wrapSvcPost sPre (applySyscallResult sPre (.retVal m os v))) := by
  simp [AllocOutcome.Matches, wrapSvcPost, wrapSvcState, applySyscallResult,
    AsmCore.SyscallResult.retVal, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip,
    RegFile.get, RegFile.set]

private theorem matches_wrap_apply_oom (sPre : State) (m : Memory) (os : LinuxOsState) :
    AllocOutcome.oom.Matches (wrapSvcPost sPre (applySyscallResult sPre (.oom m os))) := by
  simp [AllocOutcome.Matches, wrapSvcPost, wrapSvcState, applySyscallResult,
    AsmCore.SyscallResult.oom, CpuState.writeReg64]

private theorem matches_wrap_apply_trap (sPre : State) (m : Memory) (os : LinuxOsState)
    (msg : String) :
    AllocOutcome.trap.Matches (wrapSvcPost sPre (applySyscallResult sPre (.trap m os msg))) := by
  exact ⟨msg, by
    simp [wrapSvcPost, wrapSvcState, applySyscallResult, AsmCore.SyscallResult.trap,
      CpuState.writeReg64]⟩

private def pickMmapAtOutcome (os : LinuxOsState) (base : BitVec 64) (size : Nat)
    (prot : BitVec 64) (reclaimed : Nat := 0) (oldMapped : Nat := 0) (_oldData : Nat := 0) :
    AllocOutcome :=
  if prot == AsmCore.MMAP_PROT_NONE then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
    else .ret base
  else if prot == AsmCore.MMAP_PROT_READ then
    if decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
    else .ret base
  else if (decide (oldMapped < size) && os.rlimitAsExceeded (size - oldMapped)) ||
      os.rlimitDataExceeded (size - oldMapped) then .ret (-AsmCore.ENOMEM)
  else if !decide (size ≤ os.physMemAvail + reclaimed) then .oom
  else .ret base

private theorem matches_execMmapAt (sPre : State) (mem : Memory) (os : LinuxOsState)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory) (reclaimed oldMapped oldData : Nat) :
    (pickMmapAtOutcome os base size prot reclaimed oldMapped oldData).Matches
      (wrapSvcPost sPre (applySyscallResult sPre
        (AsmCore.execMmapAt mem os base size prot baseMem reclaimed oldMapped oldData))) := by
  dsimp only [pickMmapAtOutcome, AsmCore.execMmapAt]
  split
  · split <;> exact matches_wrap_apply_ret ..
  · split
    · split <;> exact matches_wrap_apply_ret ..
    · split
      · exact matches_wrap_apply_ret ..
      · split
        · exact matches_wrap_apply_oom ..
        · exact matches_wrap_apply_ret ..

private theorem matches_pickMmapNonFixed (sPre : State) (mem : Memory) (os osQ : LinuxOsState)
    (hos : ∀ base size prot, pickMmapAtOutcome osQ base size prot = pickMmapAtOutcome os base size prot)
    (m : Memory) (hm : ∀ a, m.perm a = mem.perm a) (vaLim : Nat) (size : Nat) (prot : BitVec 64) :
    ∃ r,
      ((∃ base, AsmCore.ValidMmapAddr vaLim mem base size ∧
          applySyscallResult sPre r =
            applySyscallResult sPre (AsmCore.execMmapAt mem os base size prot)) ∨
       (¬ ∃ base, AsmCore.ValidMmapAddr vaLim mem base size) ∧
          applySyscallResult sPre r =
            applySyscallResult sPre (.oom mem os)) ∧
      (@dite _ (∃ base, AsmCore.ValidMmapAddr vaLim m base size) (Classical.propDecidable _)
        (fun h => pickMmapAtOutcome osQ (Classical.choose h) size prot)
        (fun _ => .oom)).Matches (wrapSvcPost sPre (applySyscallResult sPre r)) := by
  split
  · rename_i hex
    rw [hos]
    exact ⟨_, .inl ⟨Classical.choose hex,
      (validMmapAddr_of_perm_eq hm _ _ _).mp (Classical.choose_spec hex), rfl⟩,
      matches_execMmapAt sPre mem os _ _ _ mem 0 0 0⟩
  · rename_i hex
    exact ⟨_, .inr ⟨fun ⟨b, hb⟩ => hex ⟨b, (validMmapAddr_of_perm_eq hm _ _ _).mpr hb⟩, rfl⟩,
      matches_wrap_apply_oom ..⟩

private theorem syscallPreState_args (len : Nat) (s : State) :
    x86Args (syscallPreState len s) = x86Args s := by
  simp [x86Args, syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]

private theorem syscallPreState_rax (len : Nat) (s : State) :
    (syscallPreState len s).readReg64 .rax = s.readReg64 .rax := by
  simp [syscallPreState, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]

/-- `AllocOracle.Valid` is inhabited on Linux x86-64 (so `EnvModel.linuxAlloc` quantification is
    never vacuous). -/
public theorem linuxAlloc_valid_nonempty : ∃ oracle : AllocOracle, AllocOracle.Valid oracle := by
  let pick : AllocOracle := fun q =>
    if q.nr == __NR_mmap then
      let m := queryMem q
      let len := q.a1.toNat
      let prot := q.a2
      let flags := q.a3
      let vaLim := x86Abi.userVaLimit.toNat
      if (prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE &&
            prot != AsmCore.MMAP_PROT_READ) ||
          !AsmCore.mmapFlagsSupported flags ||
          q.a5 != 0#64 then .trap
      else if len == 0 then .ret (-AsmCore.EINVAL)
      else if !decide (len ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) then .ret (-AsmCore.ENOMEM)
      else if (flags &&& AsmCore.MAP_FIXED_NOREPLACE) != 0#64 then
        let addr := q.a0
        let size := AsmCore.pageAlignUp len
        if !decide (addr.toNat + size ≤ vaLim) then .ret (-AsmCore.ENOMEM)
        else if addr.toNat % AsmCore.PAGE_SIZE != 0 then .ret (-AsmCore.EINVAL)
        else if addr.toNat < AsmCore.MMAP_MIN_ADDR then
          if !m.canMap addr size then .ret (-AsmCore.EPERM)
          else .trap
        else if !m.canMap addr size then .ret (-AsmCore.EEXIST)
        else pickMmapAtOutcome (queryOs q) addr size prot
      else if (flags &&& AsmCore.MAP_FIXED) != 0#64 then
        let addr := q.a0
        let size := AsmCore.pageAlignUp len
        if addr.toNat % AsmCore.PAGE_SIZE != 0 || addr.toNat < AsmCore.MMAP_MIN_ADDR ||
            !decide (addr.toNat + size ≤ vaLim) then .trap
        else if !m.allPerm (fun p => !p.frozen) addr size then .trap
        else
          let oldMapped := m.countPerm (·.mapped) addr size
          let oldData := m.countDataRw q.isStackByte addr size
          let reclaimed := m.countRw addr size
          pickMmapAtOutcome (queryOs q) addr size prot reclaimed oldMapped oldData
      else
        let size := AsmCore.pageAlignUp len
        @dite _ (∃ base, AsmCore.ValidMmapAddr vaLim m base size) (Classical.propDecidable _)
          (fun h =>
            let base := Classical.choose h
            pickMmapAtOutcome (queryOs q) base size prot)
          (fun _ => .oom)
    else
      let oldAddr := x86Abi.untagAddr q.a0
      let oldLen := q.a1.toNat
      let newLen := q.a2.toNat
      let flags := q.a3
      let vaLim := x86Abi.userVaLimit.toNat
      if flags != 0#64 && flags != AsmCore.MREMAP_MAYMOVE then .trap
      else if oldAddr.toNat % AsmCore.PAGE_SIZE != 0 || newLen == 0 ||
          !decide (newLen ≤ vaLim) then .ret (-AsmCore.EINVAL)
      else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) then .trap
      else .ret (-AsmCore.ENOMEM)
  refine ⟨pick, fun tr s hrun halloc => ?_⟩
  unfold isAllocSvc at halloc
  cases hf : Program.alloc.fetchMem s.mem s.rip with
  | none => rw [hf] at halloc; cases halloc
  | some p =>
    rcases p with ⟨inst, len⟩
    rw [hf] at halloc
    cases inst with
    | syscall =>
      simp only [Bool.or_eq_true, beq_iff_eq] at halloc
      have hperm : ∀ a, (queryMem (AllocQuery.ofState tr s)).perm a = s.mem.perm a :=
        fun a => queryMem_perm _ a
      let sPre := syscallPreState len s
      have hPreMem : sPre.mem = s.mem := rfl
      have hPreOs : sPre.os = s.os := rfl
      have hPreArgs : x86Args sPre = x86Args s := syscallPreState_args len s
      have hPreRax : sPre.readReg64 .rax = s.readReg64 .rax := syscallPreState_rax len s
      rcases halloc with hnr | hnr
      · -- __NR_mmap (9)
        have hdisp : Syscall.alloc sPre = execMmapRel sPre := by
          funext s'
          simp only [Syscall.alloc, Syscall.dispatch, hPreRax, hnr]
          rfl
        suffices ∃ r, AsmCore.execMmapRel x86Abi (x86Args s) s.mem s.os
              (fun x => applySyscallResult sPre r = applySyscallResult sPre x) ∧
            (pick (AllocQuery.ofState tr s)).Matches (wrapSvcPost sPre (applySyscallResult sPre r)) by
          rcases this with ⟨r, hr, hm⟩
          refine ⟨wrapSvcPost sPre (applySyscallResult sPre r),
            .exec_svc hrun hf ⟨applySyscallResult sPre r, 0#64, 0#64, ?_, rfl⟩, hm⟩
          change Syscall.alloc sPre _
          rw [hdisp]
          simpa only [execMmapRel, liftRel, hPreArgs, hPreMem, hPreOs] using hr
        generalize hq : AllocQuery.ofState tr s = q
        have hq_nr : q.nr = __NR_mmap := by rw [← hq]; exact hnr
        have hq_a0 : q.a0 = s.readReg64 .rdi := by rw [← hq]; rfl
        have hq_a1 : q.a1 = s.readReg64 .rsi := by rw [← hq]; rfl
        have hq_a2 : q.a2 = s.readReg64 .rdx := by rw [← hq]; rfl
        have hq_a3 : q.a3 = s.readReg64 .r10 := by rw [← hq]; rfl
        have hq_a5 : q.a5 = s.readReg64 .r9 := by
          rw [← hq]; simp only [AllocQuery.ofState, hnr, beq_self_eq_true, ↓reduceIte]
        have hq_stack : q.isStackByte = s.os.isStackByte := by rw [← hq]; rfl
        have hperm' : ∀ a, (queryMem q).perm a = s.mem.perm a := fun a => by
          rw [← hq]; exact queryMem_perm _ a
        have hpick_os : ∀ base size prot rec om od,
            pickMmapAtOutcome (queryOs q) base size prot rec om od =
            pickMmapAtOutcome s.os base size prot rec om od := fun _ _ _ _ _ _ => by
          rw [← hq]; rfl
        dsimp only [pick, AsmCore.execMmapRel, x86Args, x86Abi, id]
        rw [ite_eq_left (by simp [hq_nr]), ← hq_a0, ← hq_a1, ← hq_a2, ← hq_a3, ← hq_a5,
            ← hq_stack]
        by_cases h1 : ((q.a2 != AsmCore.MMAP_PROT_RW &&
            q.a2 != AsmCore.MMAP_PROT_NONE &&
            q.a2 != AsmCore.MMAP_PROT_READ) ||
            !AsmCore.mmapFlagsSupported q.a3 ||
            q.a5 != 0#64) = true
        · simp only [h1, ↓reduceIte]
          exact ⟨_, rfl, matches_wrap_apply_trap ..⟩
        · have h1f := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : (q.a1.toNat == 0) = true
          · simp only [h2, ↓reduceIte]
            exact ⟨_, rfl, matches_wrap_apply_ret ..⟩
          · have h2f := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            by_cases h2b : (!decide (q.a1.toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE)) = true
            · simp only [h2b, ↓reduceIte]
              exact ⟨_, rfl, matches_wrap_apply_ret ..⟩
            · have h2bf := Bool.eq_false_iff.mpr h2b
              simp only [h2bf, Bool.false_eq_true, ↓reduceIte]
              by_cases h3n : ((q.a3 &&& AsmCore.MAP_FIXED_NOREPLACE) != 0#64) = true
              · simp only [h3n, ↓reduceIte]
                by_cases hn2 : (!decide (q.a0.toNat + AsmCore.pageAlignUp q.a1.toNat ≤
                    X86_USER_VA_LIMIT.toNat)) = true
                · simp only [hn2, ↓reduceIte]
                  exact ⟨_, rfl, matches_wrap_apply_ret ..⟩
                · have hn2f := Bool.eq_false_iff.mpr hn2
                  simp only [hn2f, Bool.false_eq_true, ↓reduceIte]
                  by_cases hn1 : (q.a0.toNat % AsmCore.PAGE_SIZE != 0) = true
                  · simp only [hn1, ↓reduceIte]
                    exact ⟨_, rfl, matches_wrap_apply_ret ..⟩
                  · have hn1f := Bool.eq_false_iff.mpr hn1
                    simp only [hn1f, Bool.false_eq_true, ↓reduceIte]
                    have hcm : (queryMem q).canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat) =
                        s.mem.canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat) := by
                      simp only [Mem.canMap, allPerm_of_perm_eq hperm']
                    rw [hcm]
                    by_cases hn3 : q.a0.toNat < AsmCore.MMAP_MIN_ADDR
                    · simp only [hn3, ↓reduceIte]
                      by_cases hn3b : (!s.mem.canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat)) = true
                      · simp only [hn3b, ↓reduceIte]
                        exact ⟨_, Or.inl rfl, matches_wrap_apply_ret ..⟩
                      · have hn3bf := Bool.eq_false_iff.mpr hn3b
                        simp only [hn3bf, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨_, rfl, matches_wrap_apply_trap ..⟩
                    · simp only [hn3, ↓reduceIte]
                      by_cases hn4 : (!s.mem.canMap q.a0 (AsmCore.pageAlignUp q.a1.toNat)) = true
                      · simp only [hn4, ↓reduceIte]
                        exact ⟨_, rfl, matches_wrap_apply_ret ..⟩
                      · have hn4f := Bool.eq_false_iff.mpr hn4
                        simp only [hn4f, Bool.false_eq_true, ↓reduceIte, hpick_os]
                        exact ⟨_, rfl, matches_execMmapAt sPre s.mem s.os ..⟩
              · have h3nf := Bool.eq_false_iff.mpr h3n
                simp only [h3nf, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : ((q.a3 &&& AsmCore.MAP_FIXED) != 0#64) = true
                · simp only [h3, ↓reduceIte]
                  by_cases h4 : (q.a0.toNat % AsmCore.PAGE_SIZE != 0 ||
                      decide (q.a0.toNat < AsmCore.MMAP_MIN_ADDR) ||
                      !decide (q.a0.toNat + AsmCore.pageAlignUp q.a1.toNat ≤
                        X86_USER_VA_LIMIT.toNat)) = true
                  · simp only [h4, ↓reduceIte]
                    exact ⟨_, rfl, matches_wrap_apply_trap ..⟩
                  · have h4f := Bool.eq_false_iff.mpr h4
                    simp only [h4f, Bool.false_eq_true, ↓reduceIte]
                    have hcntEq : (queryMem q).countRw q.a0 (AsmCore.pageAlignUp q.a1.toNat) =
                        s.mem.countRw q.a0 (AsmCore.pageAlignUp q.a1.toNat) :=
                      countPerm_of_perm_eq hperm' _ _ _
                    rw [allPerm_of_perm_eq hperm', hcntEq, countPerm_of_perm_eq hperm',
                        countDataRw_of_perm_eq hperm']
                    by_cases h5 : (!s.mem.allPerm (fun p => !p.frozen) q.a0
                        (AsmCore.pageAlignUp q.a1.toNat)) = true
                    · simp only [h5, ↓reduceIte]
                      exact ⟨_, rfl, matches_wrap_apply_trap ..⟩
                    · have h5f := Bool.eq_false_iff.mpr h5
                      simp only [h5f, Bool.false_eq_true, ↓reduceIte, hpick_os]
                      exact ⟨_, rfl, matches_execMmapAt sPre s.mem s.os ..⟩
                · have h3f := Bool.eq_false_iff.mpr h3
                  simp only [h3f, Bool.false_eq_true, ↓reduceIte]
                  exact matches_pickMmapNonFixed sPre s.mem s.os (queryOs q)
                    (fun b sz p => hpick_os b sz p 0 0 0) (queryMem q) hperm' _ _ _
      · -- __NR_mremap (25)
        have hdisp : Syscall.alloc sPre = execMremapRel sPre := by
          funext s'
          simp only [Syscall.alloc, Syscall.dispatch, hPreRax, hnr]
          rfl
        suffices ∃ r, AsmCore.execMremapRel x86Abi (x86Args s) s.mem s.os
              (fun x => applySyscallResult sPre r = applySyscallResult sPre x) ∧
            (pick (AllocQuery.ofState tr s)).Matches (wrapSvcPost sPre (applySyscallResult sPre r)) by
          rcases this with ⟨r, hr, hm⟩
          refine ⟨wrapSvcPost sPre (applySyscallResult sPre r),
            .exec_svc hrun hf ⟨applySyscallResult sPre r, 0#64, 0#64, ?_, rfl⟩, hm⟩
          change Syscall.alloc sPre _
          rw [hdisp]
          simpa only [execMremapRel, liftRel, hPreArgs, hPreMem, hPreOs] using hr
        dsimp only [pick, AsmCore.execMremapRel, x86Args, AllocQuery.ofState]
        simp only [hnr]
        have hne : (__NR_mremap == __NR_mmap) = false := by decide
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : (s.readReg64 .r10 != 0#64 && s.readReg64 .r10 != AsmCore.MREMAP_MAYMOVE) = true
        · simp only [h1, ↓reduceIte]
          exact ⟨_, rfl, matches_wrap_apply_trap ..⟩
        · have h1f := Bool.eq_false_iff.mpr h1
          simp only [h1f, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : ((x86Abi.untagAddr (s.readReg64 .rdi)).toNat % AsmCore.PAGE_SIZE != 0 ||
              (s.readReg64 .rdx).toNat == 0 ||
              !decide ((s.readReg64 .rdx).toNat ≤ x86Abi.userVaLimit.toNat)) = true
          · simp only [h2, ↓reduceIte]
            exact ⟨_, rfl, matches_wrap_apply_ret ..⟩
          · have h2f := Bool.eq_false_iff.mpr h2
            simp only [h2f, Bool.false_eq_true, ↓reduceIte]
            by_cases h3 : ((s.readReg64 .rsi).toNat == 0 ||
                !decide ((s.readReg64 .rsi).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE)) = true
            · simp only [h3, ↓reduceIte]
              exact ⟨_, rfl, matches_wrap_apply_trap ..⟩
            · have h3f := Bool.eq_false_iff.mpr h3
              simp only [h3f, Bool.false_eq_true, ↓reduceIte]
              exact ⟨_, Or.inl rfl, matches_wrap_apply_ret ..⟩
    | _ => cases halloc

/-! ## 2. `AllocQuery.ofState` x86-64 Syscall ABI & Unused-Register Masking -/

@[expose] public def mkQueryState (nr a0 a1 a2 a3 a4 a5 : BitVec 64) : State :=
  { regs := { rax := nr, rdi := a0, rsi := a1, rdx := a2, r10 := a3, r8 := a4, r9 := a5 }
    os := default }

/-- Anonymous `SYS_mmap` masks dead `r8` (`fd`) to `0#64` while keeping `r9` (`offset`). -/
public theorem allocQuery_mmap_anon_masks_r8 :
    let q := AllocQuery.ofState [] (mkQueryState __NR_mmap 0#64 4096#64 3#64 0x22#64 0xDEADBEEF#64 0x1000#64)
    q.nr = 9#64 ∧ q.a0 = 0#64 ∧ q.a1 = 4096#64 ∧ q.a2 = 3#64 ∧ q.a3 = 0x22#64 ∧
      q.a4 = 0#64 ∧ q.a5 = 0x1000#64 := by
  decide

/-- File-backed `SYS_mmap` (no `MAP_ANONYMOUS`) preserves both `r8` (`fd`) and `r9` (`offset`). -/
public theorem allocQuery_mmap_file_keeps_r8_r9 :
    let q := AllocQuery.ofState [] (mkQueryState __NR_mmap 0#64 4096#64 3#64 0x02#64 5#64 0x2000#64)
    q.nr = 9#64 ∧ q.a4 = 5#64 ∧ q.a5 = 0x2000#64 := by
  decide

/-- Non-fixed `SYS_mremap` masks both `r8` and `r9` to `0#64`; `MREMAP_FIXED` keeps `r8` only. -/
public theorem allocQuery_mremap_masking :
    let q1 := AllocQuery.ofState [] (mkQueryState __NR_mremap 0x10000#64 4096#64 8192#64 1#64 0xCAFE#64 0xBEEF#64)
    let q2 := AllocQuery.ofState [] (mkQueryState __NR_mremap 0x10000#64 4096#64 8192#64 3#64 0x20000#64 0xBEEF#64)
    q1.nr = 25#64 ∧ q1.a4 = 0#64 ∧ q1.a5 = 0#64 ∧
    q2.nr = 25#64 ∧ q2.a4 = 0x20000#64 ∧ q2.a5 = 0#64 := by
  decide

/-! ## 3. `MXCSR` Guard, `CallEnv` Realizability, & `TotalOnSecrets` Checks -/

/-- Any `mxcsrCtrl` satisfying `(mxcsrCtrl &&& 0xFFC0#32) = mxcsrCtrl` automatically clears the
    reserved `MXCSR[31:16]` bits required by `SysvEntry` (`Eval.lean:436` `#GP` guard). -/
public theorem mxcsrCtrl_clears_reserved (mxcsrCtrl : BitVec 32)
    (h : (mxcsrCtrl &&& mxcsrCtrlMask) = mxcsrCtrl) :
    (mxcsrCtrl &&& mxcsrReservedMask) = 0#32 := by
  rw [← h, BitVec.and_assoc]
  have hzero : mxcsrCtrlMask &&& mxcsrReservedMask = 0#32 := by decide
  rw [hzero, BitVec.and_zero]

private theorem reassemble_u64 (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
    v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_append, BitVec.getElem_extractLsb']
  repeat (first
    | (split; first | (rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega) | skip)
    | (rw [BitVec.getLsbD_eq_getElem (by omega)]; congr 1; omega))

private theorem heap_disjoint_of_phys {h₁ h₂ : Heap}
    (hphys : ∀ a, h₁.phys a = none ∨ h₂.phys a = none)
    (ha₁ : ∀ γ, h₁.auth γ = none) (hf₁ : ∀ γ k, h₁.frag γ k = none)
    (ha₂ : ∀ γ, h₂.auth γ = none) :
    h₁.Disjoint h₂ :=
  ⟨fun a => (hphys a).imp id Or.inl, fun γ => Or.inl (ha₁ γ), fun γ k => Or.inl (hf₁ γ k),
   fun γ _ k _ h => by
     rcases h with ⟨h1, _⟩ | ⟨h2, _⟩
     · simp [ha₁] at h1
     · simp [ha₂] at h2⟩

private theorem ghostValid_empty_ghost {h : Heap}
    (ha : ∀ γ, h.auth γ = none) (hf : ∀ γ k, h.frag γ k = none) :
    h.GhostValid :=
  ⟨⟨0, fun γ _ => ⟨ha γ, fun k => hf γ k⟩⟩, fun _ => ⟨0, fun k _ => hf _ k⟩,
   fun γ _ _ _ h1 => by simp [ha] at h1⟩

private theorem sepConj_emp_right_holds {P : SepProp} {h : Heap} (hp : P.holds h) :
    (P ∗ emp).holds h := by
  refine ⟨h, Heap.empty, ?_, ?_, hp, rfl⟩
  · refine ⟨fun _ => Or.inr (Or.inl rfl), fun _ => Or.inr rfl, fun _ _ => Or.inr rfl, ?_⟩
    rintro γ _ k _ (⟨_, h2⟩ | ⟨h1, _⟩)
    · cases h2
    · cases h1
  · cases h with
    | mk p a f =>
      simp only [Heap.union, Heap.empty]
      congr 1
      · funext x; cases p x <;> rfl
      · funext x; cases a x <;> rfl
      · funext x y; cases f x y <;> rfl

private theorem pointsTo64_holds_of_phys (rsp retAddr : BitVec 64) :
    let hRet : Heap :=
      { phys := fun a =>
          if (a - rsp).toNat < 8 then
            some (.rw (retAddr.extractLsb' (8 * (a - rsp).toNat) 8))
          else none }
    (rsp ↦₆₄ retAddr).holds hRet := by
  intro hRet
  let tail (k : Nat) : Heap :=
    { phys := fun a =>
        if k ≤ (a - rsp).toNat ∧ (a - rsp).toNat < 8 then
          some (.rw (retAddr.extractLsb' (8 * (a - rsp).toNat) 8))
        else none }
  have hcons : ∀ (k : Nat) (hk : k < 7),
      (Heap.singleton (rsp + BitVec.ofNat 64 k) (retAddr.extractLsb' (8 * k) 8)).Disjoint
        (tail (k + 1)) ∧
      tail k = (Heap.singleton (rsp + BitVec.ofNat 64 k) (retAddr.extractLsb' (8 * k) 8)).union
        (tail (k + 1)) := by
    intro k hk
    constructor
    · refine heap_disjoint_of_phys (fun a => ?_) (fun _ => rfl) (fun _ _ => rfl)
        (fun _ => rfl)
      by_cases ha : a = rsp + BitVec.ofNat 64 k
      · right; subst ha
        have hsub : ((rsp + BitVec.ofNat 64 k) - rsp).toNat = k := by
          have : (rsp + BitVec.ofNat 64 k) - rsp = BitVec.ofNat 64 k := by
            rw [BitVec.add_comm, BitVec.add_sub_cancel]
          rw [this, BitVec.toNat_ofNat]; omega
        simp only [tail, hsub]
        split <;> first | omega | rfl
      · left; simp [Heap.singleton, ha]
    · simp only [tail, Heap.singleton, Heap.union]
      congr 1
      funext a
      by_cases ha : a = rsp + BitVec.ofNat 64 k
      · subst ha
        have hsub : ((rsp + BitVec.ofNat 64 k) - rsp).toNat = k := by
          have : (rsp + BitVec.ofNat 64 k) - rsp = BitVec.ofNat 64 k := by
            rw [BitVec.add_comm, BitVec.add_sub_cancel]
          rw [this, BitVec.toNat_ofNat]; omega
        simp only [beq_self_eq_true, ↓reduceIte, hsub]
        split <;> first | omega | rfl
      · have hne : (a - rsp).toNat ≠ k := by
          intro heq
          apply ha
          have h1 : a - rsp = BitVec.ofNat 64 k := by
            apply BitVec.eq_of_toNat_eq
            rw [heq, BitVec.toNat_ofNat]; omega
          have h2 : (a - rsp) + rsp = rsp + BitVec.ofNat 64 k := by
            rw [h1, BitVec.add_comm]
          rwa [BitVec.sub_add_cancel] at h2
        have hbeq : (a == rsp + BitVec.ofNat 64 k) = false := beq_false_of_ne ha
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        by_cases h1 : k ≤ (a - rsp).toNat ∧ (a - rsp).toNat < 8
        · have h2 : k + 1 ≤ (a - rsp).toNat ∧ (a - rsp).toNat < 8 := by omega
          simp only [h1, h2]
        · have h2 : ¬ (k + 1 ≤ (a - rsp).toNat ∧ (a - rsp).toNat < 8) := by omega
          simp only [h1, h2]
  have hlast : tail 7 = Heap.singleton (rsp + 7#64) (retAddr.extractLsb' 56 8) := by
    simp only [tail, Heap.singleton]
    congr 1
    funext a
    by_cases ha : a = rsp + 7#64
    · subst ha
      have hsub : ((rsp + 7#64) - rsp).toNat = 7 := by
        have : (rsp + 7#64) - rsp = 7#64 := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
        rw [this]; decide
      simp [hsub]
    · have hne : (a - rsp).toNat ≠ 7 := by
        intro heq; apply ha
        have h1 : a - rsp = 7#64 := BitVec.eq_of_toNat_eq (by rw [heq]; decide)
        have h2 : (a - rsp) + rsp = rsp + 7#64 := by rw [h1, BitVec.add_comm]
        rwa [BitVec.sub_add_cancel] at h2
      have hbeq : (a == rsp + 7#64) = false := beq_false_of_ne ha
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h; omega
      · rfl
  have h0 : hRet = tail 0 := by
    simp only [hRet, tail]
    congr 1; funext a; simp
  rw [h0]
  have ⟨hd0, hu0⟩ := hcons 0 (by omega)
  have ⟨hd1, hu1⟩ := hcons 1 (by omega)
  have ⟨hd2, hu2⟩ := hcons 2 (by omega)
  have ⟨hd3, hu3⟩ := hcons 3 (by omega)
  have ⟨hd4, hu4⟩ := hcons 4 (by omega)
  have ⟨hd5, hu5⟩ := hcons 5 (by omega)
  have ⟨hd6, hu6⟩ := hcons 6 (by omega)
  exact ⟨_, _, hd0, hu0, rfl,
    _, _, hd1, hu1, rfl,
    _, _, hd2, hu2, rfl,
    _, _, hd3, hu3, rfl,
    _, _, hd4, hu4, rfl,
    _, _, hd5, hu5, rfl,
    _, _, hd6, hu6, rfl, hlast⟩

/-- Code-loaded predicate for a concrete 1-byte leaf `ret` (`0xC3`) subroutine at `0x401000`. -/
@[expose] public def leafRetCodeLoaded (m : Memory) : Prop :=
  m.perm 0x401000#64 = some .rx ∧ m.read8 0x401000#64 = 0xC3#8

/-- Concrete leaf `ret` identity encoding (`rax ↦ rax`) claiming the 128-byte SysV Red Zone below
    entry `rsp` (`stackFrame s0 sysvRedZoneBytes` in both `pre` and `post`, disjoint from the
    caller return-address slot `[s0.rsp, s0.rsp + 8)`). -/
@[expose] public def leafRetEnc :
    FnEncoding Unit Unit (fun _ => BitVec 64) (fun _ => BitVec 64) where
  validLayout := fun rsp _ _ => 0x600000#64 ≤ rsp ∧ rsp ≤ 0x700000#64
  pre := fun _ _ s s0 => ⌜s0.readReg64 .rax = s⌝ ∗ stackFrame s0 sysvRedZoneBytes
  post := fun _ _ _ out s0 sf => ⌜sf.readReg64 .rax = out⌝ ∗ stackFrame s0 sysvRedZoneBytes

/-- Concrete positive realizability check: `leafRetEnc` satisfies `TotalOnSecrets` under
    `WellFormedEntry` (proving `SysvEntry`, `CallEnv`, `MXCSR` masking, and exclusive return-slot
    framing `(rsp ↦₆₄ retAddr) ∗ enc.pre ... ∗ R` are mutually consistent and non-vacuous). -/
public theorem totalOnSecrets_leaf_ret_realizable :
    leafRetEnc.TotalOnSecrets .classicCt .noSyscalls leafRetCodeLoaded 0x401000#64 := by
  refine ⟨⟨()⟩, fun _ => ⟨0#64⟩, ⟨(), trivial⟩, ?_, ?_, ?_⟩
  · intro _
    exact ⟨0x680008#64, (), by decide, by dsimp only [leafRetEnc]; decide⟩
  · intro rsp _ _ halign ⟨hlo, hhi⟩
    refine ⟨0#64, 0#64, .baseline, (), by decide, fun retAddr mxcsrCtrl hmx s => ?_⟩
    have hrspLo : 0x600000 ≤ rsp.toNat := hlo
    have hrspHi : rsp.toNat ≤ 0x700000 := hhi
    let m : Memory :=
      ⟨fun a =>
        if a == 0x401000#64 then some (some (.rx, default), 0xC3#8)
        else if (a - rsp).toNat < 8 then
          some (some (.rw, default), retAddr.extractLsb' (8 * (a - rsp).toNat) 8)
        else if InRegion (rsp - 128#64) 128 a then
          some (some (.rw, default), 0#8)
        else none⟩
    let s0 : State :=
      { regs := { rsp := rsp, rax := s }
        rip := 0x401000#64
        rflags := default
        mxcsr := mxcsrCtrl
        fsBase := 0#64
        gsBase := 0#64
        mem := m
        os := default
        status := .Running }
    have hneCodeRet : ∀ a : BitVec 64, (a - rsp).toNat < 8 → a ≠ 0x401000#64 := by
      intro a ha hEq; subst hEq
      have hsub := BitVec.toNat_sub 0x401000#64 rsp
      have h4 : (0x401000#64).toNat = 0x401000 := rfl
      omega
    have hneCodeRz : ∀ a : BitVec 64, InRegion (rsp - 128#64) 128 a → a ≠ 0x401000#64 := by
      intro a ha hEq; subst hEq
      simp only [InRegion] at ha
      have hbase : (rsp - 128#64).toNat = rsp.toNat - 128 := by
        rw [BitVec.toNat_sub]; simp; omega
      have hsub := BitVec.toNat_sub 0x401000#64 (rsp - 128#64)
      have h4 : (0x401000#64).toNat = 0x401000 := rfl
      omega
    have hdisjRetRz : ∀ a : BitVec 64, (a - rsp).toNat < 8 → ¬ InRegion (rsp - 128#64) 128 a := by
      intro a h1 h2
      simp only [InRegion] at h2
      have hbase : (rsp - 128#64).toNat = rsp.toNat - 128 := by
        rw [BitVec.toNat_sub]; simp; omega
      have ha1 : a.toNat = rsp.toNat + (a - rsp).toNat := by
        have h := BitVec.toNat_sub a rsp
        have : a.toNat < 2 ^ 64 := a.isLt
        omega
      have ha2 : (a - (rsp - 128#64)).toNat = a.toNat - (rsp.toNat - 128) := by
        rw [BitVec.toNat_sub, hbase]; omega
      omega
    have hreadRet : ∀ k : Nat, k < 8 →
        m.read8 (rsp + BitVec.ofNat 64 k) = retAddr.extractLsb' (8 * k) 8 := by
      intro k hk
      have hsub : ((rsp + BitVec.ofNat 64 k) - rsp).toNat = k := by
        have : (rsp + BitVec.ofNat 64 k) - rsp = BitVec.ofNat 64 k := by
          rw [BitVec.add_comm, BitVec.add_sub_cancel]
        rw [this, BitVec.toNat_ofNat]; omega
      have hne : (rsp + BitVec.ofNat 64 k == 0x401000#64) = false :=
        beq_false_of_ne (hneCodeRet _ (by omega))
      simp only [m, Mem.read8, hne, Bool.false_eq_true, ↓reduceIte, hsub, hk]
    have hread64 : m.read64 rsp = retAddr := by
      simp only [Mem.read64]
      rw [hreadRet 0 (by omega), hreadRet 1 (by omega), hreadRet 2 (by omega),
          hreadRet 3 (by omega), hreadRet 4 (by omega), hreadRet 5 (by omega),
          hreadRet 6 (by omega), hreadRet 7 (by omega)]
      exact reassemble_u64 retAddr
    have hcode : leafRetCodeLoaded m := by
      simp [leafRetCodeLoaded, m, Mem.perm, Mem.read8]
    have huser : UserVaMapped m := by
      intro a hmap
      simp only [m, Mem.perm] at hmap
      by_cases hc : a = 0x401000#64
      · subst hc; decide
      · have hbc : (a == 0x401000#64) = false := beq_false_of_ne hc
        simp only [hbc, Bool.false_eq_true, ↓reduceIte] at hmap
        by_cases h1 : (a - rsp).toNat < 8
        · have hsub := BitVec.toNat_sub a rsp
          have : a.toNat < 2 ^ 64 := a.isLt
          have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
          omega
        · simp only [h1, ↓reduceIte] at hmap
          by_cases h2 : InRegion (rsp - 128#64) 128 a
          · simp only [InRegion] at h2
            have hbase : (rsp - 128#64).toNat = rsp.toNat - 128 := by
              rw [BitVec.toNat_sub]; simp; omega
            have hsub := BitVec.toNat_sub a (rsp - 128#64)
            have : a.toNat < 2 ^ 64 := a.isLt
            have hlim : X86_USER_VA_LIMIT.toNat = 2 ^ 47 - 4096 := by decide
            omega
          · simp only [h2, ↓reduceIte] at hmap
            cases hmap
    have hwf : WellFormedEntry s0 :=
      ⟨huser,
       ⟨show 0#64 &&& ~~~0#64 = 0#64 by decide,
        show 0#64 &&& ~~~AsmCore.SIGABRT_MASK = 0#64 by decide⟩,
       ⟨rfl, rfl, rfl⟩⟩
    have hsysv : SysvEntry s0 0x401000#64 :=
      ⟨rfl, rfl, halign, rfl, mxcsrCtrl_clears_reserved mxcsrCtrl hmx⟩
    have hcenv : CallEnv.ofState s0 = ⟨rsp, retAddr, 0#64, 0#64, mxcsrCtrl, .baseline⟩ := by
      simp only [CallEnv.ofState, s0, CpuState.readReg64, RegFile.get, hread64, hmx]
    refine ⟨s0, emp, ⟨hsysv, hcenv, trivial, hwf, hcode⟩, rfl, ?_⟩
    let hRet : Heap :=
      { phys := fun a =>
          if (a - rsp).toNat < 8 then
            some (.rw (retAddr.extractLsb' (8 * (a - rsp).toNat) 8))
          else none }
    let hRz : Heap := regionHeap (rsp - 128#64) 128 (Mem.empty : Mem Unit)
    have hdisj : hRet.Disjoint hRz :=
      heap_disjoint_of_phys (fun a => by
        by_cases h1 : (a - rsp).toNat < 8
        · right; simp only [hRz, regionHeap, hdisjRetRz a h1, ↓reduceIte]
        · left; simp only [hRet, h1, ↓reduceIte])
        (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    refine ⟨hRet.union hRz, ?_, ?_⟩
    · refine ⟨hRet, hRz, hdisj, rfl, pointsTo64_holds_of_phys rsp retAddr,
        sepConj_emp_right_holds ?_⟩
      refine ⟨Heap.empty, hRz, ?_, ?_, ⟨rfl, rfl⟩, ⟨Mem.empty, rfl⟩⟩
      · refine heap_disjoint_of_phys (fun _ => Or.inl rfl)
          (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
      · cases hRz; rfl
    · refine ⟨fun a c hc => ?_,
        ghostValid_empty_ghost (fun _ => rfl) (fun _ _ => rfl)⟩
      simp only [Heap.union, hRet, hRz, regionHeap] at hc
      by_cases h1 : (a - rsp).toNat < 8
      · simp only [h1, ↓reduceIte, Option.some.injEq] at hc
        subst hc
        have hbc : (a == 0x401000#64) = false := beq_false_of_ne (hneCodeRet a h1)
        simp only [s0, m, Mem.read8, Mem.perm, Mem.metaReadable, hbc, Bool.false_eq_true, h1,
          ↓reduceIte]
        exact ⟨trivial, trivial, rfl⟩
      · simp only [h1, ↓reduceIte] at hc
        by_cases h2 : InRegion (rsp - 128#64) 128 a
        · simp only [h2, ↓reduceIte, Option.some.injEq] at hc
          subst hc
          have hbc : (a == 0x401000#64) = false := beq_false_of_ne (hneCodeRz a h2)
          simp only [s0, m, Mem.read8, Mem.perm, Mem.metaReadable, Mem.empty, hbc,
            Bool.false_eq_true, h1, h2, ↓reduceIte]
          exact ⟨trivial, trivial, rfl⟩
        · simp only [h2, ↓reduceIte] at hc
          cases hc
  · intro cenv envPub loc _ s₁ R₁ s0₁ _ hentry hpub hsat s₂
    let s0₂ : State := s0₁.writeReg64 .rax s₂
    have hrsp : s0₂.readReg64 .rsp = s0₁.readReg64 .rsp := by
      simp [s0₂, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
    have hrax : s0₂.readReg64 .rax = s₂ := by
      simp [s0₂, CpuState.readReg64, CpuState.writeReg64, RegFile.get, RegFile.set]
    have hcenv₂ : CallEnv.ofState s0₂ = CallEnv.ofState s0₁ := by
      simp only [CallEnv.ofState, hrsp]; rfl
    have hsysv₂ : SysvEntry s0₂ 0x401000#64 := by
      rcases hentry.1 with ⟨h1, h2, h3, h4, h5⟩
      exact ⟨h1, h2, by rwa [hrsp], h4, h5⟩
    have hentry₂ : CtEntryOk .classicCt leafRetCodeLoaded 0x401000#64 WellFormedEntry cenv s0₂ :=
      ⟨hsysv₂, by rw [hcenv₂]; exact hentry.2.1, trivial, hentry.2.2.2.1, hentry.2.2.2.2⟩
    refine ⟨s0₂, R₁, hentry₂, rfl, ?_⟩
    rcases hsat with ⟨h, ⟨h1, h2, hd12, hu12, hret, ⟨h3, h4, hd34, hu34,
      ⟨h5, h6, hd56, hu56, ⟨he5, _⟩, hrz⟩, hR⟩⟩, hmat⟩
    exact ⟨h, ⟨h1, h2, hd12, hu12, hret, ⟨h3, h4, hd34, hu34,
      ⟨h5, h6, hd56, hu56, ⟨he5, hrax⟩, by simpa only [stackFrame, hrsp] using hrz⟩, hR⟩⟩, hmat⟩

private theorem pointsTo64_readOpSize {a v : BitVec 64} {Q : SepProp} {m : Memory}
    (hsat : m ⊨ (a ↦₆₄ v) ∗ Q) :
    readOpSize m .Q64 a = some v := by
  rcases hsat with ⟨h, ⟨hret, hq, _, rfl, hp, _⟩, hm⟩
  rcases hp with ⟨_, _, _, rfl, rfl,
    _, _, _, rfl, rfl,
    _, _, _, rfl, rfl,
    _, _, _, rfl, rfl,
    _, _, _, rfl, rfl,
    _, _, _, rfl, rfl,
    _, _, _, rfl, rfl, rfl⟩
  have hmatch : ∀ (k : Nat) (b : BitVec 8),
      (((Heap.singleton (a + 0#64) (v.extractLsb' 0 8)).union
        ((Heap.singleton (a + 1#64) (v.extractLsb' 8 8)).union
          ((Heap.singleton (a + 2#64) (v.extractLsb' 16 8)).union
            ((Heap.singleton (a + 3#64) (v.extractLsb' 24 8)).union
              ((Heap.singleton (a + 4#64) (v.extractLsb' 32 8)).union
                ((Heap.singleton (a + 5#64) (v.extractLsb' 40 8)).union
                  ((Heap.singleton (a + 6#64) (v.extractLsb' 48 8)).union
                    (Heap.singleton (a + 7#64) (v.extractLsb' 56 8))))))))).union hq).phys
        (a + BitVec.ofNat 64 k) = some (.rw b) →
      m.read8 (a + BitVec.ofNat 64 k) = b ∧
      m.perm (a + BitVec.ofNat 64 k) = some Perm.rw ∧
      m.metaReadable (a + BitVec.ofNat 64 k) = true :=
    fun k b hphys => hm.1 (a + BitVec.ofNat 64 k) (.rw b) hphys
  have hb0 := hmatch 0 (v.extractLsb' 0 8) (by simp [Heap.union, Heap.singleton])
  have hb1 := hmatch 1 (v.extractLsb' 8 8) (by simp [Heap.union, Heap.singleton])
  have hb2 := hmatch 2 (v.extractLsb' 16 8) (by simp [Heap.union, Heap.singleton])
  have hb3 := hmatch 3 (v.extractLsb' 24 8) (by simp [Heap.union, Heap.singleton])
  have hb4 := hmatch 4 (v.extractLsb' 32 8) (by simp [Heap.union, Heap.singleton])
  have hb5 := hmatch 5 (v.extractLsb' 40 8) (by simp [Heap.union, Heap.singleton])
  have hb6 := hmatch 6 (v.extractLsb' 48 8) (by simp [Heap.union, Heap.singleton])
  have hb7 := hmatch 7 (v.extractLsb' 56 8) (by simp [Heap.union, Heap.singleton])
  have hcan : m.canRead a 8 = true := by
    have hadd : ∀ n : Nat, a + BitVec.ofNat 64 n + 1#64 = a + BitVec.ofNat 64 (n + 1) := by
      intro n
      rw [BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h0' : a = a + 0#64 := (BitVec.add_zero a).symm
    have h2' : a + 1#64 + 1#64 = a + 2#64 := hadd 1
    have h3' : a + 1#64 + 1#64 + 1#64 = a + 3#64 := by rw [h2']; exact hadd 2
    have h4' : a + 1#64 + 1#64 + 1#64 + 1#64 = a + 4#64 := by rw [h3']; exact hadd 3
    have h5' : a + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = a + 5#64 := by rw [h4']; exact hadd 4
    have h6' : a + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = a + 6#64 := by rw [h5']; exact hadd 5
    have h7' : a + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 + 1#64 = a + 7#64 := by rw [h6']; exact hadd 6
    simp only [Mem.canRead, Mem.allPerm, Mem.allMetaReadable, Bool.and_eq_true]
    rw [h7', h6', h5', h4', h3', h2']
    have hp0 : m.perm a = some Perm.rw := by rw [h0']; exact hb0.2.1
    have hr0 : m.metaReadable a = true := by rw [h0']; exact hb0.2.2
    simp [hp0, hr0, hb1.2.1, hb1.2.2, hb2.2.1, hb2.2.2, hb3.2.1, hb3.2.2,
      hb4.2.1, hb4.2.2, hb5.2.1, hb5.2.2, hb6.2.1, hb6.2.2, hb7.2.1, hb7.2.2]
    rfl
  simp only [readOpSize, OpSize.bytes, hcan, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Mem.read64, hb0.1, hb1.1, hb2.1, hb3.1, hb4.1, hb5.1, hb6.1, hb7.1, reassemble_u64]

private theorem regFile_eq_of_agreeExceptMask_zero {r1 r2 : RegFile}
    (h : RegFile.agreeExceptMask 0#16 0#16 r1 r2) : r1 = r2 := by
  have hget : ∀ r : Reg64, r1.get r = r2.get r := fun r => by
    have hr := h r (by cases r <;> rfl)
    have hhi : (0#16 : BitVec 16).getLsbD r.toNat = false := by cases r <;> rfl
    simpa [hhi] using hr
  cases r1; cases r2
  have h0 := hget .rax; have h1 := hget .rcx; have h2 := hget .rdx; have h3 := hget .rbx
  have h4 := hget .rsp; have h5 := hget .rbp; have h6 := hget .rsi; have h7 := hget .rdi
  have h8 := hget .r8; have h9 := hget .r9; have h10 := hget .r10; have h11 := hget .r11
  have h12 := hget .r12; have h13 := hget .r13; have h14 := hget .r14; have h15 := hget .r15
  simp only [RegFile.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rfl

private theorem rflags_eq_of_agreeExcept_empty {f1 f2 : RFlags}
    (h : RFlags.agreeExcept {} f1 f2) : f1 = f2 := by
  cases f1; cases f2
  simp only [RFlags.agreeExcept] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  rw [h1 trivial, h2 trivial, h3 trivial, h4 trivial, h5 trivial, h6 trivial, h7]

private theorem agrees_pure_self (s : State) : (EvalResult.pure s).Agrees s := by
  refine ⟨fun _ _ => by split <;> rfl, rfl, rfl, rfl, rfl,
    ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem agrees_pure_eq {s s' : State} (h : (EvalResult.pure s).Agrees s') : s' = s := by
  simp only [EvalResult.Agrees, EvalResult.pure] at h
  have hr : s.regs = s'.regs := regFile_eq_of_agreeExceptMask_zero h.1
  have hf : s.rflags = s'.rflags := rflags_eq_of_agreeExcept_empty h.2.2.2.2.2.1
  cases s; cases s'
  simp_all

private theorem fetchMem_ret_of_codeLoaded {m : Memory} (hcode : leafRetCodeLoaded m) :
    Program.pureMem.fetchMem m 0x401000#64 = some (.ret 0#16, 1) := by
  have hex : (m.perm 0x401000#64).x = true := by rw [hcode.1]; rfl
  have hcan : m.canExec 0x401000#64 1 = true := by
    simp [Mem.canExec, Mem.allPerm, hex]
  have hdec : ∀ rest : List (BitVec 8), decode (0xC3#8 :: rest) = some (.ret 0#16, 1) := fun _ => rfl
  have hrb : ∃ rest, readExecBytes m 0x401000#64 15 = 0xC3#8 :: rest :=
    ⟨readExecBytes m (0x401000#64 + 1#64) 14, by
      rw [readExecBytes]; simp only [hex, ↓reduceIte, hcode.2]⟩
  rcases hrb with ⟨rest, hrb⟩
  have hext : Program.pureMem.externAt? 0x401000#64 = none := rfl
  unfold CpuProgram.fetchMem
  rw [hext]
  dsimp only [Option.isSome, fetchInst]
  rw [hrb, hdec rest]
  dsimp only
  rw [hcan]
  rfl

/-- End-to-end `subroutine_ok` smoke proof for `leafRetEnc` on a 1-byte `ret` (`0xC3`) under
    `Program.pureMem`, jointly verifying `SysvEntry`, `WellFormedEntry`, `Step`, `Returned`,
    `CallingConventionPreserved` (6 callee-saved GPRs, `fsBase`, `gsBase`, `df = false`,
    `MXCSR[15:6]`, and `MXCSR[31:16] = 0`), and exclusive return-slot framing
    `(s0.readReg64 .rsp ↦₆₄ retAddr) ∗ spec.post ... ∗ R`. -/
public theorem leafRetEnc_subroutine_ok :
    subroutine_ok leafRetCodeLoaded 0x401000#64 (leafRetEnc.toSpec fun _ s => s) := by
  intro retAddr x R s0 hsysv _ hcode hsat
  rcases x with ⟨loc, p, s⟩
  have hrip : s0.rip = 0x401000#64 := hsysv.1
  have hrun : s0.status = .Running := hsysv.2.1
  have hdf : s0.rflags.df = false := hsysv.2.2.2.1
  have hmxRes : (s0.mxcsr &&& mxcsrReservedMask) = 0#32 := hsysv.2.2.2.2
  have hfetch : Program.pureMem.fetchMem s0.mem s0.rip = some (.ret 0#16, 1) := by
    rw [hrip]; exact fetchMem_ret_of_codeLoaded hcode
  have hread : readOpSize s0.mem .Q64 (s0.readReg64 .rsp) = some retAddr :=
    pointsTo64_readOpSize hsat
  let sf : State := (s0.writeReg64 .rsp (s0.readReg64 .rsp + 8#64)).setRip retAddr
  have heval : execInstPure (.ret 0#16) 1 s0 = EvalResult.pure sf := by
    dsimp only [execInstPure, execInstWithSvc]
    simp only [hread, sf]
    congr 2
    simp
  refine .step hrun ⟨sf, .exec hrun hfetch (by decide) (Or.inl rfl) (heval ▸ agrees_pure_self sf)⟩ ?_
  intro s' hstep
  have hEq : s' = sf := by
    cases hstep with
    | exec _ hf' _ _ ha =>
        rw [hfetch] at hf'
        cases hf'
        rw [heval] at ha
        exact agrees_pure_eq ha
    | exec_nondet _ hf' hn _ => rw [hfetch] at hf'; cases hf'; cases hn
    | exec_svc _ hf' _ => rw [hfetch] at hf'; cases hf'
    | halt_unmapped _ hf' _ => rw [hfetch] at hf'; cases hf'
    | extern _ hext _ =>
        simp [Program.pureMem, Program.pureWithSvc, CpuProgram.ofSvc, CpuProgram.externAt?,
          CpuProgram.hookAtOff?] at hext
    | extern_fault _ hext _ =>
        simp [Program.pureMem, Program.pureWithSvc, CpuProgram.ofSvc, CpuProgram.externAt?,
          CpuProgram.hookAtOff?] at hext
  subst hEq
  apply StepReaches.here
  left
  have hsfRsp : sf.readReg64 .rsp = s0.readReg64 .rsp + 8#64 := by
    simp [sf, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, RegFile.get, RegFile.set]
  have hsfRax : sf.readReg64 .rax = s0.readReg64 .rax := by
    simp [sf, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, RegFile.get, RegFile.set]
  have hcc : CallingConventionPreservedWith .sysv s0 sf := by
    refine ⟨⟨hsfRsp, ?_, rfl, rfl, hdf, rfl, hmxRes⟩, trivial⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [sf, CpuState.readReg64, CpuState.writeReg64, CpuState.setRip, RegFile.get, RegFile.set]
  refine ⟨⟨rfl, hsfRsp, hrun⟩, hcc, ?_⟩
  rcases hsat with ⟨h, ⟨h1, h2, hd12, hu12, hret, ⟨h3, h4, hd34, hu34,
    ⟨h5, h6, hd56, hu56, ⟨he5, hrax⟩, hrz⟩, hR⟩⟩, hmat⟩
  exact ⟨h, ⟨h1, h2, hd12, hu12, hret, ⟨h3, h4, hd34, hu34,
    ⟨h5, h6, hd56, hu56, ⟨he5, by rw [hsfRax, hrax]⟩, hrz⟩, hR⟩⟩, hmat⟩

/-- `TotalOnSecrets` rejects an encoding whose `pre` pins `retAddr` to a fixed constant. -/
public theorem totalOnSecrets_rejects_pinned_retAddr (codeLoaded : Memory → Prop)
    (entry_rip : BitVec 64) :
    let enc : FnEncoding Unit Unit (fun _ => Unit) (fun _ => Unit) :=
      { pre := fun _ _ _ s0 => ⌜s0.mem.read64 (s0.readReg64 .rsp) = 0x400000#64⌝
        post := fun _ _ _ _ _ _ => emp }
    ¬ enc.TotalOnSecrets .classicCt .noSyscalls codeLoaded entry_rip := by
  intro enc htot
  rcases htot with ⟨_, _, _, hex, hall, _⟩
  rcases hex () with ⟨rsp, loc, halign, hvalid⟩
  rcases hall rsp loc () halign hvalid with ⟨fsBase, gsBase, cpu, envPub, _, hall⟩
  rcases hall 0x500000#64 0x1F80#32 (by decide) () with ⟨s0, R, hentry, _, hsat⟩
  rcases hsat with ⟨h, ⟨h1, h2, _, _, _, ⟨h3, h4, _, _, ⟨_, hpin⟩, _⟩⟩, _⟩
  have hret : s0.mem.read64 (s0.readReg64 .rsp) = 0x500000#64 := by
    have := congrArg CallEnv.retAddr hentry.2.1
    exact this
  rw [hret] at hpin
  exact absurd hpin (by decide)

/-- `TotalOnSecrets` rejects an encoding whose `pre` pins `mxcsrCtrl` to a fixed constant. -/
public theorem totalOnSecrets_rejects_pinned_mxcsrCtrl (codeLoaded : Memory → Prop)
    (entry_rip : BitVec 64) :
    let enc : FnEncoding Unit Unit (fun _ => Unit) (fun _ => Unit) :=
      { pre := fun _ _ _ s0 => ⌜(s0.mxcsr &&& mxcsrCtrlMask) = 0x1F80#32⌝
        post := fun _ _ _ _ _ _ => emp }
    ¬ enc.TotalOnSecrets .classicCt .noSyscalls codeLoaded entry_rip := by
  intro enc htot
  rcases htot with ⟨_, _, _, hex, hall, _⟩
  rcases hex () with ⟨rsp, loc, halign, hvalid⟩
  rcases hall rsp loc () halign hvalid with ⟨fsBase, gsBase, cpu, envPub, _, hall⟩
  rcases hall 0x500000#64 0x0000#32 (by decide) () with ⟨s0, R, hentry, _, hsat⟩
  rcases hsat with ⟨h, ⟨h1, h2, _, _, _, ⟨h3, h4, _, _, ⟨_, hpin⟩, _⟩⟩, _⟩
  have hmx : (s0.mxcsr &&& mxcsrCtrlMask) = 0x0000#32 := by
    have := congrArg CallEnv.mxcsrCtrl hentry.2.1
    exact this
  rw [hmx] at hpin
  exact absurd hpin (by decide)

/-- `TotalOnSecrets` rejects an encoding with an empty public input domain (`Pub = PEmpty`). -/
public theorem totalOnSecrets_rejects_empty_pub (codeLoaded : Memory → Prop)
    (entry_rip : BitVec 64) :
    let enc : FnEncoding Unit PEmpty (fun _ => Unit) (fun _ => Unit) :=
      { pre := fun _ _ _ _ => emp
        post := fun _ _ _ _ _ _ => emp }
    ¬ enc.TotalOnSecrets .classicCt .noSyscalls codeLoaded entry_rip := by
  intro enc htot
  rcases htot.1 with ⟨p⟩
  exact p.elim

/-- `TotalOnSecrets` rejects an encoding with an empty secret fiber (`Sec p₀ = PEmpty`). -/
public theorem totalOnSecrets_rejects_empty_sec (codeLoaded : Memory → Prop)
    (entry_rip : BitVec 64) :
    let enc : FnEncoding Unit Unit (fun _ => PEmpty) (fun _ => Unit) :=
      { pre := fun _ _ _ _ => emp
        post := fun _ _ _ _ _ _ => emp }
    ¬ enc.TotalOnSecrets .classicCt .noSyscalls codeLoaded entry_rip := by
  intro enc htot
  rcases htot.2.1 () with ⟨s⟩
  exact s.elim

/-- `TotalOnSecrets` rejects an `EnvModel` whose `Valid` predicate is unsatisfiable. -/
public theorem totalOnSecrets_rejects_unsat_envValid (codeLoaded : Memory → Prop)
    (entry_rip : BitVec 64) :
    let unsatEnv : EnvModel :=
      { Oracle := Unit
        Valid := fun _ => False
        PubState := Unit
        pubState := fun _ => ()
        prog := Program.noSyscalls
        step := fun _ _ s s' => Step Program.noSyscalls s s' }
    let enc : FnEncoding Unit Unit (fun _ => Unit) (fun _ => Unit) :=
      { pre := fun _ _ _ _ => emp
        post := fun _ _ _ _ _ _ => emp }
    ¬ enc.TotalOnSecrets .classicCt unsatEnv codeLoaded entry_rip := by
  intro unsatEnv enc htot
  rcases htot.2.2.1 with ⟨_, hfalse⟩
  exact hfalse

/-! ## 4. `ByteLoc` Splice Safety (`overlapsReturnSlot`, `.gpr .rsp`, & `entryRsp`) -/

/-- `ByteLoc.read?` and `ByteLoc.writeAt?` reject `.gpr .rsp`. -/
public theorem byteLoc_rejects_gpr_rsp (s : State) (entryRsp : BitVec 64) :
    ByteLoc.read? s (.gpr .rsp) 8 = none ∧
    ByteLoc.writeAt? entryRsp s s (.gpr .rsp) [0#8] = none := by
  exact ⟨rfl, rfl⟩

/-- `overlapsReturnSlot` detects every overlapping range mod `2^64` (including wraparound and
    partial overlaps) while permitting adjacent Red Zone `[entryRsp - 128, entryRsp)` and
    caller-frame `[entryRsp + 8, ...)` writes. -/
public theorem overlapsReturnSlot_boundary_checks :
    overlapsReturnSlot 0x700008#64 0x700008#64 8 = true ∧
    overlapsReturnSlot 0x700008#64 0x700004#64 8 = true ∧
    overlapsReturnSlot 0x700008#64 0x70000F#64 1 = true ∧
    overlapsReturnSlot 0x700008#64 0x700000#64 9 = true ∧
    overlapsReturnSlot 0xFFFFFFFFFFFFFFFC#64 0x0000000000000002#64 4 = true ∧
    overlapsReturnSlot 0x700008#64 0x6FFF88#64 128 = false ∧
    overlapsReturnSlot 0x700008#64 0x700000#64 8 = false ∧
    overlapsReturnSlot 0x700008#64 0x700010#64 8 = false ∧
    overlapsReturnSlot 0x700008#64 0x700008#64 0 = false := by
  decide

/-- `ByteLoc.writeAt?` rejects overwriting `[entryRsp, entryRsp + 8)` via an unrelated base
    register (`rbp`) even after the callee has decremented `s.rsp`, while allowing a Red Zone
    write at `[entryRsp - 8, entryRsp)`. -/
public theorem byteLoc_writeAt_guards_entryRsp_across_bases :
    let entryRsp : BitVec 64 := 0x700008#64
    let m : Memory := (AsmCore.Mem.empty.mapFresh 0x6FFF88#64 256 Perm.rw)
    let s : State :=
      { regs := { rsp := entryRsp - 64#64, rbp := entryRsp - 4#64 }
        mem := m
        os := default }
    ByteLoc.writeAt? entryRsp s s (.memReg .rbp 0#64) [1#8, 2#8, 3#8, 4#8, 5#8] = none ∧
    (ByteLoc.writeAt? entryRsp s s (.memReg .rsp 56#64) [1#8, 2#8, 3#8, 4#8, 5#8, 6#8, 7#8, 8#8]).isSome = true := by
  decide

/-! ## 5. Variable-Length `condBranchInfo?` & 1-Byte-Aligned `EntryInRx` -/

/-- `condBranchInfo?` uses the decoded instruction length `insnLen` to compute both fallthrough
    `nextRip = s.rip + insnLen` and `takenTarget = nextRip + disp`. -/
public theorem condBranchInfo_variable_insnLen :
    let s : State := { rip := 0x401000#64, rflags := { zf := true }, os := default }
    condBranchInfo? s (.jccRel .e 0x10#64) 2 = some (true, 0x401002#64, 0x401012#64) ∧
    condBranchInfo? s (.jccRel .ne 0x100#64) 6 = some (false, 0x401006#64, 0x401106#64) ∧
    condBranchInfo? s .nop 1 = none := by
  decide

/-- `EntryInRx` accepts 1-byte-aligned addresses inside a `Perm.rx` segment and rejects addresses
    past the segment end. -/
public theorem entryInRx_byte_aligned :
    let img : ElfImage :=
      { entry := 0x401001#64
        phdrVaddr := 0x400040#64
        phent := 56
        phnum := 1
        brkStart := 0x402000#64
        segments := [{ start := 0x401000#64, perm := Perm.rx, bytes := [0xC3#8, 0xC3#8] }]
        symbols := [] }
    EntryInRx img 0x401001#64 ∧ ¬ EntryInRx img 0x401002#64 := by
  intro img
  refine ⟨⟨_, List.mem_singleton.mpr rfl, rfl, by decide, by decide⟩, ?_⟩
  rintro ⟨reg, hmem, _, _, hle⟩
  simp only [img, List.mem_singleton] at hmem
  subst hmem
  exact absurd hle (by decide)

/-! ## 6. `CpuProfile.Valid` & `CallEnvOk` Conformance -/

/-- All five canonical `CpuProfile` presets satisfy `CpuProfile.Valid`, while violating any OS/XCR0
    implication (`osxsave → xsave`, `osAvx → osxsave ∧ avx`, `osAvx512 → osAvx ∧ avx512f`) is
    rejected by both `CpuProfile.Valid` and `LeakageModel.CallEnvOk`. -/
public theorem cpuProfile_valid_and_callEnvOk_checks :
    CpuProfile.baseline.Valid ∧
    CpuProfile.x86_64_v2.Valid ∧
    CpuProfile.x86_64_v3.Valid ∧
    CpuProfile.x86_64_v3_crypto.Valid ∧
    CpuProfile.x86_64_v4_crypto.Valid ∧
    ¬ ({ osxsave := true } : CpuProfile).Valid ∧
    ¬ ({ xsave := true, osxsave := true, osAvx := true } : CpuProfile).Valid ∧
    ¬ ({ xsave := true, osxsave := true, avx := true, osAvx := true, osAvx512 := true } : CpuProfile).Valid ∧
    LeakageModel.classicCt.CallEnvOk
      { rsp := 0x700008#64, retAddr := 0x401000#64, fsBase := 0#64, gsBase := 0#64,
        mxcsrCtrl := 0x1F80#32, cpu := .x86_64_v3_crypto } ∧
    ¬ LeakageModel.classicCt.CallEnvOk
      { rsp := 0x700008#64, retAddr := 0x401000#64, fsBase := 0#64, gsBase := 0#64,
        mxcsrCtrl := 0x1F80#32, cpu := { osxsave := true } } := by
  unfold LeakageModel.CallEnvOk
  decide

/-- Wave 2A: `CpuProfile` SSE3/SSSE3/SSE4.1/SSE4.2 gating bits and `ZMM0..31`/`k0..7` state
    accessors (`writeXmm` preserves upper 384 bits, `writeVexXmm` zeroes them, `zeroUpperZmm0_15`
    preserves `zmm16..31`, and `readKMask`/`writeKMask` round-trip). -/
public theorem wave2a_vecState_and_sse42_profile_checks :
    CpuProfile.baseline.sse3 = false ∧
    CpuProfile.baseline.ssse3 = false ∧
    CpuProfile.baseline.sse4_1 = false ∧
    CpuProfile.baseline.sse4_2 = false ∧
    CpuProfile.x86_64_v2.sse3 = true ∧
    CpuProfile.x86_64_v2.ssse3 = true ∧
    CpuProfile.x86_64_v2.sse4_1 = true ∧
    CpuProfile.x86_64_v2.sse4_2 = true ∧
    let s0 : State := { os := default }
    let zVal0 : BitVec 512 := (0xAABBCCDDEEFF#384) ++ (0x11223344556677889900AABBCCDDEEFF#128)
    let zVal16 : BitVec 512 := (0xDEAD#256) ++ (0xBEEF#256)
    let s1 := (s0.writeZmm .zmm0 zVal0).writeZmm .zmm16 zVal16
    let sLegacy := s1.writeXmm .xmm0 0xCAFE#128
    let sVex := s1.writeVexXmm .xmm0 0xCAFE#128
    let sZeroUp := s1.zeroUpperZmm0_15
    let sMask := s1.writeKMask .k3 0x0123456789ABCDEF#64
    s1.readZmm .zmm0 = zVal0 ∧
    s1.readZmm .zmm16 = zVal16 ∧
    sLegacy.readZmm .zmm0 = (0xAABBCCDDEEFF#384) ++ 0xCAFE#128 ∧
    sVex.readZmm .zmm0 = (0#384) ++ 0xCAFE#128 ∧
    sZeroUp.readZmm .zmm0 = (0#384) ++ 0x11223344556677889900AABBCCDDEEFF#128 ∧
    sZeroUp.readZmm .zmm16 = zVal16 ∧
    sMask.readKMask .k3 = 0x0123456789ABCDEF#64 := by
  decide +kernel

/-- Wave 2B: `CpuProfile` `avxEnabled` / `avx2Enabled` / `f16c` / `fma` gating across canonical
    presets and custom profiles (including OS-XCR0 `osAvx = false` disabling AVX/AVX2 even when
    CPUID `avx`/`avx2` bits are set), plus `writeYmm`/`zeroAllZmm0_15` upper-lane invariants. -/
public theorem wave2b_avx2_f16c_fma3_profile_and_vecState_checks :
    CpuProfile.baseline.avxEnabled = false ∧
    CpuProfile.x86_64_v2.avxEnabled = false ∧
    CpuProfile.x86_64_v2.avx2Enabled = false ∧
    CpuProfile.x86_64_v2.f16c = false ∧
    CpuProfile.x86_64_v2.fma = false ∧
    CpuProfile.x86_64_v3.avxEnabled = true ∧
    CpuProfile.x86_64_v3.avx2Enabled = true ∧
    CpuProfile.x86_64_v3.f16c = true ∧
    CpuProfile.x86_64_v3.fma = true ∧
    -- OS XCR0 gating: avx=true, avx2=true with osAvx=false disables both avxEnabled and avx2Enabled
    ({ CpuProfile.x86_64_v3 with osAvx := false } : CpuProfile).avxEnabled = false ∧
    ({ CpuProfile.x86_64_v3 with osAvx := false } : CpuProfile).avx2Enabled = false ∧
    -- YMM write zeroes [511:256] while preserving [255:0]; VZEROALL zeroes zmm0..15 & keeps zmm16..31
    let s0 : State := { os := default }
    let zVal0 : BitVec 512 := (0xFACE#256) ++ (0x1111#128) ++ (0x2222#128)
    let zVal16 : BitVec 512 := (0xDEAD#256) ++ (0xBEEF#256)
    let s1 := (s0.writeZmm .zmm0 zVal0).writeZmm .zmm16 zVal16
    let sYmm := s1.writeYmm .xmm0 ((0xAAAA#128) ++ (0xBBBB#128))
    let sZeroAll := sYmm.zeroAllZmm0_15
    sYmm.readYmm .xmm0 = ((0xAAAA#128) ++ (0xBBBB#128)) ∧
    sYmm.readZmm .zmm0 = ((0#256) ++ (0xAAAA#128) ++ (0xBBBB#128)) ∧
    sZeroAll.readZmm .zmm0 = 0#512 ∧
    sZeroAll.readZmm .zmm16 = zVal16 := by
  decide +kernel

/-- Wave 3A: `CpuProfile` crypto/entropy/cache-flush feature gating (`aes`, `vaes`, `pclmulqdq`,
    `vpclmulqdq`, `sha`, `gfni`, `rdrand`, `rdseed`, `rdtscp`, `clflushopt`, `clwb`), helper
    predicates (`vaesRoundEnabled`, `vpclmulEnabled`, `cacheFlushEnabled`), and `Instr.isNondetHw`. -/
public theorem wave3a_crypto_entropy_cache_profile_checks :
    -- x86_64_v3 has none of the Wave 3A optional crypto/entropy/cache bits
    CpuProfile.x86_64_v3.aes = false ∧
    CpuProfile.x86_64_v3.pclmulqdq = false ∧
    CpuProfile.x86_64_v3.sha = false ∧
    CpuProfile.x86_64_v3.gfni = false ∧
    CpuProfile.x86_64_v3.vaes = false ∧
    CpuProfile.x86_64_v3.vpclmulqdq = false ∧
    CpuProfile.x86_64_v3.rdrand = false ∧
    CpuProfile.x86_64_v3.rdseed = false ∧
    CpuProfile.x86_64_v3.rdtscp = false ∧
    CpuProfile.x86_64_v3.clflushopt = false ∧
    CpuProfile.x86_64_v3.clwb = false ∧
    -- x86_64_v3_crypto enables 128-bit AES-NI/VAES, PCLMULQDQ/VPCLMULQDQ, SHA-NI, RDRAND/RDSEED/RDTSCP
    vaesRoundEnabled .w128 .x86_64_v3_crypto = true ∧
    vaesRoundEnabled .w256 .x86_64_v3_crypto = false ∧
    vpclmulEnabled .w128 .x86_64_v3_crypto = true ∧
    vpclmulEnabled .w256 .x86_64_v3_crypto = false ∧
    CpuProfile.x86_64_v3_crypto.sha = true ∧
    CpuProfile.x86_64_v3_crypto.gfni = false ∧
    CpuProfile.x86_64_v3_crypto.rdrand = true ∧
    CpuProfile.x86_64_v3_crypto.rdseed = true ∧
    CpuProfile.x86_64_v3_crypto.rdtscp = true ∧
    cacheFlushEnabled .clflush .baseline = true ∧
    cacheFlushEnabled .clflushopt .x86_64_v3_crypto = false ∧
    cacheFlushEnabled .clwb .x86_64_v3_crypto = false ∧
    -- x86_64_v4_crypto additionally enables 256-bit VAES/VPCLMULQDQ, GFNI, CLFLUSHOPT, CLWB
    vaesRoundEnabled .w256 .x86_64_v4_crypto = true ∧
    vpclmulEnabled .w256 .x86_64_v4_crypto = true ∧
    CpuProfile.x86_64_v4_crypto.gfni = true ∧
    cacheFlushEnabled .clflushopt .x86_64_v4_crypto = true ∧
    cacheFlushEnabled .clwb .x86_64_v4_crypto = true ∧
    -- OS XCR0 gating: osAvx=false disables VEX VAES/VPCLMUL even when vaes/vpclmulqdq=true
    vaesRoundEnabled .w128 { CpuProfile.x86_64_v4_crypto with osAvx := false } = false ∧
    vaesRoundEnabled .w256 { CpuProfile.x86_64_v4_crypto with osAvx := false } = false ∧
    vpclmulEnabled .w256 { CpuProfile.x86_64_v4_crypto with osAvx := false } = false ∧
    -- Hardware-nondeterministic instruction classification
    (Instr.rdrand .Q64 .rax).isNondetHw = true ∧
    (Instr.rdseed .D32 .rbx).isNondetHw = true ∧
    Instr.rdtsc.isNondetHw = true ∧
    Instr.rdtscp.isNondetHw = true ∧
    (Instr.aesRound .enc .xmm0 (.xmm .xmm1)).isNondetHw = false ∧
    (Instr.cacheFlush .clflush { base := some .rdi }).isNondetHw = false := by
  decide +kernel

/-- Wave 3B: `CpuProfile` AVX-512 feature gating across F/BW/VL/DQ/CD/VBMI/VBMI2/IFMA/BITALG/
    VPOPCNTDQ/VNNI, 512-bit VAES/VPCLMULQDQ/GFNI, `osAvx512` XCR0 gating, and `isNondetHw = false`. -/
public theorem wave3b_avx512_profile_and_mask_checks :
    let v4 := CpuProfile.x86_64_v4_crypto
    let v3c := CpuProfile.x86_64_v3_crypto
    let noVl := { v4 with avx512vl := false }
    let noOs512 := { v4 with osAvx512 := false }
    v3c.avx512Enabled = false ∧
    v4.avx512Enabled = true ∧
    noOs512.avx512Enabled = false ∧
    -- AVX512VL gates 128/256-bit EVEX while leaving 512-bit EVEX enabled
    evexVlEnabled .w512 noVl = true ∧
    evexVlEnabled .w256 noVl = false ∧
    evexVlEnabled .w128 noVl = false ∧
    -- Opmask width gating (W16=F, B8=DQ, D32/Q64=BW)
    opmaskSizeEnabled .W16 { v4 with avx512dq := false, avx512bw := false } = true ∧
    opmaskSizeEnabled .B8  { v4 with avx512dq := false } = false ∧
    opmaskSizeEnabled .D32 { v4 with avx512bw := false } = false ∧
    opmaskSizeEnabled .Q64 { v4 with avx512bw := false } = false ∧
    -- Per-extension gates
    evexUnaryEnabled (.vplzcnt .d32) .w512 { v4 with avx512cd := false } = false ∧
    evexUnaryEnabled (.vpopcnt .b8)  .w512 { v4 with avx512bitalg := false } = false ∧
    evexUnaryEnabled (.vpopcnt .d32) .w512 { v4 with avx512vpopcntdq := false } = false ∧
    evexBinEnabled .vpmullq .w512 { v4 with avx512dq := false } = false ∧
    evexBinEnabled (.vperm .b8) .w512 { v4 with avx512vbmi := false } = false ∧
    evexBinEnabled (.vaes .enc) .w512 { v4 with vaes := false } = false ∧
    evexBinEnabled .vgf2p8mulb .w512 { v4 with gfni := false } = false ∧
    evexBinImmEnabled .vpclmulqdq .w512 { v4 with vpclmulqdq := false } = false ∧
    evexBinImmEnabled (.vpshld .d32) .w512 { v4 with avx512vbmi2 := false } = false ∧
    evexTernaryEnabled (.vpmadd52 false) .w512 { v4 with avx512ifma := false } = false ∧
    evexTernaryEnabled (.vpdpbusd false) .w512 { v4 with avx512vnni := false } = false ∧
    evexCompressExpandEnabled .d32 .w512 { v4 with avx512vbmi2 := false } = true ∧
    evexCompressExpandEnabled .b8  .w512 { v4 with avx512vbmi2 := false } = false ∧
    -- All Wave 3B instructions are deterministic
    (Instr.opmaskBin .kand .W16 .k1 .k2 .k3).isNondetHw = false ∧
    (Instr.evexBin (.vaes .enc) .w512 .zmm0 .zmm1 (.reg .zmm2) {}).isNondetHw = false := by
  decide +kernel

/-- `X86.Process.loadState` records `initStackFloor = stackTop - initialMappedStackBytes` when
    `rlimAs = none`, so `touchesUnfaultedStack` catches `mprotect`/`madvise` below the initially
    mapped stack window while leaving normal eager stack memory writable. -/
public theorem x86_loadState_unlimited_rlimAs_sets_initStackFloor :
    let codeRegion : AsmCore.Snapshot.Region :=
      { start := 0x400000#64, perm := AsmCore.Perm.rx, bytes := List.replicate 4096 0x90#8 }
    let img : AsmCore.Process.ElfImage :=
      { entry := 0x400000#64
        segments := [codeRegion]
        brkStart := 0x401000#64
        phdrVaddr := 0x400000#64
        phent := 56
        phnum := 1 }
    let inputs : AsmCore.Process.ProcessInputs :=
      { argv := [[0x70#8]]
        init := { stackTop := 0x7ffff000#64, stackSize := 0x800000, physMemAvail := 1024 * 1024 } }
    (match X86.Process.loadState img inputs with
     | .ok s0 =>
       let initStk := AsmCore.Process.initialMappedStackBytes inputs (s0.readReg64 .rsp).toNat
       let bottom := BitVec.ofNat 64 (0x7ffff000 - 0x800000)
       let belowFloor := BitVec.ofNat 64 (s0.os.initStackFloor - 4096)
       s0.mem.perm bottom == some Perm.rw &&
       s0.os.isStackByte bottom &&
       s0.os.initStackFloor == 0x7ffff000 - initStk &&
       s0.os.touchesUnfaultedStack s0.mem belowFloor 4096 &&
       !s0.os.touchesUnfaultedStack s0.mem (BitVec.ofNat 64 s0.os.initStackFloor) 4096
     | .error _ => false) = true := by
  decide +kernel

end X86.Testing.Conformance.SpecsX86Tests
