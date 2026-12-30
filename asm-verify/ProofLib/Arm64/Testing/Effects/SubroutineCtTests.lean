/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Specs.Dsl.Ct
public import ProofLib.Arm64.Effects.Theory

/-!
# Metatheory & Concrete Examples for `Specs.Dsl.Ct` (`ProofLib.Testing.Effects.SubroutineCtTests`)

Verifies the subroutine-level constant-time specification vocabulary in `Specs.Dsl.Ct`:
1. **Conditional-branch & real-run soundness**: `condBranchInfo?` and `forcedBranchEffects` agree
   with `execInstPure` and `LeakageModel.stepEffects`, so every `DeclassReaches ... false`
   derivation yields a genuine `ModelStepReaches` derivation with the exact same trace.
2. **Equivalence at empty leakage**: `subroutine_ct_with` is equivalent to
   `subroutine_ct_declass_with` with `leak := fun _ _ => []`.
3. **Functional-correctness projection**: `subroutine_ct_with` and `subroutine_ct_declass_with`
   imply `subroutine_ok_with` under `EnvModel.ofProgram prog`, `EnvModel.linuxAlloc` (over
   arbitrary `Step Program.alloc` runs via oracle completeness), and `EnvModel.linuxAllocRand`
   (over arbitrary `Step Program.allocRand` runs).
4. **Leakage-model & `DitPolicy` monotonicity**: `armFeatDit .selfEnabled` implies
   `armFeatDit .callerEnabled` (composable `DIT` exit obligation) and `classicCt`.
5. **Two-run relational noninterference & self-simulation**: `subroutine_ct_with` and
   `subroutine_ct_declass_with` force equal projected traces on equal `(oracle, cenv, envPub, loc, p)`
   (and equal `leak`), and every real run's trace equals the spliced run on any dummy secret `s₀`.
6. **Disjoint negative-witness soundness**: both `HasTraceDivergence` and `HitsVarTime`
   unconditionally refute `subroutine_ct_with` (and `HitsVarTime` refutes `subroutine_ct_declass_with`).
7. **`EnvModel.linuxAlloc` soundness & non-vacuity**: every `linuxAlloc` step refines
   `Step Program.alloc`, every `linuxAllocRand` step refines `Step Program.allocRand`,
   and `∃ o, AllocOracle.Valid o`.
8. **Full-domain realizability guard**: `FnEncoding.TotalOnSecrets` rejects encodings that hide a
   secret-pinning constraint inside `pre`.
9. **Concrete AArch64 assembly examples**:
   - `ADD X0, X0, X1; RET`: satisfies `ComputesCT (.armFeatDit .callerEnabled) .noSyscalls` and
     `TotalOnSecrets`.
   - `FMOV D0, X1; RET`: satisfies `HasTraceDivergence` under `.armFeatDit .callerEnabled`, and
     satisfies `ComputesCT` under `.armFeatDitPlusFmov .callerEnabled` and `.classicCt`.
   - `SCVTF D0, X1; RET`: satisfies `HitsVarTime` under `.classicCt` (hence fails `ComputesCT`).
   - `CBZ X1, .+4; RET`: satisfies `HasTraceDivergence` (fails strict `ComputesCT`), satisfies
     `ComputesCTDeclass` with a `.branch` cut for `leak _ s := [.bit (s == 0#64)]`, and satisfies
     `ComputesCTDeclass` with a `.value` cut for `leak _ s := [.bytes (bvToLeBytes s 8)]`.
   - `CBNZ X1, .+8; TBZ X1, #0, .+4; RET` (singleton-fiber post-check leak): *fails*
     `ComputesCTDeclass` for `leak _ s := [.bit (s == 0#64)]` across *all* possible `CutMap`s,
     even though the `s == 0` fiber contains only a single secret.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects.SubroutineCt

open Arm64 Arm64.Process Specs.Dsl
open scoped Specs.Dsl

/-! ## 1. `EnvModel` Refinement & `AllocOracle` Non-Vacuity -/

/-- An `EnvModel` agrees with `Step envM.prog` on all non-`SVC #0` transitions (including
    `halt_unmapped` and conditional branches). Holds for both `ofProgram` and `linuxAlloc`. -/
def _root_.Specs.Dsl.EnvModel.StandardNonSvc (envM : EnvModel) : Prop :=
  ∀ oracle tr s s',
    envM.prog.fetchState s ≠ some (.system false 0#16) →
    (envM.step oracle tr s s' ↔ Step envM.prog s s')

private theorem allIcacheSynced_of_synced {s : State}
    (hic : ∀ a, s.icache a = .synced) (addr : BitVec 64) :
    ∀ n, s.allIcacheSynced addr n = true
  | 0 => rfl
  | n + 1 => by
    simp only [CpuState.allIcacheSynced, hic addr, beq_self_eq_true, Bool.true_and]
    exact allIcacheSynced_of_synced hic (addr + 1#64) n

private theorem fetchState_eq_fetchMem {prog : Program} {s : State}
    (hic : ∀ a, s.icache a = .synced) :
    prog.fetchState s = prog.fetchMem s.mem s.pc := by
  simp [CpuProgram.fetchState, allIcacheSynced_of_synced hic]

private theorem fetchState_eq_fetchMem_of_codeIcacheSynced {prog : Program} {s : State}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hic : CodeIcacheSynced (CodeBytesLoaded base bs) s.icache)
    (hpc : s.pc = base + BitVec.ofNat 64 off)
    (h0 : off + 3 < bs.length) :
    prog.fetchState s = prog.fetchMem s.mem s.pc := by
  have hbyte : ∀ k, k < 4 → s.icache (base + BitVec.ofNat 64 (off + k)) = .synced := fun k hk =>
    hic _ fun m hm => by rw [(hm (off + k) (by omega)).1]; rfl
  have h1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h2 : base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have h3 : base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hb0 : s.icache (base + BitVec.ofNat 64 off) = .synced := hbyte 0 (by omega)
  have hall : s.allIcacheSynced s.pc 4 = true := by
    simp only [CpuState.allIcacheSynced, hpc, h1, h2, h3, hb0, hbyte 1 (by omega),
      hbyte 2 (by omega), hbyte 3 (by omega), beq_self_eq_true, Bool.and_self]
  simp [CpuProgram.fetchState, hall]

private theorem fetchState_none_of_fetchMem_none {prog : Program} {s : State}
    (h : prog.fetchMem s.mem s.pc = none) :
    prog.fetchState s = none := by
  simp [CpuProgram.fetchState, h]

theorem ofProgram_standardNonSvc (prog : Program) :
    (EnvModel.ofProgram prog).StandardNonSvc := by
  intro _ _ _ _ _; rfl

theorem noSyscalls_standardNonSvc : EnvModel.noSyscalls.StandardNonSvc :=
  ofProgram_standardNonSvc Program.noSyscalls

theorem linuxAlloc_standardNonSvc : EnvModel.linuxAlloc.StandardNonSvc := by
  intro oracle tr s s' hnsvc
  simp only [EnvModel.linuxAlloc]
  have hnotAlloc : isAllocSvc Program.alloc s = false := by
    unfold isAllocSvc
    cases hf : Program.alloc.fetchState s with
    | none => rfl
    | some inst =>
      cases inst with
      | system isBrk imm =>
        cases isBrk with
        | true => rfl
        | false =>
          by_cases himm : imm = 0#16
          · subst himm; exact absurd hf hnsvc
          · simp [himm]
      | _ => rfl
  simp [hnotAlloc]

theorem linuxAllocRand_standardNonSvc : EnvModel.linuxAllocRand.StandardNonSvc := by
  intro oracle tr s s' hnsvc
  simp only [EnvModel.linuxAllocRand]
  have hnotAlloc : isAllocSvc Program.allocRand s = false := by
    unfold isAllocSvc
    cases hf : Program.allocRand.fetchState s with
    | none => rfl
    | some inst =>
      cases inst with
      | system isBrk imm =>
        cases isBrk with
        | true => rfl
        | false =>
          by_cases himm : imm = 0#16
          · subst himm; exact absurd hf hnsvc
          · simp [himm]
      | _ => rfl
  simp [hnotAlloc]

/-- Every `EnvModel.linuxAlloc` transition is a genuine `Step Program.alloc` transition. -/
theorem linuxAlloc_step_refines {oracle : AllocOracle} {tr : List Effect} {s s' : State}
    (h : EnvModel.linuxAlloc.step oracle tr s s') :
    Step Program.alloc s s' :=
  h.1

/-- Every `EnvModel.linuxAllocRand` transition is a genuine `Step Program.allocRand` transition. -/
theorem linuxAllocRand_step_refines {oracle : AllocOracle} {tr : List Effect} {s s' : State}
    (h : EnvModel.linuxAllocRand.step oracle tr s s') :
    Step Program.allocRand s s' :=
  h.1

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
  | n + 1 => by simp only [AsmCore.Mem.countDataRw, hp addr, countDataRw_of_perm_eq hp isStack (addr + 1#64) n]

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

private theorem matches_wrap_apply_ret {s : State} (hrun : s.status = .Running)
    (m : Memory) (os : LinuxOsState) (v : BitVec 64) :
    (AllocOutcome.ret v).Matches (wrapSvcState s (applySyscallResult s (.retVal m os v))) := by
  simp [AllocOutcome.Matches, wrapSvcState, AsmCore.SyscallResult.retVal, CpuState.readReg64,
    RegFile.write, RegFile.read, hrun]

private theorem matches_wrap_apply_oom (s : State) (m : Memory) (os : LinuxOsState) :
    AllocOutcome.oom.Matches (wrapSvcState s (applySyscallResult s (.oom m os))) := by
  simp [AllocOutcome.Matches, wrapSvcState, AsmCore.SyscallResult.oom]

private theorem matches_wrap_apply_trap (s : State) (m : Memory) (os : LinuxOsState) (msg : String) :
    AllocOutcome.trap.Matches (wrapSvcState s (applySyscallResult s (.trap m os msg))) := by
  exact ⟨msg, by simp [wrapSvcState, AsmCore.SyscallResult.trap]⟩

private def pickMmapAtOutcome (os : LinuxOsState) (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (reclaimed : Nat := 0) (oldMapped : Nat := 0) (_oldData : Nat := 0) : AllocOutcome :=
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

private theorem matches_execMmapAt {s : State} (hrun : s.status = .Running)
    (base : BitVec 64) (size : Nat) (prot : BitVec 64)
    (baseMem : Memory) (reclaimed oldMapped oldData : Nat) :
    (pickMmapAtOutcome s.os base size prot reclaimed oldMapped oldData).Matches
      (wrapSvcState s (applySyscallResult s
        (AsmCore.execMmapAt s.mem s.os base size prot baseMem reclaimed oldMapped oldData))) := by
  dsimp only [pickMmapAtOutcome, AsmCore.execMmapAt]
  split
  · split <;> exact matches_wrap_apply_ret hrun ..
  · split
    · split <;> exact matches_wrap_apply_ret hrun ..
    · split
      · exact matches_wrap_apply_ret hrun ..
      · split
        · exact matches_wrap_apply_oom ..
        · exact matches_wrap_apply_ret hrun ..

/-- `AllocOracle.Valid` is inhabited (so `EnvModel.linuxAlloc` quantification is never vacuous). -/
theorem linuxAlloc_valid_nonempty : ∃ oracle : AllocOracle, AllocOracle.Valid oracle := by
  let pick : AllocOracle := fun q =>
    if q.nr == SYS_MMAP then
      let m := queryMem q
      let len := q.a1.toNat
      let prot := q.a2
      let flags := q.a3
      let vaLim := arm64Abi.userVaLimit.toNat
      if (prot != AsmCore.MMAP_PROT_RW && prot != AsmCore.MMAP_PROT_NONE && prot != AsmCore.MMAP_PROT_READ) ||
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
      let oldAddr := arm64Abi.untagAddr q.a0
      let oldLen := q.a1.toNat
      let newLen := q.a2.toNat
      let flags := q.a3
      let vaLim := arm64Abi.userVaLimit.toNat
      if flags != 0#64 && flags != AsmCore.MREMAP_MAYMOVE then .trap
      else if oldAddr.toNat % AsmCore.PAGE_SIZE != 0 || newLen == 0 ||
          !decide (newLen ≤ vaLim) then .ret (-AsmCore.EINVAL)
      else if oldLen == 0 || !decide (oldLen ≤ 2 ^ 64 - AsmCore.PAGE_SIZE) then .trap
      else .ret (-AsmCore.ENOMEM)
  refine ⟨pick, fun tr s hrun halloc => ?_⟩
  unfold isAllocSvc at halloc
  cases hf : Program.alloc.fetchState s with
  | none => rw [hf] at halloc; cases halloc
  | some inst =>
    rw [hf] at halloc
    cases inst with
    | system isBrk imm =>
      cases isBrk with
      | true => cases halloc
      | false =>
        by_cases himm : imm = 0#16
        · subst himm
          rcases Bool.and_eq_true_iff.mp halloc with ⟨hmovB, halloc⟩
          have hmov : s.sve.pendingMovprfx = none := by
            cases hmp : s.sve.pendingMovprfx with
            | none => rfl
            | some _ => rw [hmp] at hmovB; cases hmovB
          simp only [Bool.or_eq_true, beq_iff_eq] at halloc
          have hperm : ∀ a, (queryMem (AllocQuery.ofState tr s)).perm a = s.mem.perm a :=
            fun a => queryMem_perm _ a
          rcases halloc with hnr | hnr
          · -- SYS_MMAP
            have hdisp : Syscall.alloc s = execMmapRel s := by
              funext s'
              simp only [Syscall.alloc, Syscall.dispatch, hnr]
              rfl
            suffices ∃ r, AsmCore.execMmapRel arm64Abi (arm64Args s) s.mem s.os
                  (fun x => applySyscallResult s r = applySyscallResult s x) ∧
                (pick (AllocQuery.ofState tr s)).Matches (wrapSvcState s (applySyscallResult s r)) by
              rcases this with ⟨r, hr, hm⟩
              refine ⟨_, .exec_svc hrun hf hmov ⟨applySyscallResult s r, s.sve, ?_, rfl, hmov, rfl⟩, hm⟩
              change Syscall.alloc s _
              rw [hdisp]
              exact hr
            dsimp only [pick, AsmCore.execMmapRel, arm64Args]
            rw [ite_eq_left (by simp [AllocQuery.ofState, hnr])]
            have hallEq : (queryMem (AllocQuery.ofState tr s)).allPerm (fun p => !p.frozen)
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              allPerm_of_perm_eq hperm _ _ _
            have hcntEq : (queryMem (AllocQuery.ofState tr s)).countRw
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.countRw (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              countPerm_of_perm_eq hperm _ _ _
            have hmapEq : (queryMem (AllocQuery.ofState tr s)).countPerm (·.mapped)
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.countPerm (·.mapped) (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              countPerm_of_perm_eq hperm _ _ _
            have hdataEq : (queryMem (AllocQuery.ofState tr s)).countDataRw s.os.isStackByte
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.countDataRw s.os.isStackByte (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              countDataRw_of_perm_eq hperm _ _ _
            have hcmEq : (queryMem (AllocQuery.ofState tr s)).canMap
                (s.readReg64 Reg.x0) (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) =
                s.mem.canMap (s.readReg64 Reg.x0)
                  (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) :=
              allPerm_of_perm_eq hperm _ _ _
            dsimp only [AllocQuery.ofState] at hallEq hcntEq hmapEq hdataEq hcmEq ⊢
            simp only [hnr, beq_self_eq_true, ↓reduceIte] at hallEq hcntEq hmapEq hdataEq hcmEq ⊢
            by_cases h1 : ((s.readReg64 Reg.x2 != AsmCore.MMAP_PROT_RW &&
                s.readReg64 Reg.x2 != AsmCore.MMAP_PROT_NONE &&
                s.readReg64 Reg.x2 != AsmCore.MMAP_PROT_READ) ||
                !AsmCore.mmapFlagsSupported (s.readReg64 Reg.x3) ||
                s.readReg64 Reg.x5 != 0#64) = true
            · simp only [h1, ↓reduceIte]
              exact ⟨_, rfl, matches_wrap_apply_trap ..⟩
            · have h1f := Bool.eq_false_iff.mpr h1
              simp only [h1f, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : ((s.readReg64 Reg.x1).toNat == 0) = true
              · simp only [h2, ↓reduceIte]
                exact ⟨_, rfl, matches_wrap_apply_ret hrun ..⟩
              · have h2f := Bool.eq_false_iff.mpr h2
                simp only [h2f, Bool.false_eq_true, ↓reduceIte]
                by_cases h2b : (s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE
                · simp only [h2b, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                  by_cases h2c : ((s.readReg64 Reg.x3 &&& AsmCore.MAP_FIXED_NOREPLACE) != 0#64) = true
                  · simp only [h2c, ↓reduceIte, hcmEq]
                    by_cases hb : (s.readReg64 Reg.x0).toNat +
                        AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat ≤
                        (BitVec.ofNat 64 USER_VA_LIMIT).toNat
                    · simp only [hb, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                      by_cases ha : ((s.readReg64 Reg.x0).toNat % AsmCore.PAGE_SIZE != 0) = true
                      · simp only [ha, ↓reduceIte]
                        exact ⟨_, rfl, matches_wrap_apply_ret hrun ..⟩
                      · have haf := Bool.eq_false_iff.mpr ha
                        simp only [haf, Bool.false_eq_true, ↓reduceIte]
                        by_cases hc : (s.readReg64 Reg.x0).toNat < AsmCore.MMAP_MIN_ADDR
                        · simp only [hc, ↓reduceIte]
                          by_cases hcb : (!s.mem.canMap (s.readReg64 Reg.x0)
                              (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
                          · simp only [hcb, ↓reduceIte]
                            exact ⟨_, Or.inl rfl, matches_wrap_apply_ret hrun ..⟩
                          · have hcbf := Bool.eq_false_iff.mpr hcb
                            simp only [hcbf, Bool.false_eq_true, ↓reduceIte]
                            exact ⟨_, rfl, matches_wrap_apply_trap ..⟩
                        · simp only [hc, ↓reduceIte]
                          by_cases hd : (!s.mem.canMap (s.readReg64 Reg.x0)
                              (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
                          · simp only [hd, ↓reduceIte]
                            exact ⟨_, rfl, matches_wrap_apply_ret hrun ..⟩
                          · have hdf := Bool.eq_false_iff.mpr hd
                            simp only [hdf, Bool.false_eq_true, ↓reduceIte]
                            exact ⟨_, rfl, matches_execMmapAt hrun ..⟩
                    · simp only [hb, decide_false, Bool.not_false, ↓reduceIte]
                      exact ⟨_, rfl, matches_wrap_apply_ret hrun ..⟩
                  · have h2cf := Bool.eq_false_iff.mpr h2c
                    simp only [h2cf, Bool.false_eq_true, ↓reduceIte]
                    by_cases h3 : ((s.readReg64 Reg.x3 &&& AsmCore.MAP_FIXED) != 0#64) = true
                    · simp only [h3, ↓reduceIte]
                      by_cases h4 : ((s.readReg64 Reg.x0).toNat % AsmCore.PAGE_SIZE != 0 ||
                          (s.readReg64 Reg.x0).toNat < AsmCore.MMAP_MIN_ADDR ||
                          !decide ((s.readReg64 Reg.x0).toNat +
                            AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat ≤
                            (BitVec.ofNat 64 USER_VA_LIMIT).toNat)) = true
                      · simp only [h4, ↓reduceIte]
                        refine ⟨_, rfl, ?_⟩
                        have htrap : ∀ {c : Prop} [Decidable c] {e : AllocOutcome} {st : State},
                            c → AllocOutcome.trap.Matches st →
                            (if c then AllocOutcome.trap else e).Matches st := by
                          intro _ _ _ _ hc hm; rwa [ite_eq_left hc]
                        apply htrap
                        · simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne] at h4 ⊢
                          rcases h4 with (h | h) | h
                          · exact .inl (.inl h)
                          · exact .inl (.inr (decide_eq_true (of_decide_eq_true h)))
                          · exact .inr (decide_eq_false (of_decide_eq_false h))
                        · exact matches_wrap_apply_trap ..
                      · have h4f := Bool.eq_false_iff.mpr h4
                        simp only [h4f, Bool.false_eq_true, ↓reduceIte, hallEq, hcntEq, hmapEq, hdataEq]
                        by_cases h5 : (!s.mem.allPerm (fun p => !p.frozen) (s.readReg64 Reg.x0)
                            (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat)) = true
                        · simp only [h5, ↓reduceIte]
                          refine ⟨_, rfl, ?_⟩
                          split <;> exact matches_wrap_apply_trap ..
                        · have h5f := Bool.eq_false_iff.mpr h5
                          simp only [h5f, Bool.false_eq_true, ↓reduceIte]
                          refine ⟨_, rfl, ?_⟩
                          split
                          · rename_i hc
                            simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
                              decide_eq_false_iff_not, bne_iff_ne] at h4 hc
                            exfalso; apply h4
                            rcases hc with (h | h) | h
                            · exact .inl (.inl h)
                            · exact .inl (.inr (of_decide_eq_true h))
                            · exact .inr (of_decide_eq_false h)
                          · exact matches_execMmapAt hrun ..
                    · have h3f := Bool.eq_false_iff.mpr h3
                      simp only [h3f, Bool.false_eq_true, ↓reduceIte]
                      by_cases hex : ∃ base, AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat
                          (queryMem (AllocQuery.ofState tr s)) base
                          (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat)
                      · have hbase := (validMmapAddr_of_perm_eq hperm _ _ _).mp (Classical.choose_spec hex)
                        dsimp only [AllocQuery.ofState] at hex
                        simp only [hex, ↓reduceDIte]
                        exact ⟨_, .inl ⟨_, hbase, rfl⟩, matches_execMmapAt hrun ..⟩
                      · have hnex' : ¬ ∃ base, AsmCore.ValidMmapAddr arm64Abi.userVaLimit.toNat s.mem
                            base (AsmCore.pageAlignUp (s.readReg64 Reg.x1).toNat) := by
                          rintro ⟨b, hb⟩
                          exact hex ⟨b, (validMmapAddr_of_perm_eq hperm _ _ _).mpr hb⟩
                        dsimp only [AllocQuery.ofState] at hex
                        simp only [hex, ↓reduceDIte]
                        exact ⟨_, .inr ⟨hnex', rfl⟩, matches_wrap_apply_oom ..⟩
                · simp only [h2b, decide_false, Bool.not_false, ↓reduceIte]
                  exact ⟨_, rfl, matches_wrap_apply_ret hrun ..⟩
          · -- SYS_MREMAP
            have hdisp : Syscall.alloc s = execMremapRel s := by
              funext s'
              simp only [Syscall.alloc, Syscall.dispatch, hnr]
              rfl
            dsimp only [pick, AllocQuery.ofState]
            rw [ite_eq_right (by simp [hnr, SYS_MREMAP, SYS_MMAP])]
            by_cases h1 : (s.readReg64 Reg.x3 != 0#64 &&
                s.readReg64 Reg.x3 != AsmCore.MREMAP_MAYMOVE) = true
            · simp only [h1, ↓reduceIte]
              refine ⟨_, .exec_svc hrun hf hmov
                ⟨applySyscallResult s (.trap s.mem s.os "unmodeled mremap flags"), s.sve, ?_, rfl, hmov, rfl⟩,
                matches_wrap_apply_trap s s.mem s.os _⟩
              change Syscall.alloc s _
              rw [hdisp]
              simp only [execMremapRel, AsmCore.execMremapRel, h1, ↓reduceIte]
            · have h1f := Bool.eq_false_iff.mpr h1
              simp only [h1f, Bool.false_eq_true, ↓reduceIte]
              by_cases h2 : ((arm64Abi.untagAddr (s.readReg64 Reg.x0)).toNat % AsmCore.PAGE_SIZE != 0 ||
                  (s.readReg64 Reg.x2).toNat == 0 ||
                  !decide ((s.readReg64 Reg.x2).toNat ≤ arm64Abi.userVaLimit.toNat)) = true
              · simp only [h2, ↓reduceIte]
                refine ⟨_, .exec_svc hrun hf hmov
                  ⟨applySyscallResult s (.retVal s.mem s.os (-AsmCore.EINVAL)), s.sve, ?_, rfl, hmov, rfl⟩,
                  matches_wrap_apply_ret hrun s.mem s.os _⟩
                change Syscall.alloc s _
                rw [hdisp]
                simp only [execMremapRel, AsmCore.execMremapRel, h1f, h2, Bool.false_eq_true,
                  ↓reduceIte]
              · have h2f := Bool.eq_false_iff.mpr h2
                simp only [h2f, Bool.false_eq_true, ↓reduceIte]
                by_cases h3 : ((s.readReg64 Reg.x1).toNat == 0 ||
                    !decide ((s.readReg64 Reg.x1).toNat ≤ 2 ^ 64 - AsmCore.PAGE_SIZE)) = true
                · simp only [h3, ↓reduceIte]
                  refine ⟨_, .exec_svc hrun hf hmov
                    ⟨applySyscallResult s (.trap s.mem s.os "unmodeled mremap (old_size == 0)"), s.sve, ?_, rfl, hmov, rfl⟩,
                    matches_wrap_apply_trap s s.mem s.os _⟩
                  change Syscall.alloc s _
                  rw [hdisp]
                  simp only [execMremapRel, AsmCore.execMremapRel, h1f, h2f, h3, Bool.false_eq_true,
                    ↓reduceIte]
                · have h3f := Bool.eq_false_iff.mpr h3
                  simp only [h3f, Bool.false_eq_true, ↓reduceIte]
                  refine ⟨_, .exec_svc hrun hf hmov
                    ⟨applySyscallResult s (.retVal s.mem s.os (-AsmCore.ENOMEM)), s.sve, ?_, rfl, hmov, rfl⟩,
                    matches_wrap_apply_ret hrun s.mem s.os _⟩
                  change Syscall.alloc s _
                  rw [hdisp]
                  simp only [execMremapRel, AsmCore.execMremapRel, h1f, h2f, h3f,
                    Bool.false_eq_true, ↓reduceIte]
                  exact .inl trivial
        · simp [himm] at halloc
    | _ => cases halloc

/-! ## 2. Conditional-Branch Consistency & `DeclassReaches` Soundness -/

/-- `condBranchInfo?` matches `execInstPure` and never matches `SVC #0`. -/
theorem condBranchInfo?_spec {s : State} {inst : Instr} {actual : Bool} {offset : BitVec 64}
    (h : condBranchInfo? s inst = some (actual, offset)) :
    inst ≠ .system false 0#16 ∧
    execInstPure inst s = (if actual then s.setPC (s.pc + offset) else s.advancePC) := by
  unfold condBranchInfo? at h
  cases hmp : s.sve.pendingMovprfx with
  | some _ => simp [hmp] at h
  | none =>
    simp only [hmp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    cases inst with
    | bCond _ _ | cbz _ _ _ _ | tbz _ _ _ _ _ =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨(by intro hc; cases hc), by simp [execInstPure]⟩
    | _ => simp at h

private theorem condBranchInfo?_movprfx_det {s : State} {inst : Instr} {actual : Bool} {offset : BitVec 64}
    (h : condBranchInfo? s inst = some (actual, offset)) :
    s.sve.pendingMovprfx = none ∧ execInstCore inst s = .det (execInstPure inst s) := by
  unfold condBranchInfo? at h
  cases hmp : s.sve.pendingMovprfx with
  | some _ => simp [hmp] at h
  | none =>
    simp only [hmp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    cases inst with
    | bCond _ _ | cbz _ _ _ _ | tbz _ _ _ _ _ => exact ⟨rfl, rfl⟩
    | _ => simp at h

/-- When `taken` equals the actual branch condition, `forcedBranchEffects` equals
    `LeakageModel.stepEffects` across every `LeakageModel` and every `PSTATE.DIT` value. -/
theorem forcedBranchEffects_eq_stepEffects {model : LeakageModel} {prog : Program}
    {s s' : State} {inst : Instr} {actual : Bool} {offset : BitVec 64}
    (hfetch : prog.fetchState s = some inst)
    (hbr : condBranchInfo? s inst = some (actual, offset)) :
    forcedBranchEffects model s s' inst actual = model.stepEffects prog s s' := by
  have hbase : instEffectsBase s s' inst = [Effect.branch actual] ∧
      isDitCovered inst = true ∧ isBitwiseFmovAt prog s = false := by
    unfold condBranchInfo? at hbr
    cases hmp : s.sve.pendingMovprfx with
    | some _ => simp [hmp] at hbr
    | none =>
      simp only [hmp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hbr
      cases inst with
      | bCond _ _ | cbz _ _ _ _ | tbz _ _ _ _ _ =>
        simp only [Option.some.injEq, Prod.mk.injEq] at hbr
        rcases hbr with ⟨rfl, rfl⟩
        simp [instEffectsBase, isDitCovered, isBitwiseFmovAt, hfetch]
      | _ => simp at hbr
  rcases hbase with ⟨hib, hditCov, hnoFmov⟩
  cases model with
  | armFeatDit _ =>
    simp only [forcedBranchEffects, LeakageModel.stepEffects, Arm64.stepEffects, hfetch,
      instEffects, hib, hditCov, Bool.and_true]
    cases s.dit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    cases nonDitDataVals s s' inst [Effect.branch actual] <;> rfl
  | armFeatDitPlusFmov _ =>
    simp only [forcedBranchEffects, LeakageModel.stepEffects, hnoFmov, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Arm64.stepEffects, hfetch, instEffects, hib, hditCov,
      Bool.and_true]
    cases s.dit <;> simp only [Bool.false_eq_true, ↓reduceIte]
    cases nonDitDataVals s s' inst [Effect.branch actual] <;> rfl
  | classicCt =>
    simp only [forcedBranchEffects, LeakageModel.stepEffects, Arm64.stepEffects, hfetch,
      instEffects, hib, hditCov, Bool.and_true]
    cases s.dit
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases nonDitDataVals s s' inst [Effect.branch actual] <;>
        simp [List.filter, isNotNonDit, Effect.pc, Effect.branch, Effect.nonDit]
    · simp [List.filter, isNotNonDit, Effect.pc, Effect.branch]

private theorem step_det_of_fetch {prog : Program} {s : State} {inst : Instr}
    (hfetch : prog.fetchState s = some inst)
    (hnsvc : inst ≠ .system false 0#16)
    (hmov : s.sve.pendingMovprfx = none)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl)
    {s' : State} (hs : Step prog s s') :
    s' = execInstPure inst s := by
  cases hs with
  | exec _ hf _ hrel =>
    rw [hfetch] at hf; cases hf
    simpa [execInst, hmov, hdet, ExecResult.Rel] using hrel
  | exec_svc _ hf _ _ => rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
  | exec_svc_movprfx _ hf _ => rw [hfetch] at hf; cases hf; exact absurd rfl hnsvc
  | halt_unmapped _ hf => rw [hfetch] at hf; cases hf

/-- Every real (`splice = false`) `DeclassReaches` derivation is a genuine `ModelStepReaches`
    derivation with the exact same accumulated effect trace. -/
theorem modelStepReaches_of_declassReaches_false {model : LeakageModel} {envM : EnvModel}
    (hstd : envM.StandardNonSvc) {oracle : envM.Oracle} {sites : CutMap}
    {done : State → List Effect → Prop} {leaks : List Declass} {s : State} {tr : List Effect}
    (h : DeclassReaches model envM oracle sites false done leaks s tr) :
    ModelStepReaches model envM oracle done s tr := by
  induction h with
  | here hdone => exact .here hdone
  | stepNormal hrun _ hprog _ ih => exact .step hrun hprog ih
  | stepValue hrun _ hact hprog _ ih =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hact
    rcases hact with ⟨_, rfl⟩
    exact .step hrun hprog ih
  | @stepBranch b rest s tr invert actual inst offset hrun _ hfetch hbr hchk _ ih =>
    have hact : actual = (b != invert) := hchk rfl
    rcases condBranchInfo?_spec hbr with ⟨hnsvc, hexec⟩
    rcases condBranchInfo?_movprfx_det hbr with ⟨hmov, hdet⟩
    have hfne : envM.prog.fetchState s ≠ some (.system false 0#16) := by
      rw [hfetch]; intro hc; cases hc; exact hnsvc rfl
    refine .step hrun ⟨execInstPure inst s,
      (hstd _ _ _ _ hfne).mpr (.exec hrun hfetch hnsvc (by simp [execInst, hmov, hdet, ExecResult.Rel]))⟩
      fun s' hs' => ?_
    have hs'_eq := step_det_of_fetch hfetch hnsvc hmov hdet ((hstd _ _ _ _ hfne).mp hs')
    subst hs'_eq
    have heff := forcedBranchEffects_eq_stepEffects (model := model)
      (s' := execInstPure inst s) hfetch hbr
    rw [← hact, ← hexec, heff] at ih
    exact ih

/-- Any `ModelStepReaches` derivation lifts to `DeclassReaches` with empty `sites` and `[]` leaks. -/
theorem declassReaches_nil_of_modelStepReaches {model : LeakageModel} {envM : EnvModel}
    {oracle : envM.Oracle} {splice : Bool} {done : State → List Effect → Prop}
    {s : State} {tr : List Effect}
    (h : ModelStepReaches model envM oracle done s tr) :
    DeclassReaches model envM oracle [] splice done [] s tr := by
  induction h with
  | here hdone => exact .here hdone
  | step hrun hprog _ ih => exact .stepNormal hrun rfl hprog ih

/-- `ModelStepReaches` is monotone in its postcondition. -/
theorem modelStepReaches_mono {model : LeakageModel} {envM : EnvModel} {oracle : envM.Oracle}
    {done₁ done₂ : State → List Effect → Prop} {s : State} {tr : List Effect}
    (h : ModelStepReaches model envM oracle done₁ s tr)
    (himp : ∀ sf tr', done₁ sf tr' → done₂ sf tr') :
    ModelStepReaches model envM oracle done₂ s tr := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- `SubroutineOutcomeWith` always implies `SubroutineStop`. -/
theorem subroutineStop_of_outcome {α : Type} {abi : AbiPolicy} {spec : Spec α}
    {x : α} {R : SepProp} {s0 sf : State}
    (h : SubroutineOutcomeWith abi spec x R s0 sf) :
    SubroutineStop s0 sf := by
  rcases h with ⟨hret, _, _⟩ | ⟨hpan, _⟩ | ⟨code, hex, _⟩ | ⟨hoom, _⟩
  · exact .inl hret
  · exact .inr (.inl hpan)
  · exact .inr (.inr (.inl ⟨code, hex⟩))
  · exact .inr (.inr (.inr hoom))

/-- Strict `subroutine_ct_with` is equivalent to `subroutine_ct_declass_with` with empty leakage
    `fun _ _ => []`. -/
theorem subroutine_ct_iff_declass_nil {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop} :
    subroutine_ct_with model envM abi codeLoaded entry_pc validLayout spec entryInv ↔
    subroutine_ct_declass_with model envM abi codeLoaded entry_pc validLayout spec
      (fun _ _ => []) entryInv := by
  constructor
  · intro hct
    refine ⟨[], fun oracle hval cenv envPub loc p hloc vs hvs => ?_⟩
    rcases hvs with ⟨_, rfl⟩
    obtain ⟨trace, exitEnv, exitStatus, hrun⟩ := hct oracle hval cenv envPub loc p hloc
    refine ⟨trace, exitEnv, exitStatus, ?_, ?_⟩
    · intro s R st _ hOk hpub hPre
      exact declassReaches_nil_of_modelStepReaches (hrun s R st hOk hpub hPre)
    · intro s₀ R₀ st₀ hOk hpub hPre
      exact declassReaches_nil_of_modelStepReaches
        (modelStepReaches_mono (hrun s₀ R₀ st₀ hOk hpub hPre)
          fun _ _ hd => ⟨subroutineStop_of_outcome hd.1, hd.2.1, hd.2.2.1, hd.2.2.2⟩)
  · rintro ⟨sites, hdec⟩ oracle hval cenv envPub loc p hloc
    by_cases hne : Nonempty (Sec p)
    · rcases hne with ⟨sWit⟩
      obtain ⟨trace, exitEnv, exitStatus, hreal, _⟩ :=
        hdec oracle hval cenv envPub loc p hloc [] ⟨sWit, rfl⟩
      refine ⟨trace, exitEnv, exitStatus, fun s R s0 hOk hpub hPre => ?_⟩
      exact modelStepReaches_of_declassReaches_false hstd (hreal s R s0 rfl hOk hpub hPre)
    · refine ⟨[], ⟨0#64, false, [], 0#32, 0#32⟩, .Running, fun s => (hne ⟨s⟩).elim⟩

/-! ## 3. Functional-Correctness Projection & Model Monotonicity -/

/-- Erase the accumulated trace from `ModelStepReaches` under `EnvModel.ofProgram prog`. -/
theorem stepReaches_of_modelStepReaches {model : LeakageModel} {prog : Program}
    {doneTr : State → List Effect → Prop} {done : State → Prop}
    {s : State} {tr : List Effect}
    (h : ModelStepReaches model (.ofProgram prog) () doneTr s tr)
    (himp : ∀ sf tr', doneTr sf tr' → done sf) :
    StepReaches prog done s := by
  induction h with
  | here hd => exact .here (himp _ _ hd)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Every `subroutine_ct_declass_with` contract under `EnvModel.ofProgram prog` implies the
    functional-correctness Hoare triple `subroutine_ok_with` (when `validLayout` holds). -/
theorem subroutine_ok_with_of_declass {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {prog : Program} {abi : AbiPolicy}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : Spec (Layout × Sigma Sec)} {leak : (p : Pub) → Sec p → List Declass}
    {entryInv : State → Prop}
    (hct : subroutine_ct_declass_with model (.ofProgram prog) abi codeLoaded entry_pc
      validLayout spec leak entryInv)
    (hlayout : ∀ sp loc p, validLayout sp loc p) :
    subroutine_ok_with abi prog codeLoaded entry_pc spec
      (fun s0 => entryInv s0 ∧ model.Entry s0) := by
  rcases hct with ⟨_sites, hdec⟩
  intro ⟨loc, ⟨p, s⟩⟩ R s0 haapcs ⟨hinv, hmod⟩ hcode hic hpre
  obtain ⟨_trace, _exit, _status, hreal, _⟩ :=
    hdec () trivial (CallEnv.ofState s0) () loc p (hlayout _ _ _) (leak p s) ⟨s, rfl⟩
  exact stepReaches_of_modelStepReaches
    (modelStepReaches_of_declassReaches_false (ofProgram_standardNonSvc prog)
      (hreal s R s0 rfl ⟨haapcs, rfl, hmod, hinv, hcode, hic⟩ rfl hpre))
    (fun _ _ hd => hd.1)

/-- `ComputesCT` always bundles `FnEncoding.TotalOnSecrets`. -/
theorem computesCT_implies_totalOnSecrets {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (hct : ComputesCT model envM codeLoaded entry_pc f enc abi entryInv) :
    enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv :=
  hct.1

/-- `ComputesCTDeclass` always bundles `FnEncoding.TotalOnSecrets`. -/
theorem computesCTDeclass_implies_totalOnSecrets {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {leak : (p : Pub) → Sec p → List Declass}
    {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (hct : ComputesCTDeclass model envM codeLoaded entry_pc f leak enc abi entryInv) :
    enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv :=
  hct.1

/-- `ComputesCT` under `EnvModel.ofProgram prog` implies `subroutine_ok_with`. -/
theorem computesCT_implies_subroutine_ok_with {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {prog : Program}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (hct : ComputesCT model (.ofProgram prog) codeLoaded entry_pc f enc abi entryInv)
    (hlayout : ∀ sp loc p, enc.validLayout sp loc p) :
    subroutine_ok_with abi prog codeLoaded entry_pc (enc.toSpec f)
      (fun s0 => entryInv s0 ∧ model.Entry s0) :=
  subroutine_ok_with_of_declass
    ((subroutine_ct_iff_declass_nil (ofProgram_standardNonSvc prog)).mp hct.2) hlayout

/-! ### 3a. Oracle Completeness for `EnvModel.linuxAlloc` and `EnvModel.linuxAllocRand` -/

private theorem allAnon_of_isAnon_eq {m₁ m₂ : Memory} (ha : ∀ a, m₁.isAnon a = m₂.isAnon a)
    (addr : BitVec 64) :
    ∀ n, m₁.allAnon addr n = m₂.allAnon addr n
  | 0 => rfl
  | n + 1 => by simp only [AsmCore.Mem.allAnon, ha addr, allAnon_of_isAnon_eq ha (addr + 1#64) n]

private theorem unmapNonFrozen_perm_eq {m₁ m₂ : Memory} (hp : ∀ a, m₁.perm a = m₂.perm a)
    (base : BitVec 64) (len : Nat) (a : BitVec 64) :
    (m₁.unmapNonFrozen base len).perm a = (m₂.unmapNonFrozen base len).perm a := by
  have h : ∀ m : Memory, (m.unmapNonFrozen base len).perm a =
      if ((a - base).toNat < len && !(m.perm a).frozen) = true then none else m.perm a := fun m => by
    by_cases hc : ((a - base).toNat < len && !(m.perm a).frozen) = true
    · rw [ite_eq_left hc]
      have hcell : (m.unmapNonFrozen base len).cells a = none := by
        dsimp only [AsmCore.Mem.unmapNonFrozen]; rw [ite_eq_left hc]
      simp only [AsmCore.Mem.perm, hcell]
    · rw [ite_eq_right hc]
      have hcell : (m.unmapNonFrozen base len).cells a = m.cells a := by
        dsimp only [AsmCore.Mem.unmapNonFrozen]; rw [ite_eq_right hc]
      simp only [AsmCore.Mem.perm, hcell]
  rw [h m₁, h m₂, hp a]

private theorem ite_transfer {c₁ c₂ t₁ e₁ t₂ e₂ : Prop} [Decidable c₁] [Decidable c₂]
    (h : if c₁ then t₁ else e₁) (hc : c₁ ↔ c₂) (ht : t₁ → t₂) (he : e₁ → e₂) :
    if c₂ then t₂ else e₂ := by
  by_cases h₂ : c₂
  · rw [ite_eq_left (hc.mpr h₂)] at h; rw [ite_eq_left h₂]; exact ht h
  · rw [ite_eq_right (fun h₁ => h₂ (hc.mp h₁))] at h; rw [ite_eq_right h₂]; exact he h

private theorem ite_ex_imp {α : Type} {c : Prop} [Decidable c] {P : α → Prop}
    {t₁ e₁ : Prop} {t₂ e₂ : α → Prop}
    (h : if c then t₁ else e₁)
    (ht : t₁ → ∃ r, P r ∧ t₂ r)
    (he : e₁ → ∃ r, P r ∧ e₂ r) :
    ∃ r, P r ∧ (if c then t₂ r else e₂ r) := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h
    obtain ⟨r, hp, hr⟩ := ht h
    exact ⟨r, hp, by rw [ite_eq_left hc]; exact hr⟩
  · rw [ite_eq_right hc] at h
    obtain ⟨r, hp, hr⟩ := he h
    exact ⟨r, hp, by rw [ite_eq_right hc]; exact hr⟩

private theorem or_ex_imp {α : Type} {P : α → Prop} {a₁ b₁ : Prop} {a₂ b₂ : α → Prop}
    (h : a₁ ∨ b₁)
    (ha : a₁ → ∃ r, P r ∧ a₂ r)
    (hb : b₁ → ∃ r, P r ∧ b₂ r) :
    ∃ r, P r ∧ (a₂ r ∨ b₂ r) := by
  rcases h with h | h
  · obtain ⟨r, hp, hr⟩ := ha h; exact ⟨r, hp, .inl hr⟩
  · obtain ⟨r, hp, hr⟩ := hb h; exact ⟨r, hp, .inr hr⟩

private def SameSyscallOutcome (r₁ r₂ : AsmCore.SyscallResult) : Prop :=
  r₂.status = r₁.status ∧ r₂.writeRet = r₁.writeRet ∧ r₂.ret = r₁.ret

private def IsAllocSyscallStatus (r : AsmCore.SyscallResult) : Prop :=
  (r.status = .Running ∧ r.writeRet = true) ∨
  r.status = .OutOfMemory ∨
  ∃ msg, r.status = .Exception msg

private theorem execMmapRel_mono {abi : AsmCore.SyscallAbi} {args : AsmCore.SyscallArgs}
    {m : Memory} {os : LinuxOsState} {p q : AsmCore.SyscallResult → Prop}
    (himp : ∀ r, p r → q r) (h : AsmCore.execMmapRel abi args m os p) :
    AsmCore.execMmapRel abi args m os q := by
  dsimp only [AsmCore.execMmapRel] at h ⊢
  split
  · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
  · rename_i hc; rw [ite_eq_right hc] at h
    split
    · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
    · rename_i hc; rw [ite_eq_right hc] at h
      split
      · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
      · rename_i hc; rw [ite_eq_right hc] at h
        split
        · rename_i hc; rw [ite_eq_left hc] at h
          split
          · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
          · rename_i hc; rw [ite_eq_right hc] at h
            split
            · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
            · rename_i hc; rw [ite_eq_right hc] at h
              split
              · rename_i hc; rw [ite_eq_left hc] at h
                split
                · rename_i hc; rw [ite_eq_left hc] at h
                  rcases h with h1 | h2 | h3
                  · exact Or.inl (himp _ h1)
                  · exact Or.inr (Or.inl (himp _ h2))
                  · exact Or.inr (Or.inr (himp _ h3))
                · rename_i hc; rw [ite_eq_right hc] at h; exact himp _ h
              · rename_i hc; rw [ite_eq_right hc] at h
                split
                · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
                · rename_i hc; rw [ite_eq_right hc] at h; exact himp _ h
        · rename_i hc; rw [ite_eq_right hc] at h
          split
          · rename_i hc; rw [ite_eq_left hc] at h
            split
            · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
            · rename_i hc; rw [ite_eq_right hc] at h
              split
              · rename_i hc; rw [ite_eq_left hc] at h; exact himp _ h
              · rename_i hc; rw [ite_eq_right hc] at h; exact himp _ h
          · rename_i hc; rw [ite_eq_right hc] at h
            rcases h with ⟨b, hb, hp⟩ | ⟨hn, hp⟩
            · exact .inl ⟨b, hb, himp _ hp⟩
            · exact .inr ⟨hn, himp _ hp⟩

private theorem execMremapRel_mono {abi : AsmCore.SyscallAbi} {args : AsmCore.SyscallArgs}
    {m : Memory} {os : LinuxOsState} {p q : AsmCore.SyscallResult → Prop}
    (himp : ∀ r, p r → q r) (h : AsmCore.execMremapRel abi args m os p) :
    AsmCore.execMremapRel abi args m os q := by
  unfold AsmCore.execMremapRel at h ⊢
  change (if _ then _ else _) at h ⊢
  refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
  refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
  refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
  rcases h with h | h
  · exact .inl (himp _ h)
  · right
    change (if _ then _ else _) at h ⊢
    refine ite_transfer h Iff.rfl (fun h => ?_) (fun h => ?_)
    · refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      exact ite_transfer h Iff.rfl (himp _) (himp _)
    · refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
      rcases h with h | h
      · exact .inl (himp _ h)
      · right
        change (if _ then _ else _) at h ⊢
        refine ite_transfer h Iff.rfl (fun h => ?_) (fun h => ?_)
        · refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
          refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
          refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
          exact ite_transfer h Iff.rfl (himp _) (himp _)
        · refine ite_transfer h Iff.rfl (himp _) (fun h => ?_)
          change (_ ∨ _) at h ⊢
          rcases h with ⟨b, hb, hp⟩ | ⟨hn, hp⟩
          · exact .inl ⟨b, hb, himp _ hp⟩
          · exact .inr ⟨hn, himp _ hp⟩

private theorem execMmapAt_outcome_eq
    {m₁ m₂ base₁ base₂ : Memory} {os₁ os₂ : LinuxOsState}
    {base : BitVec 64} {size : Nat} {prot : BitVec 64}
    {reclaimed oldMapped oldData : Nat}
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot  : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm) :
    let r₁ := AsmCore.execMmapAt m₁ os₁ base size prot base₁ reclaimed oldMapped oldData
    let r₂ := AsmCore.execMmapAt m₂ os₂ base size prot base₂ reclaimed oldMapped oldData
    IsAllocSyscallStatus r₁ ∧ SameSyscallOutcome r₁ r₂ := by
  have has : ∀ n, os₁.rlimitAsExceeded n = os₂.rlimitAsExceeded n := fun n => by
    simp only [AsmCore.LinuxOsState.rlimitAsExceeded, hrlim, htot]
  have hda : ∀ n, os₁.rlimitDataExceeded n = os₂.rlimitDataExceeded n := fun n => by
    simp only [AsmCore.LinuxOsState.rlimitDataExceeded, hrlim, hdata]
  dsimp only [AsmCore.execMmapAt]
  simp only [has, hda, hphys]
  split
  · split <;> exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · split
    · split <;> exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · split
      · exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      · split
        · exact ⟨.inr (.inl rfl), rfl, rfl, rfl⟩
        · exact ⟨.inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩

private theorem execMmapRel_exists_res {abi : AsmCore.SyscallAbi} {args : AsmCore.SyscallArgs}
    {m : Memory} {os : LinuxOsState} {P : AsmCore.SyscallResult → Prop}
    (h : AsmCore.execMmapRel abi args m os P) :
    ∃ r, P r ∧ AsmCore.execMmapRel abi args m os (· = r) := by
  dsimp only [AsmCore.execMmapRel] at h ⊢
  split at h
  · rename_i hc1; exact ⟨_, h, by rw [ite_eq_left hc1]⟩
  · rename_i hc1
    split at h
    · rename_i hc2; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_left hc2]⟩
    · rename_i hc2
      split at h
      · rename_i hc2b; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_left hc2b]⟩
      · rename_i hc2b
        split at h
        · rename_i hc2c
          split at h
          · rename_i hca; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc2c, ite_eq_left hca]⟩
          · rename_i hca
            split at h
            · rename_i hcb; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc2c, ite_eq_right hca, ite_eq_left hcb]⟩
            · rename_i hcb
              split at h
              · rename_i hcc
                split at h
                · rename_i hcd
                  rcases h with h1 | h2 | h3
                  · exact ⟨_, h1, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc2c, ite_eq_right hca, ite_eq_right hcb, ite_eq_left hcc, ite_eq_left hcd]; exact Or.inl rfl⟩
                  · exact ⟨_, h2, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc2c, ite_eq_right hca, ite_eq_right hcb, ite_eq_left hcc, ite_eq_left hcd]; exact Or.inr (Or.inl rfl)⟩
                  · exact ⟨_, h3, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc2c, ite_eq_right hca, ite_eq_right hcb, ite_eq_left hcc, ite_eq_left hcd]; exact Or.inr (Or.inr rfl)⟩
                · rename_i hcd; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc2c, ite_eq_right hca, ite_eq_right hcb, ite_eq_left hcc, ite_eq_right hcd]⟩
              · rename_i hcc
                split at h
                · rename_i hcd; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc2c, ite_eq_right hca, ite_eq_right hcb, ite_eq_right hcc, ite_eq_left hcd]⟩
                · rename_i hcd; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_left hc2c, ite_eq_right hca, ite_eq_right hcb, ite_eq_right hcc, ite_eq_right hcd]⟩
        · rename_i hc2c
          split at h
          · rename_i hc3
            split at h
            · rename_i hc4; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_right hc2c, ite_eq_left hc3, ite_eq_left hc4]⟩
            · rename_i hc4
              split at h
              · rename_i hc5; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_right hc2c, ite_eq_left hc3, ite_eq_right hc4, ite_eq_left hc5]⟩
              · rename_i hc5; exact ⟨_, h, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_right hc2c, ite_eq_left hc3, ite_eq_right hc4, ite_eq_right hc5]⟩
          · rename_i hc3
            rcases h with ⟨b, hb, hp⟩ | ⟨hn, hp⟩
            · exact ⟨_, hp, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_right hc2c, ite_eq_right hc3]; exact .inl ⟨b, hb, rfl⟩⟩
            · exact ⟨_, hp, by rw [ite_eq_right hc1, ite_eq_right hc2, ite_eq_right hc2b, ite_eq_right hc2c, ite_eq_right hc3]; exact .inr ⟨hn, rfl⟩⟩

private theorem execMremapRel_exists_res {abi : AsmCore.SyscallAbi} {args : AsmCore.SyscallArgs}
    {m : Memory} {os : LinuxOsState} {P : AsmCore.SyscallResult → Prop}
    (h : AsmCore.execMremapRel abi args m os P) :
    ∃ r, P r ∧ AsmCore.execMremapRel abi args m os (· = r) := by
  unfold AsmCore.execMremapRel at h ⊢
  change (if _ then _ else _) at h
  change ∃ r, P r ∧ @ite Prop _ _ _ _
  refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
  refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
  refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
  refine or_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
  change (if _ then _ else _) at h
  change ∃ r, P r ∧ @ite Prop _ _ _ _
  refine ite_ex_imp h (fun h => ?_) (fun h => ?_)
  · refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    exact ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ⟨_, h, rfl⟩)
  · refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    refine or_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
    change (if _ then _ else _) at h
    change ∃ r, P r ∧ @ite Prop _ _ _ _
    refine ite_ex_imp h (fun h => ?_) (fun h => ?_)
    · refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
      refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
      refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
      exact ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ⟨_, h, rfl⟩)
    · refine ite_ex_imp h (fun h => ⟨_, h, rfl⟩) (fun h => ?_)
      change (_ ∨ _) at h
      change ∃ r, P r ∧ (_ ∨ _)
      refine or_ex_imp h (fun ⟨b, hb, hp⟩ => ⟨_, hp, b, hb, rfl⟩) (fun ⟨hn, hp⟩ => ⟨_, hp, hn, rfl⟩)

private theorem execMmapRel_transfer_post
    {abi : AsmCore.SyscallAbi} {args₁ args₂ : AsmCore.SyscallArgs}
    {m₁ m₂ : Memory} {os₁ os₂ : LinuxOsState} {post₁ : AsmCore.SyscallResult → Prop}
    (hperm : ∀ a, m₁.perm a = m₂.perm a)
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot  : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm)
    (hstk  : os₁.isStackByte = os₂.isStackByte)
    (ha0 : args₁.a0 = args₂.a0) (ha1 : args₁.a1 = args₂.a1)
    (ha2 : args₁.a2 = args₂.a2) (ha3 : args₁.a3 = args₂.a3) (ha5 : args₁.a5 = args₂.a5)
    (h1 : AsmCore.execMmapRel abi args₁ m₁ os₁ post₁) :
    AsmCore.execMmapRel abi args₂ m₂ os₂ (fun r₂ =>
      ∃ r₁, post₁ r₁ ∧ IsAllocSyscallStatus r₁ ∧ SameSyscallOutcome r₁ r₂) := by
  dsimp only [AsmCore.execMmapRel] at h1 ⊢
  rw [ha0, ha1, ha2, ha3, ha5] at h1
  split
  · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩
  · rename_i hc; rw [ite_eq_right hc] at h1
    split
    · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
    · rename_i hc; rw [ite_eq_right hc] at h1
      split
      · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      · rename_i hc; rw [ite_eq_right hc] at h1
        split
        · rename_i hc; rw [ite_eq_left hc] at h1
          split
          · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
          · rename_i hc; rw [ite_eq_right hc] at h1
            split
            · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
            · rename_i hc; rw [ite_eq_right hc] at h1
              rw [show m₁.canMap args₂.a0 (AsmCore.pageAlignUp args₂.a1.toNat) =
                m₂.canMap args₂.a0 (AsmCore.pageAlignUp args₂.a1.toNat) from
                allPerm_of_perm_eq hperm _ _ _] at h1
              split
              · rename_i hc; rw [ite_eq_left hc] at h1
                split
                · rename_i hc; rw [ite_eq_left hc] at h1
                  rcases h1 with h1 | h1 | h1
                  · exact Or.inl ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
                  · exact Or.inr (Or.inl ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
                  · exact Or.inr (Or.inr ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
                · rename_i hc; rw [ite_eq_right hc] at h1; exact ⟨_, h1, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩
              · rename_i hc; rw [ite_eq_right hc] at h1
                split
                · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
                · rename_i hc; rw [ite_eq_right hc] at h1
                  exact ⟨_, h1, execMmapAt_outcome_eq hphys hrlim htot hdata⟩
        · rename_i hc; rw [ite_eq_right hc] at h1
          split
          · rename_i hc; rw [ite_eq_left hc] at h1
            split
            · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩
            · rename_i hc; rw [ite_eq_right hc] at h1
              rw [allPerm_of_perm_eq hperm] at h1
              split
              · rename_i hc; rw [ite_eq_left hc] at h1; exact ⟨_, h1, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩
              · rename_i hc; rw [ite_eq_right hc] at h1
                rw [countPerm_of_perm_eq hperm, countDataRw_of_perm_eq hperm, hstk,
                  show m₁.countRw args₂.a0 (AsmCore.pageAlignUp args₂.a1.toNat) =
                    m₂.countRw args₂.a0 (AsmCore.pageAlignUp args₂.a1.toNat) from
                    countPerm_of_perm_eq hperm _ _ _] at h1
                exact ⟨_, h1, execMmapAt_outcome_eq hphys hrlim htot hdata⟩
          · rename_i hc; rw [ite_eq_right hc] at h1
            rcases h1 with ⟨b, hb, hp⟩ | ⟨hn, hp⟩
            · exact .inl ⟨b, (validMmapAddr_of_perm_eq hperm _ _ _).mp hb,
                ⟨_, hp, execMmapAt_outcome_eq hphys hrlim htot hdata⟩⟩
            · have hn₂ : ¬ ∃ b, AsmCore.ValidMmapAddr abi.userVaLimit.toNat m₂ b
                  (AsmCore.pageAlignUp args₂.a1.toNat) := fun ⟨b, hb⟩ =>
                hn ⟨b, (validMmapAddr_of_perm_eq hperm _ _ _).mpr hb⟩
              exact .inr ⟨hn₂, ⟨_, hp, .inr (.inl rfl), rfl, rfl, rfl⟩⟩

private theorem execMremapRel_transfer_post
    {abi : AsmCore.SyscallAbi} {args₁ args₂ : AsmCore.SyscallArgs}
    {m₁ m₂ : Memory} {os₁ os₂ : LinuxOsState} {post₁ : AsmCore.SyscallResult → Prop}
    (hperm : ∀ a, m₁.perm a = m₂.perm a)
    (hanon : ∀ a, m₁.isAnon a = m₂.isAnon a)
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot  : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm)
    (hstk  : os₁.isStackByte = os₂.isStackByte)
    (ha0 : args₁.a0 = args₂.a0) (ha1 : args₁.a1 = args₂.a1)
    (ha2 : args₁.a2 = args₂.a2) (ha3 : args₁.a3 = args₂.a3)
    (h1 : AsmCore.execMremapRel abi args₁ m₁ os₁ post₁) :
    AsmCore.execMremapRel abi args₂ m₂ os₂ (fun r₂ =>
      ∃ r₁, post₁ r₁ ∧ IsAllocSyscallStatus r₁ ∧ SameSyscallOutcome r₁ r₂) := by
  have has : ∀ n, os₁.rlimitAsExceeded n = os₂.rlimitAsExceeded n := fun n => by
    simp only [AsmCore.LinuxOsState.rlimitAsExceeded, hrlim, htot]
  have hda : ∀ n, os₁.rlimitDataExceeded n = os₂.rlimitDataExceeded n := fun n => by
    simp only [AsmCore.LinuxOsState.rlimitDataExceeded, hrlim, hdata]
  have hcan : ∀ a n, m₁.canMap a n = m₂.canMap a n := fun a n => allPerm_of_perm_eq hperm _ a n
  unfold AsmCore.execMremapRel at h1 ⊢
  change (if _ then _ else _) at h1 ⊢
  rw [ha0, ha1, ha2, ha3] at h1
  refine ite_transfer h1 Iff.rfl (fun h => ⟨_, h, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩) (fun h1 => ?_)
  refine ite_transfer h1 Iff.rfl (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
  refine ite_transfer h1 Iff.rfl (fun h => ⟨_, h, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩) (fun h1 => ?_)
  rcases h1 with h1 | h1
  · exact .inl ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
  · right
    change (if _ then _ else _) at h1 ⊢
    refine ite_transfer h1 Iff.rfl (fun h1 => ?_) (fun h1 => ?_)
    · refine ite_transfer h1 (by simp only [hcan])
        (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
      refine ite_transfer h1 Iff.rfl (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
      exact ite_transfer h1 Iff.rfl
        (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
        (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
    · refine ite_transfer h1 (by simp only [allPerm_of_perm_eq hperm])
        (fun h => ⟨_, h, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩) (fun h1 => ?_)
      refine ite_transfer h1 (by simp only [hcan])
        (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
      refine ite_transfer h1 (by simp only [allPerm_of_perm_eq hperm])
        (fun h => ⟨_, h, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩) (fun h1 => ?_)
      refine ite_transfer h1 (by simp only [allAnon_of_isAnon_eq hanon])
        (fun h => ⟨_, h, .inr (.inr ⟨_, rfl⟩), rfl, rfl, rfl⟩) (fun h1 => ?_)
      rcases h1 with h1 | h1
      · exact .inl ⟨_, h1, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
      · right
        change (if _ then _ else _) at h1 ⊢
        refine ite_transfer h1 Iff.rfl (fun h1 => ?_) (fun h1 => ?_)
        · refine ite_transfer h1 Iff.rfl (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
          refine ite_transfer h1 (by simp only [hcan])
            (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
          refine ite_transfer h1 (by simp only [has, hda, hstk])
            (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
          exact ite_transfer h1 (by simp only [hphys])
            (fun h => ⟨_, h, .inr (.inl rfl), rfl, rfl, rfl⟩)
            (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩)
        · refine ite_transfer h1 (by simp only [has, hda, hstk])
            (fun h => ⟨_, h, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩) (fun h1 => ?_)
          change (_ ∨ _) at h1 ⊢
          rcases h1 with ⟨b, hb, hp⟩ | ⟨hn, hp⟩
          · refine .inl ⟨b, (validMmapAddr_of_perm_eq (unmapNonFrozen_perm_eq hperm _ _) _ _ _).mp hb, ?_⟩
            by_cases hc : (!decide (AsmCore.pageAlignUp args₂.a2.toNat ≤ os₂.physMemAvail + AsmCore.pageAlignUp args₂.a1.toNat)) = true
            · have hc1 : (!decide (AsmCore.pageAlignUp args₂.a2.toNat ≤ os₁.physMemAvail + AsmCore.pageAlignUp args₂.a1.toNat)) = true := by
                rwa [hphys]
              rw [ite_eq_left hc]; rw [ite_eq_left hc1] at hp
              exact ⟨_, hp, .inr (.inl rfl), rfl, rfl, rfl⟩
            · have hc1 : ¬ (!decide (AsmCore.pageAlignUp args₂.a2.toNat ≤ os₁.physMemAvail + AsmCore.pageAlignUp args₂.a1.toNat)) = true := by
                rwa [hphys]
              rw [ite_eq_right hc]; rw [ite_eq_right hc1] at hp
              exact ⟨_, hp, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩
          · have hn₂ : ¬ ∃ b, AsmCore.ValidMmapAddr abi.userVaLimit.toNat
                (m₂.unmapNonFrozen (abi.untagAddr args₂.a0)
                  (AsmCore.pageAlignUp args₂.a1.toNat))
                b (AsmCore.pageAlignUp args₂.a2.toNat) := fun ⟨b, hb⟩ =>
              hn ⟨b, (validMmapAddr_of_perm_eq
                (unmapNonFrozen_perm_eq hperm _ _) _ _ _).mpr hb⟩
            exact .inr ⟨hn₂, ⟨_, hp, .inl ⟨rfl, rfl⟩, rfl, rfl, rfl⟩⟩

private theorem execMmapRel_outcome_transfer
    {abi : AsmCore.SyscallAbi} {args₁ args₂ : AsmCore.SyscallArgs}
    {m₁ m₂ : Memory} {os₁ os₂ : LinuxOsState} {post₁ : AsmCore.SyscallResult → Prop}
    (hperm : ∀ a, m₁.perm a = m₂.perm a)
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot  : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm)
    (hstk  : os₁.isStackByte = os₂.isStackByte)
    (ha0 : args₁.a0 = args₂.a0) (ha1 : args₁.a1 = args₂.a1)
    (ha2 : args₁.a2 = args₂.a2) (ha3 : args₁.a3 = args₂.a3) (ha5 : args₁.a5 = args₂.a5)
    (h1 : AsmCore.execMmapRel abi args₁ m₁ os₁ post₁) :
    ∃ r₁ r₂, post₁ r₁ ∧ AsmCore.execMmapRel abi args₂ m₂ os₂ (· = r₂) ∧
      IsAllocSyscallStatus r₁ ∧ SameSyscallOutcome r₁ r₂ := by
  obtain ⟨r₂, ⟨r₁, hp₁, hstat, hsame⟩, hrel₂⟩ :=
    execMmapRel_exists_res (execMmapRel_transfer_post hperm hphys hrlim htot hdata hstk ha0 ha1 ha2 ha3 ha5 h1)
  exact ⟨r₁, r₂, hp₁, hrel₂, hstat, hsame⟩

private theorem execMremapRel_outcome_transfer
    {abi : AsmCore.SyscallAbi} {args₁ args₂ : AsmCore.SyscallArgs}
    {m₁ m₂ : Memory} {os₁ os₂ : LinuxOsState} {post₁ : AsmCore.SyscallResult → Prop}
    (hperm : ∀ a, m₁.perm a = m₂.perm a)
    (hanon : ∀ a, m₁.isAnon a = m₂.isAnon a)
    (hphys : os₁.physMemAvail = os₂.physMemAvail)
    (hrlim : os₁.rlimits = os₂.rlimits)
    (htot  : os₁.totalVm = os₂.totalVm)
    (hdata : os₁.dataVm = os₂.dataVm)
    (hstk  : os₁.isStackByte = os₂.isStackByte)
    (ha0 : args₁.a0 = args₂.a0) (ha1 : args₁.a1 = args₂.a1)
    (ha2 : args₁.a2 = args₂.a2) (ha3 : args₁.a3 = args₂.a3)
    (h1 : AsmCore.execMremapRel abi args₁ m₁ os₁ post₁) :
    ∃ r₁ r₂, post₁ r₁ ∧ AsmCore.execMremapRel abi args₂ m₂ os₂ (· = r₂) ∧
      IsAllocSyscallStatus r₁ ∧ SameSyscallOutcome r₁ r₂ := by
  obtain ⟨r₂, ⟨r₁, hp₁, hstat, hsame⟩, hrel₂⟩ :=
    execMremapRel_exists_res (execMremapRel_transfer_post hperm hanon hphys hrlim htot hdata hstk ha0 ha1 ha2 ha3 h1)
  exact ⟨r₁, r₂, hp₁, hrel₂, hstat, hsame⟩

private def allocOutcomeOfState (s : State) : AllocOutcome :=
  match s.status with
  | .Running => .ret (s.readReg64 Reg.x0)
  | .OutOfMemory => .oom
  | _ => .trap

private theorem allocOutcomeOfState_matches_of_status {s : State} {r : AsmCore.SyscallResult}
    {s' : State} {sve' : Arm64.SveState}
    (hrun : s.status = .Running)
    (hs' : s' = { wrapSvcState s (applySyscallResult s r) with sve := sve' })
    (hstat : IsAllocSyscallStatus r) :
    (allocOutcomeOfState s').Matches s' := by
  subst hs'
  rcases hstat with ⟨hr, _⟩ | hoom | ⟨msg, hex⟩
  · simp [allocOutcomeOfState, AllocOutcome.Matches, wrapSvcState, hr, hrun]
  · simp [allocOutcomeOfState, AllocOutcome.Matches, wrapSvcState, hoom]
  · simp only [allocOutcomeOfState, AllocOutcome.Matches, wrapSvcState, hex]
    exact ⟨msg, rfl⟩

private theorem allocOutcomeOfState_transfer_matches {s₁ s₂ : State}
    {r₁ r₂ : AsmCore.SyscallResult} {s₁' s₂' : State} {sve₁' sve₂' : Arm64.SveState}
    (hrun₁ : s₁.status = .Running) (hrun₂ : s₂.status = .Running)
    (hs₁' : s₁' = { wrapSvcState s₁ (applySyscallResult s₁ r₁) with sve := sve₁' })
    (hs₂' : s₂' = { wrapSvcState s₂ (applySyscallResult s₂ r₂) with sve := sve₂' })
    (hstat : IsAllocSyscallStatus r₁) (hsame : SameSyscallOutcome r₁ r₂) :
    (allocOutcomeOfState s₁').Matches s₂' := by
  subst hs₁' hs₂'
  rcases hsame with ⟨hstat_eq, hwr_eq, hret_eq⟩
  rcases hstat with ⟨hr, hwr⟩ | hoom | ⟨msg, hex⟩
  · have hr₂ : r₂.status = .Running := hstat_eq.trans hr
    have hwr₂ : r₂.writeRet = true := hwr_eq.trans hwr
    simp only [allocOutcomeOfState, AllocOutcome.Matches, wrapSvcState, hr, hr₂, hwr, hwr₂,
      hrun₁, hrun₂, ↓reduceIte, CpuState.readReg64, RegFile.read, RegFile.write,
      hret_eq, and_self]
  · have hoom₂ : r₂.status = .OutOfMemory := hstat_eq.trans hoom
    simp [allocOutcomeOfState, AllocOutcome.Matches, wrapSvcState, hoom, hoom₂]
  · have hex₂ : r₂.status = .Exception msg := hstat_eq.trans hex
    simp only [allocOutcomeOfState, AllocOutcome.Matches, wrapSvcState, hex, hex₂]
    exact ⟨msg, rfl⟩

private theorem isAllocSvc_elim {prog : Program} {s : State} (h : isAllocSvc prog s = true) :
    prog.fetchState s = some (.system false 0#16) ∧
    (s.readReg64 Reg.x8 = SYS_MMAP ∨ s.readReg64 Reg.x8 = SYS_MREMAP) := by
  unfold isAllocSvc at h
  cases hf : prog.fetchState s with
  | none => rw [hf] at h; cases h
  | some inst =>
    rw [hf] at h
    cases inst with
    | system isBrk imm =>
      cases isBrk with
      | true => cases h
      | false =>
        by_cases himm : imm = 0#16
        · subst himm
          rcases Bool.and_eq_true_iff.mp h with ⟨_, h⟩
          simp only [Bool.or_eq_true, beq_iff_eq] at h
          exact ⟨rfl, h⟩
        · simp [himm] at h
    | _ => cases h

private theorem isAllocSvc_pendingMovprfx {prog : Program} {s : State}
    (h : isAllocSvc prog s = true) : s.sve.pendingMovprfx = none := by
  unfold isAllocSvc at h
  cases hf : prog.fetchState s with
  | none => rw [hf] at h; cases h
  | some inst =>
    rw [hf] at h
    cases inst with
    | system isBrk imm =>
      cases isBrk with
      | true => cases h
      | false =>
        by_cases himm : imm = 0#16
        · subst himm
          rcases Bool.and_eq_true_iff.mp h with ⟨hmovB, _⟩
          cases hmp : s.sve.pendingMovprfx with
          | none => rfl
          | some _ => rw [hmp] at hmovB; cases hmovB
        · simp [himm] at h
    | _ => cases h

private theorem step_alloc_outcome_transfer {tr₁ tr₂ : List Effect} {s₁ s₁' s₂ : State}
    (hrun₁ : s₁.status = .Running) (halloc₁ : isAllocSvc Program.alloc s₁ = true)
    (hstep₁ : Step Program.alloc s₁ s₁')
    (hrun₂ : s₂.status = .Running) (halloc₂ : isAllocSvc Program.alloc s₂ = true)
    (hq : AllocQuery.ofState tr₁ s₁ = AllocQuery.ofState tr₂ s₂) :
    (allocOutcomeOfState s₁').Matches s₁' ∧
    ∃ s₂', Step Program.alloc s₂ s₂' ∧ (allocOutcomeOfState s₁').Matches s₂' := by
  obtain ⟨hf₁, hnr₁⟩ := isAllocSvc_elim halloc₁
  obtain ⟨hf₂, _⟩ := isAllocSvc_elim halloc₂
  have hmov₁ : s₁.sve.pendingMovprfx = none := isAllocSvc_pendingMovprfx halloc₁
  have hmov₂ : s₂.sve.pendingMovprfx = none := isAllocSvc_pendingMovprfx halloc₂
  have hperm : ∀ a, s₁.mem.perm a = s₂.mem.perm a :=
    fun a => congrFun (congrArg AllocQuery.perm hq) a
  have hanon : ∀ a, s₁.mem.isAnon a = s₂.mem.isAnon a :=
    fun a => congrFun (congrArg AllocQuery.isAnon hq) a
  have hphys : s₁.os.physMemAvail = s₂.os.physMemAvail := congrArg AllocQuery.physMemAvail hq
  have hrlim : s₁.os.rlimits = s₂.os.rlimits := congrArg AllocQuery.rlimits hq
  have htot  : s₁.os.totalVm = s₂.os.totalVm := congrArg AllocQuery.totalVm hq
  have hdata : s₁.os.dataVm = s₂.os.dataVm := congrArg AllocQuery.dataVm hq
  have hstk  : s₁.os.isStackByte = s₂.os.isStackByte := congrArg AllocQuery.isStackByte hq
  have hnr_eq : s₁.readReg64 Reg.x8 = s₂.readReg64 Reg.x8 := congrArg AllocQuery.nr hq
  have ha0 : s₁.readReg64 Reg.x0 = s₂.readReg64 Reg.x0 := congrArg AllocQuery.a0 hq
  have ha1 : s₁.readReg64 Reg.x1 = s₂.readReg64 Reg.x1 := congrArg AllocQuery.a1 hq
  have ha2 : s₁.readReg64 Reg.x2 = s₂.readReg64 Reg.x2 := congrArg AllocQuery.a2 hq
  have ha3 : s₁.readReg64 Reg.x3 = s₂.readReg64 Reg.x3 := congrArg AllocQuery.a3 hq
  cases hstep₁ with
  | exec _ hf hnsvc _ => rw [hf₁] at hf; cases hf; exact absurd rfl hnsvc
  | halt_unmapped _ hf => rw [hf₁] at hf; cases hf
  | exec_svc_movprfx _ _ hmp => rw [hmov₁] at hmp; cases hmp
  | exec_svc _ _ _ hsvc =>
    rcases hsvc with ⟨sRaw₁, sve₁', hrel₁, _, _, hs₁'⟩
    rcases hnr₁ with hnr₁ | hnr₁
    · have hnr₂ : s₂.readReg64 Reg.x8 = SYS_MMAP := hnr_eq.symm.trans hnr₁
      have ha5 : s₁.readReg64 Reg.x5 = s₂.readReg64 Reg.x5 := by
        have h := congrArg AllocQuery.a5 hq
        simpa [AllocQuery.ofState, hnr₁, hnr₂] using h
      have hdisp₁ : Syscall.alloc s₁ sRaw₁ = execMmapRel s₁ sRaw₁ := by
        simp only [Syscall.alloc, Syscall.dispatch, hnr₁]; rfl
      have hdisp₂ : ∀ sRaw₂, Syscall.alloc s₂ sRaw₂ = execMmapRel s₂ sRaw₂ := fun sRaw₂ => by
        simp only [Syscall.alloc, Syscall.dispatch, hnr₂]; rfl
      change Syscall.alloc s₁ sRaw₁ at hrel₁
      rw [hdisp₁] at hrel₁
      obtain ⟨r₁, r₂, hsRaw₁, hrel₂, hstat, hsame⟩ :=
        execMmapRel_outcome_transfer (args₂ := arm64Args s₂)
          hperm hphys hrlim htot hdata hstk ha0 ha1 ha2 ha3 ha5 hrel₁
      subst hsRaw₁
      refine ⟨allocOutcomeOfState_matches_of_status hrun₁ hs₁' hstat,
        { wrapSvcState s₂ (applySyscallResult s₂ r₂) with sve := s₂.sve },
        .exec_svc hrun₂ hf₂ hmov₂ ⟨applySyscallResult s₂ r₂, s₂.sve, ?_, rfl, hmov₂, rfl⟩,
        allocOutcomeOfState_transfer_matches hrun₁ hrun₂ hs₁' rfl hstat hsame⟩
      change Syscall.alloc s₂ _
      rw [hdisp₂]
      exact execMmapRel_mono (fun _ hr => by rw [hr]) hrel₂
    · have hnr₂ : s₂.readReg64 Reg.x8 = SYS_MREMAP := hnr_eq.symm.trans hnr₁
      have hdisp₁ : Syscall.alloc s₁ sRaw₁ = execMremapRel s₁ sRaw₁ := by
        simp only [Syscall.alloc, Syscall.dispatch, hnr₁]; rfl
      have hdisp₂ : ∀ sRaw₂, Syscall.alloc s₂ sRaw₂ = execMremapRel s₂ sRaw₂ := fun sRaw₂ => by
        simp only [Syscall.alloc, Syscall.dispatch, hnr₂]; rfl
      change Syscall.alloc s₁ sRaw₁ at hrel₁
      rw [hdisp₁] at hrel₁
      obtain ⟨r₁, r₂, hsRaw₁, hrel₂, hstat, hsame⟩ :=
        execMremapRel_outcome_transfer (args₂ := arm64Args s₂)
          hperm hanon hphys hrlim htot hdata hstk ha0 ha1 ha2 ha3 hrel₁
      subst hsRaw₁
      refine ⟨allocOutcomeOfState_matches_of_status hrun₁ hs₁' hstat,
        { wrapSvcState s₂ (applySyscallResult s₂ r₂) with sve := s₂.sve },
        .exec_svc hrun₂ hf₂ hmov₂ ⟨applySyscallResult s₂ r₂, s₂.sve, ?_, rfl, hmov₂, rfl⟩,
        allocOutcomeOfState_transfer_matches hrun₁ hrun₂ hs₁' rfl hstat hsame⟩
      change Syscall.alloc s₂ _
      rw [hdisp₂]
      exact execMremapRel_mono (fun _ hr => by rw [hr]) hrel₂

private theorem step_allocRand_to_alloc_of_isAllocSvc {s s' : State}
    (halloc : isAllocSvc Program.allocRand s = true) (hstep : Step Program.allocRand s s') :
    isAllocSvc Program.alloc s = true ∧ Step Program.alloc s s' := by
  obtain ⟨hf, hnr⟩ := isAllocSvc_elim halloc
  have hmov : s.sve.pendingMovprfx = none := isAllocSvc_pendingMovprfx halloc
  have hfa : Program.alloc.fetchState s = some (.system false 0#16) := hf
  have hallocA : isAllocSvc Program.alloc s = true := by
    unfold isAllocSvc
    rw [hfa, hmov]
    rcases hnr with h | h <;> simp [h]
  refine ⟨hallocA, ?_⟩
  cases hstep with
  | exec _ hf' hnsvc _ => rw [hf] at hf'; cases hf'; exact absurd rfl hnsvc
  | halt_unmapped _ hf' => rw [hf] at hf'; cases hf'
  | exec_svc_movprfx _ _ hmp => rw [hmov] at hmp; cases hmp
  | exec_svc hrun _ _ hsvc =>
    rcases hsvc with ⟨sRaw, sve', hrel, hvl, hmov', hs'⟩
    refine .exec_svc hrun hfa hmov ⟨sRaw, sve', ?_, hvl, hmov', hs'⟩
    change Syscall.alloc s sRaw
    change Syscall.allocRand s sRaw at hrel
    rcases hnr with hnr | hnr
    · have h1 : Syscall.allocRand s sRaw = execMmapRel s sRaw := by
        simp only [Syscall.allocRand, Syscall.dispatch, hnr]; rfl
      have h2 : Syscall.alloc s sRaw = execMmapRel s sRaw := by
        simp only [Syscall.alloc, Syscall.dispatch, hnr]; rfl
      rw [h2, ← h1]; exact hrel
    · have h1 : Syscall.allocRand s sRaw = execMremapRel s sRaw := by
        simp only [Syscall.allocRand, Syscall.dispatch, hnr]; rfl
      have h2 : Syscall.alloc s sRaw = execMremapRel s sRaw := by
        simp only [Syscall.alloc, Syscall.dispatch, hnr]; rfl
      rw [h2, ← h1]; exact hrel

/-- Every single-step effect emission under any `LeakageModel` retains at least one `ctHistory`
    entry (the leading `.pc s.pc` event), so `AllocQuery.ofState` history length strictly increases
    along every execution step — even across repeated `mmap` / `munmap` / `mmap` cycles returning
    identical memory states. -/
theorem ctHistory_append_stepEffects_length_gt (model : LeakageModel) (prog : Program)
    (tr : List Effect) (s s' : State) :
    (ctHistory tr).length < (ctHistory (tr ++ model.stepEffects prog s s')).length := by
  have hpos : 0 < (ctHistory (model.stepEffects prog s s')).length := by
    cases model with
    | armFeatDit _ =>
      dsimp only [LeakageModel.stepEffects, Arm64.stepEffects, ctHistory]
      cases prog.fetchState s <;>
        (simp only [List.filterMap_cons, ctEffect?, List.length_cons]; omega)
    | armFeatDitPlusFmov _ =>
      dsimp only [LeakageModel.stepEffects, Arm64.stepEffects, ctHistory]
      split <;> (cases prog.fetchState s <;>
        (simp only [List.filter_cons, isNotNonDit, ↓reduceIte, List.filterMap_cons, ctEffect?,
          List.length_cons]; omega))
    | classicCt =>
      dsimp only [LeakageModel.stepEffects, Arm64.stepEffects, ctHistory]
      cases prog.fetchState s <;>
        (simp only [List.filter_cons, isNotNonDit, ↓reduceIte, List.filterMap_cons, ctEffect?,
          List.length_cons]; omega)
  have hcat : ctHistory (tr ++ model.stepEffects prog s s') =
      ctHistory tr ++ ctHistory (model.stepEffects prog s s') := by
    simp [ctHistory, List.filterMap_append]
  rw [hcat, List.length_append]
  omega

private theorem stepReaches_allocEnv_of_all_valid_oracles
    {model : LeakageModel} {envM : EnvModel}
    (hOracle : envM.Oracle = AllocOracle)
    (hValid : ∀ o : AllocOracle, envM.Valid (hOracle ▸ o) ↔ AllocOracle.Valid o)
    (hStep : ∀ (o : AllocOracle) (tr : List Effect) (s s' : State),
      envM.step (hOracle ▸ o) tr s s' ↔
        Step envM.prog s s' ∧
        (isAllocSvc envM.prog s = true → (o (AllocQuery.ofState tr s)).Matches s'))
    (hAllocStep : ∀ s s', s.status = .Running → isAllocSvc envM.prog s = true →
      Step envM.prog s s' → isAllocSvc Program.alloc s = true ∧ Step Program.alloc s s')
    {doneTr : State → List Effect → Prop} {done : State → Prop} {s0 : State}
    (hAll : ∀ oracle : envM.Oracle, envM.Valid oracle →
      ModelStepReaches model envM oracle doneTr s0 [])
    (himp : ∀ sf tr', doneTr sf tr' → done sf) :
    StepReaches envM.prog done s0 := by
  open Classical in
  exact Classical.byContradiction fun hNotReach => by
    let stepChoice : State → Option State := fun s =>
      if h : ∃ s', Step envM.prog s s' ∧ ¬ StepReaches envM.prog done s' then
        some (Classical.choose h)
      else
        none
    let traj : Nat → Option (State × List Effect) :=
      Nat.rec (some (s0, [])) fun _ prev =>
        match prev with
        | none => none
        | some (s, tr) =>
          match stepChoice s with
          | none => none
          | some s' => some (s', tr ++ model.stepEffects envM.prog s s')
    have htraj_inv : ∀ n s tr, traj n = some (s, tr) → ¬ StepReaches envM.prog done s := by
      intro n
      induction n with
      | zero =>
        intro s tr h
        injection h with h
        cases h
        exact hNotReach
      | succ n _ =>
        intro s' tr' h
        change (match traj n with
          | none => none
          | some (s, tr) =>
            match stepChoice s with
            | none => none
            | some s'' => some (s'', tr ++ model.stepEffects envM.prog s s'')) = some (s', tr') at h
        cases hprev : traj n with
        | none => rw [hprev] at h; cases h
        | some p =>
          rw [hprev] at h
          rcases p with ⟨s, tr⟩
          dsimp only [stepChoice] at h
          by_cases hex : ∃ s'', Step envM.prog s s'' ∧ ¬ StepReaches envM.prog done s''
          · rw [dite_eq_left_of_eq_true (eq_true hex)] at h
            dsimp only at h
            injection h with h
            cases h
            exact (Classical.choose_spec hex).2
          · rw [dite_eq_right_of_eq_false (eq_false hex)] at h
            cases h
    have htraj_step : ∀ n s tr s' tr',
        traj n = some (s, tr) → traj (n + 1) = some (s', tr') →
        Step envM.prog s s' ∧ tr' = tr ++ model.stepEffects envM.prog s s' := by
      intro n s tr s' tr' hn hsucc
      change (match traj n with
        | none => none
        | some (s, tr) =>
          match stepChoice s with
          | none => none
          | some s'' => some (s'', tr ++ model.stepEffects envM.prog s s'')) = some (s', tr') at hsucc
      rw [hn] at hsucc
      dsimp only [stepChoice] at hsucc
      by_cases hex : ∃ s'', Step envM.prog s s'' ∧ ¬ StepReaches envM.prog done s''
      · rw [dite_eq_left_of_eq_true (eq_true hex)] at hsucc
        dsimp only at hsucc
        injection hsucc with hsucc
        cases hsucc
        exact ⟨(Classical.choose_spec hex).1, rfl⟩
      · rw [dite_eq_right_of_eq_false (eq_false hex)] at hsucc
        cases hsucc
    have htraj_len_lt : ∀ i j si ti sj tj, i < j →
        traj i = some (si, ti) → traj j = some (sj, tj) →
        (ctHistory ti).length < (ctHistory tj).length := by
      intro i j
      induction j with
      | zero => intro _ _ _ _ h; omega
      | succ k ih =>
        intro si ti sj tj hlt hi hsucc
        have hprev_some : ∃ sp tp, traj k = some (sp, tp) := by
          change (match traj k with
            | none => none
            | some (s, tr) =>
              match stepChoice s with
              | none => none
              | some s'' => some (s'', tr ++ model.stepEffects envM.prog s s'')) = some (sj, tj) at hsucc
          cases hk : traj k with
          | none => rw [hk] at hsucc; cases hsucc
          | some p => exact ⟨p.1, p.2, rfl⟩
        obtain ⟨sp, tp, hk⟩ := hprev_some
        have ⟨_, htrEq⟩ := htraj_step k sp tp sj tj hk hsucc
        have hgt : (ctHistory tp).length < (ctHistory tj).length := by
          rw [htrEq]
          exact ctHistory_append_stepEffects_length_gt model envM.prog tp sp sj
        by_cases hik : i = k
        · subst hik
          rw [hi] at hk
          injection hk with hk
          cases hk
          exact hgt
        · exact Nat.lt_trans (ih si ti sp tp (by omega) hi hk) hgt
    have htraj_query_inj : ∀ i j si ti sj tj,
        traj i = some (si, ti) → traj j = some (sj, tj) →
        AllocQuery.ofState ti si = AllocQuery.ofState tj sj → i = j := by
      intro i j si ti sj tj hi hj hq
      have hlen : (ctHistory ti).length = (ctHistory tj).length :=
        congrArg (fun q => q.hist.length) hq
      exact Classical.byContradiction fun hne => by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact Nat.ne_of_lt (htraj_len_lt i j si ti sj tj hlt hi hj) hlen
        · exact Nat.ne_of_gt (htraj_len_lt j i sj tj si ti hgt hj hi) hlen
    obtain ⟨baseOracle, hbase⟩ := linuxAlloc_valid_nonempty
    let OnTraj : AllocQuery → Prop := fun q =>
      ∃ (n : Nat) (s : State) (tr : List Effect) (s' : State) (tr' : List Effect),
        traj n = some (s, tr) ∧ traj (n + 1) = some (s', tr') ∧
        s.status = .Running ∧ isAllocSvc envM.prog s = true ∧ AllocQuery.ofState tr s = q
    let advOracle : AllocOracle := fun q =>
      if h : OnTraj q then
        let n := Classical.choose h
        let h1 := Classical.choose_spec h
        let s := Classical.choose h1
        let h2 := Classical.choose_spec h1
        let tr := Classical.choose h2
        let h3 := Classical.choose_spec h2
        let s' := Classical.choose h3
        allocOutcomeOfState s'
      else
        baseOracle q
    have hadv_valid : AllocOracle.Valid advOracle := by
      intro tr₂ s₂ hrun₂ halloc₂
      dsimp only [advOracle]
      split
      · rename_i h
        let n := Classical.choose h
        have h1 := Classical.choose_spec h
        let s₁ := Classical.choose h1
        have h2 := Classical.choose_spec h1
        let tr₁ := Classical.choose h2
        have h3 := Classical.choose_spec h2
        let s₁' := Classical.choose h3
        have h4 := Classical.choose_spec h3
        obtain ⟨tr₁', hn, hsucc, hrun₁, halloc₁, hq⟩ := h4
        have hstep₁ : Step envM.prog s₁ s₁' := (htraj_step n s₁ tr₁ s₁' tr₁' hn hsucc).1
        obtain ⟨halloc₁A, hstep₁A⟩ := hAllocStep s₁ s₁' hrun₁ halloc₁ hstep₁
        exact (step_alloc_outcome_transfer hrun₁ halloc₁A hstep₁A hrun₂ halloc₂ hq).2
      · exact hbase tr₂ s₂ hrun₂ halloc₂
    have hadv_traj : ∀ n s tr s' tr',
        traj n = some (s, tr) → traj (n + 1) = some (s', tr') →
        s.status = .Running → isAllocSvc envM.prog s = true →
        (advOracle (AllocQuery.ofState tr s)).Matches s' := by
      intro n s tr s' tr' hn hsucc hrun halloc
      have hon : OnTraj (AllocQuery.ofState tr s) := ⟨n, s, tr, s', tr', hn, hsucc, hrun, halloc, rfl⟩
      dsimp only [advOracle]
      rw [dite_eq_left_of_eq_true (eq_true hon)]
      let n₁ := Classical.choose hon
      have h1 := Classical.choose_spec hon
      let s₁ := Classical.choose h1
      have h2 := Classical.choose_spec h1
      let tr₁ := Classical.choose h2
      have h3 := Classical.choose_spec h2
      let s₁' := Classical.choose h3
      have h4 := Classical.choose_spec h3
      obtain ⟨tr₁', hn₁, hsucc₁, _, _, hq⟩ := h4
      have hneq : n₁ = n := htraj_query_inj n₁ n s₁ tr₁ s tr hn₁ hn hq
      have hs'eq : s₁' = s' := by
        have hcomb : some (s₁', tr₁') = some (s', tr') :=
          hsucc₁.symm.trans (by change traj (n₁ + 1) = some (s', tr'); rw [hneq]; exact hsucc)
        injection hcomb with hcomb
        exact (Prod.mk.inj hcomb).1
      change (allocOutcomeOfState s₁').Matches s'
      rw [hs'eq]
      have hstep := (htraj_step n s tr s' tr' hn hsucc).1
      obtain ⟨hallocA, hstepA⟩ := hAllocStep s s' hrun halloc hstep
      exact (step_alloc_outcome_transfer (tr₁ := tr) (tr₂ := tr) hrun hallocA hstepA hrun hallocA rfl).1
    have hM : ModelStepReaches model envM (hOracle ▸ advOracle) doneTr s0 [] :=
      hAll (hOracle ▸ advOracle) ((hValid advOracle).mpr hadv_valid)
    suffices ∀ s tr, ModelStepReaches model envM (hOracle ▸ advOracle) doneTr s tr →
        ∀ n, traj n = some (s, tr) → False from
      this s0 [] hM 0 rfl
    intro s tr hmr
    induction hmr with
    | here hdone =>
      intro n hn
      exact htraj_inv n _ _ hn (.here (himp _ _ hdone))
    | @step sCur trCur hrun hprog _ ih =>
      intro n hn
      have hnotR : ¬ StepReaches envM.prog done sCur := htraj_inv n sCur trCur hn
      have hprogP : ∃ s', Step envM.prog sCur s' := by
        rcases hprog with ⟨s', hs'⟩
        exact ⟨s', ((hStep advOracle trCur sCur s').mp hs').1⟩
      have hex : ∃ s', Step envM.prog sCur s' ∧ ¬ StepReaches envM.prog done s' :=
        Classical.byContradiction fun hno =>
          hnotR (.step hrun hprogP fun s' hs' =>
            Classical.byContradiction fun hnr' => hno ⟨s', hs', hnr'⟩)
      have hsucc : traj (n + 1) = some (Classical.choose hex,
          trCur ++ model.stepEffects envM.prog sCur (Classical.choose hex)) := by
        change (match traj n with
          | none => none
          | some (s, tr) =>
            match stepChoice s with
            | none => none
            | some s'' => some (s'', tr ++ model.stepEffects envM.prog s s'')) = _
        rw [hn]
        dsimp only [stepChoice]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hstepE : envM.step (hOracle ▸ advOracle) trCur sCur (Classical.choose hex) :=
        (hStep advOracle trCur sCur (Classical.choose hex)).mpr
          ⟨(Classical.choose_spec hex).1,
           fun halloc => hadv_traj n sCur trCur _ _ hn hsucc hrun halloc⟩
      exact ih (Classical.choose hex) hstepE (n + 1) hsucc

/-- Oracle completeness for `EnvModel.linuxAlloc`: universal `ModelStepReaches` over all valid
    `AllocOracle`s implies unconditional demonic `StepReaches Program.alloc` over every real
    allocator execution (including repeated `mmap` / `munmap` / `mmap` cycles). -/
theorem stepReaches_alloc_of_all_valid_oracles {model : LeakageModel}
    {doneTr : State → List Effect → Prop} {done : State → Prop} {s0 : State}
    (hAll : ∀ oracle : AllocOracle, AllocOracle.Valid oracle →
      ModelStepReaches model .linuxAlloc oracle doneTr s0 [])
    (himp : ∀ sf tr', doneTr sf tr' → done sf) :
    StepReaches Program.alloc done s0 :=
  stepReaches_allocEnv_of_all_valid_oracles (envM := .linuxAlloc)
    rfl (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ halloc hstep => ⟨halloc, hstep⟩) hAll himp

/-- Oracle completeness for `EnvModel.linuxAllocRand`: universal `ModelStepReaches` over all valid
    `AllocOracle`s implies unconditional demonic `StepReaches Program.allocRand`. -/
theorem stepReaches_allocRand_of_all_valid_oracles {model : LeakageModel}
    {doneTr : State → List Effect → Prop} {done : State → Prop} {s0 : State}
    (hAll : ∀ oracle : AllocOracle, AllocOracle.Valid oracle →
      ModelStepReaches model .linuxAllocRand oracle doneTr s0 [])
    (himp : ∀ sf tr', doneTr sf tr' → done sf) :
    StepReaches Program.allocRand done s0 :=
  stepReaches_allocEnv_of_all_valid_oracles (envM := .linuxAllocRand)
    rfl (fun _ => Iff.rfl) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ halloc hstep => step_allocRand_to_alloc_of_isAllocSvc halloc hstep) hAll himp

/-- Every `subroutine_ct_declass_with` contract under `EnvModel.linuxAlloc` implies the
    functional-correctness Hoare triple `subroutine_ok_with` over `Program.alloc`. -/
theorem subroutine_ok_with_of_linuxAlloc_declass {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {abi : AbiPolicy}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : Spec (Layout × Sigma Sec)} {leak : (p : Pub) → Sec p → List Declass}
    {entryInv : State → Prop}
    (hct : subroutine_ct_declass_with model .linuxAlloc abi codeLoaded entry_pc
      validLayout spec leak entryInv)
    (hlayout : ∀ sp loc p, validLayout sp loc p) :
    subroutine_ok_with abi Program.alloc codeLoaded entry_pc spec
      (fun s0 => entryInv s0 ∧ model.Entry s0) := by
  rcases hct with ⟨_sites, hdec⟩
  intro ⟨loc, ⟨p, s⟩⟩ R s0 haapcs ⟨hinv, hmod⟩ hcode hic hpre
  refine stepReaches_alloc_of_all_valid_oracles (model := model)
    (doneTr := fun sf _ => SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf)
    (fun oracle hval => ?_) (fun _ _ hd => hd)
  obtain ⟨_trace, _exit, _status, hreal, _⟩ :=
    hdec oracle hval (CallEnv.ofState s0) (LinuxVmPub.ofState s0) loc p
      (hlayout _ _ _) (leak p s) ⟨s, rfl⟩
  exact modelStepReaches_mono
    (modelStepReaches_of_declassReaches_false linuxAlloc_standardNonSvc
      (hreal s R s0 rfl ⟨haapcs, rfl, hmod, hinv, hcode, hic⟩ rfl hpre))
    (fun _ _ hd => hd.1)

/-- `ComputesCT` under `EnvModel.linuxAlloc` implies `subroutine_ok_with` over `Program.alloc`. -/
theorem computesCT_linuxAlloc_implies_subroutine_ok_with {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (hct : ComputesCT model .linuxAlloc codeLoaded entry_pc f enc abi entryInv)
    (hlayout : ∀ sp loc p, enc.validLayout sp loc p) :
    subroutine_ok_with abi Program.alloc codeLoaded entry_pc (enc.toSpec f)
      (fun s0 => entryInv s0 ∧ model.Entry s0) :=
  subroutine_ok_with_of_linuxAlloc_declass
    ((subroutine_ct_iff_declass_nil linuxAlloc_standardNonSvc).mp hct.2) hlayout

/-- Every `subroutine_ct_declass_with` contract under `EnvModel.linuxAllocRand` implies the
    functional-correctness Hoare triple `subroutine_ok_with` over `Program.allocRand`. -/
theorem subroutine_ok_with_of_linuxAllocRand_declass {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {abi : AbiPolicy}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop}
    {spec : Spec (Layout × Sigma Sec)} {leak : (p : Pub) → Sec p → List Declass}
    {entryInv : State → Prop}
    (hct : subroutine_ct_declass_with model .linuxAllocRand abi codeLoaded entry_pc
      validLayout spec leak entryInv)
    (hlayout : ∀ sp loc p, validLayout sp loc p) :
    subroutine_ok_with abi Program.allocRand codeLoaded entry_pc spec
      (fun s0 => entryInv s0 ∧ model.Entry s0) := by
  rcases hct with ⟨_sites, hdec⟩
  intro ⟨loc, ⟨p, s⟩⟩ R s0 haapcs ⟨hinv, hmod⟩ hcode hic hpre
  refine stepReaches_allocRand_of_all_valid_oracles (model := model)
    (doneTr := fun sf _ => SubroutineOutcomeWith abi spec (loc, ⟨p, s⟩) R s0 sf)
    (fun oracle hval => ?_) (fun _ _ hd => hd)
  obtain ⟨_trace, _exit, _status, hreal, _⟩ :=
    hdec oracle hval (CallEnv.ofState s0) (LinuxVmPub.ofState s0) loc p
      (hlayout _ _ _) (leak p s) ⟨s, rfl⟩
  exact modelStepReaches_mono
    (modelStepReaches_of_declassReaches_false linuxAllocRand_standardNonSvc
      (hreal s R s0 rfl ⟨haapcs, rfl, hmod, hinv, hcode, hic⟩ rfl hpre))
    (fun _ _ hd => hd.1)

/-- `ComputesCT` under `EnvModel.linuxAllocRand` implies `subroutine_ok_with` over
    `Program.allocRand`. -/
theorem computesCT_linuxAllocRand_implies_subroutine_ok_with {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel}
    {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {f : (p : Pub) → Sec p → Out p} {enc : FnEncoding Layout Pub Sec Out}
    {abi : AbiPolicy} {entryInv : State → Prop}
    (hct : ComputesCT model .linuxAllocRand codeLoaded entry_pc f enc abi entryInv)
    (hlayout : ∀ sp loc p, enc.validLayout sp loc p) :
    subroutine_ok_with abi Program.allocRand codeLoaded entry_pc (enc.toSpec f)
      (fun s0 => entryInv s0 ∧ model.Entry s0) :=
  subroutine_ok_with_of_linuxAllocRand_declass
    ((subroutine_ct_iff_declass_nil linuxAllocRand_standardNonSvc).mp hct.2) hlayout

private theorem modelStepReaches_armFeatDit_cast {d₁ d₂ : DitPolicy} {envM : EnvModel}
    {oracle : envM.Oracle} {done : State → List Effect → Prop} {s : State} {tr : List Effect}
    (h : ModelStepReaches (.armFeatDit d₁) envM oracle done s tr) :
    ModelStepReaches (.armFeatDit d₂) envM oracle done s tr := by
  induction h with
  | here hd => exact .here hd
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- `selfEnabled` subsumes `callerEnabled` (because `DitPolicy.Exit .selfEnabled` preserves an
    active caller `PSTATE.DIT = 1`). -/
theorem subroutine_ct_callerEnabled_of_selfEnabled {Layout Pub : Type} {Sec : Pub → Type}
    {envM : EnvModel} {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop}
    (h : subroutine_ct_with (.armFeatDit .selfEnabled) envM abi codeLoaded entry_pc
      validLayout spec entryInv) :
    subroutine_ct_with (.armFeatDit .callerEnabled) envM abi codeLoaded entry_pc
      validLayout spec entryInv := by
  intro oracle hval cenv envPub loc p hloc
  obtain ⟨trace, exitEnv, exitStatus, hrun⟩ := h oracle hval cenv envPub loc p hloc
  refine ⟨trace, exitEnv, exitStatus, fun s R s0 ⟨haapcs, hcenv, hdit, hinv, hcode⟩ hpub hpre => ?_⟩
  exact modelStepReaches_mono
    (modelStepReaches_armFeatDit_cast (hrun s R s0 ⟨haapcs, hcenv, ⟨trivial, hdit.2⟩, hinv, hcode⟩ hpub hpre))
    fun sf _ ⟨hout, hst, hexit, htr⟩ =>
      ⟨hout, hst, fun hret => ⟨(hexit hret).1 hdit.1, (hexit hret).2⟩, htr⟩

private theorem ctTrace?_filter_isNotNonDit :
    ∀ {tr t : List Effect}, ctTrace? tr = some t →
      ctTrace? (tr.filter isNotNonDit) = some (t.filter isNotNonDit)
  | [], t, h => by
    change some [] = some t at h
    cases h; rfl
  | e :: es, t, h => by
    simp only [ctTrace?, List.mapM_cons] at h
    cases he : ctEffect? e with
    | none => rw [he] at h; cases h
    | some e' =>
      cases hes : es.mapM ctEffect? with
      | none => rw [he, hes] at h; cases h
      | some t' =>
        rw [he, hes] at h
        change some (e' :: t') = some t at h
        cases h
        have ih := ctTrace?_filter_isNotNonDit (tr := es) (t := t') hes
        have hkeep : isNotNonDit e' = isNotNonDit e := by
          cases e with
          | varTime => simp [ctEffect?] at he
          | nonDit _ => simp [ctEffect?] at he; subst he; rfl
          | syscall ev =>
            cases ev with
            | write fd data ret =>
              cases data <;> simp [ctEffect?] at he <;> subst he <;> rfl
            | pwrite64 fd data pos ret =>
              cases data <;> simp [ctEffect?] at he <;> subst he <;> rfl
            | sendto fd data flags dest ret =>
              cases data <;> simp [ctEffect?] at he <;> subst he <;> rfl
            | recvfrom fd data trunc ret =>
              cases data <;> simp [ctEffect?] at he <;> subst he <;> rfl
            | _ => simp [ctEffect?] at he; subst he; rfl
          | _ => simp [ctEffect?] at he; subst he; rfl
        cases hk : isNotNonDit e
        · simp only [List.filter_cons, hk, hkeep, Bool.false_eq_true, ↓reduceIte]
          exact ih
        · simp only [List.filter_cons, hk, hkeep, ↓reduceIte, ctTrace?, List.mapM_cons, he]
          change (do let ys ← ctTrace? (es.filter isNotNonDit); pure (e' :: ys)) =
            some (e' :: t'.filter isNotNonDit)
          rw [ih]; rfl

private theorem modelStepReaches_to_classicCt {dit : DitPolicy} {prog : Program}
    {done : State → List Effect → Prop} {s : State} {tr : List Effect}
    (h : ModelStepReaches (.armFeatDit dit) (.ofProgram prog) () done s tr) :
    ModelStepReaches .classicCt (.ofProgram prog) ()
      (fun sf tr' => ∃ trFull, done sf trFull ∧ tr' = trFull.filter isNotNonDit)
      s (tr.filter isNotNonDit) := by
  induction h with
  | here hd => exact .here ⟨_, hd, rfl⟩
  | @step s tr hrun hprog _ ih =>
    refine .step hrun hprog fun s' hs' => ?_
    have hstep : (tr ++ LeakageModel.stepEffects (.armFeatDit dit)
          (EnvModel.ofProgram prog).prog s s').filter isNotNonDit =
        tr.filter isNotNonDit ++
          LeakageModel.stepEffects .classicCt (EnvModel.ofProgram prog).prog s s' := by
      simp [LeakageModel.stepEffects, List.filter_append]
    exact hstep ▸ ih s' hs'

/-- `armFeatDit .selfEnabled` is strictly stronger than `classicCt` on `FEAT_DIT`-capable CPUs
    (`∀ s0, entryInv s0 → s0.cpu.dit = true`, for any `ofProgram`). -/
theorem subroutine_ct_classicCt_of_armFeatDit {Layout Pub : Type} {Sec : Pub → Type}
    {prog : Program} {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop}
    (hditCpu : ∀ s0, entryInv s0 → s0.cpu.dit = true)
    (h : subroutine_ct_with (.armFeatDit .selfEnabled) (.ofProgram prog) abi codeLoaded entry_pc
      validLayout spec entryInv) :
    subroutine_ct_with .classicCt (.ofProgram prog) abi codeLoaded entry_pc
      validLayout spec entryInv := by
  intro () _ cenv () loc p hloc
  obtain ⟨trace, exitEnv, exitStatus, hrun⟩ := h () trivial cenv () loc p hloc
  refine ⟨trace.filter isNotNonDit, exitEnv, exitStatus,
    fun s R s0 ⟨haapcs, hcenv, hEntry, hinv, hcode⟩ _ hpre => ?_⟩
  have hcl := modelStepReaches_to_classicCt
    (hrun s R s0 ⟨haapcs, hcenv, ⟨trivial, hEntry.2, hditCpu s0 hinv⟩, hinv, hcode⟩ rfl hpre)
  exact modelStepReaches_mono hcl fun sf tr' ⟨trFull, ⟨hout, hst, hexit, htr⟩, hflt⟩ =>
    ⟨hout, hst, fun hret => ⟨trivial, (hexit hret).2⟩, hflt ▸ ctTrace?_filter_isNotNonDit htr⟩

/-! ## 4. First-Stop Agreement, Relational Noninterference, Self-Simulation & Negative Witnesses -/

/-- A `ModelStepReaches` derivation whose postcondition implies `SubroutineStop s0` agrees with any
    first-stop `StepsUntilTrace` ending at a non-executable return address (or non-running stop). -/
theorem modelStepReaches_stepsUntilTrace_done {model : LeakageModel} {envM : EnvModel}
    (hstd : envM.StandardNonSvc) {oracle : envM.Oracle} {s0 s sf : State}
    {done : State → List Effect → Prop} {acc tr : List Effect}
    (hdoneStop : ∀ s' t', done s' t' → SubroutineStop s0 s')
    (huntil : StepsUntilTrace model envM oracle (SubroutineStop s0) acc s sf tr)
    (hnoFetch : Returned s0 sf → envM.prog.fetchState sf = none)
    (hreach : ModelStepReaches model envM oracle done s acc) :
    done sf (acc ++ tr) := by
  induction huntil with
  | @done hist s hstop =>
    rw [List.append_nil]
    cases hreach with
    | here hd => exact hd
    | step hrun _ hnext =>
      rcases hstop with hret | hpan | ⟨code, hex⟩ | hoom
      · have hf := hnoFetch hret
        have hfne : envM.prog.fetchState s ≠ some (.system false 0#16) := by
          rw [hf]; intro hc; cases hc
        have hhalt := hnext _ ((hstd _ _ _ _ hfne).mpr (Step.halt_unmapped hrun hf))
        cases hhalt with
        | here hd =>
          have hs := hdoneStop _ _ hd
          rcases hs with ⟨_, _, h⟩ | h | ⟨_, h⟩ | h <;> cases h
        | step hrun' _ _ => simp at hrun'
      · rw [hpan] at hrun; cases hrun
      · rw [hex] at hrun; cases hrun
      · rw [hoom] at hrun; cases hrun
  | step hnot h1 _ ih =>
    cases hreach with
    | here hd => exact absurd (hdoneStop _ _ hd) hnot
    | step _ _ hnext =>
      simpa [List.append_assoc] using ih hnoFetch (hnext _ h1)

/-- Two-run relational noninterference for `subroutine_ct_declass_with`: any two valid first-stop
    runs sharing `(oracle, cenv, envPub, loc, p)` and `leak p s₁ = leak p s₂` emit `ctTraceEquiv`
    traces. -/
theorem subroutine_ct_declass_relational {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {leak : (p : Pub) → Sec p → List Declass} {entryInv : State → Prop}
    (hct : subroutine_ct_declass_with model envM abi codeLoaded entry_pc
      validLayout spec leak entryInv)
    {oracle : envM.Oracle} {cenv : CallEnv} {envPub : envM.PubState} {loc : Layout} {p : Pub}
    {s₁ s₂ : Sec p} {R₁ R₂ : SepProp} {st₁ st₂ sf₁ sf₂ : State} {tr₁ tr₂ : List Effect}
    (hval : envM.Valid oracle) (hloc : validLayout cenv.sp loc p)
    (hleak : leak p s₁ = leak p s₂)
    (hOk₁ : CtEntryOk model codeLoaded entry_pc entryInv cenv st₁)
    (hPub₁ : envM.pubState st₁ = envPub)
    (hPre₁ : st₁.mem ⊨ spec.pre (loc, ⟨p, s₁⟩) st₁ ∗ R₁)
    (hOk₂ : CtEntryOk model codeLoaded entry_pc entryInv cenv st₂)
    (hPub₂ : envM.pubState st₂ = envPub)
    (hPre₂ : st₂.mem ⊨ spec.pre (loc, ⟨p, s₂⟩) st₂ ∗ R₂)
    (hU₁ : StepsUntilTrace model envM oracle (SubroutineStop st₁) [] st₁ sf₁ tr₁)
    (hU₂ : StepsUntilTrace model envM oracle (SubroutineStop st₂) [] st₂ sf₂ tr₂)
    (hNF₁ : Returned st₁ sf₁ → envM.prog.fetchState sf₁ = none)
    (hNF₂ : Returned st₂ sf₂ → envM.prog.fetchState sf₂ = none) :
    ctTraceEquiv tr₁ tr₂ := by
  rcases hct with ⟨_sites, hdec⟩
  obtain ⟨trace, _exit, _status, hreal, _⟩ :=
    hdec oracle hval cenv envPub loc p hloc (leak p s₁) ⟨s₁, rfl⟩
  have hd₁ := modelStepReaches_stepsUntilTrace_done hstd
    (fun _ _ hd => subroutineStop_of_outcome hd.1) hU₁ hNF₁
    (modelStepReaches_of_declassReaches_false hstd (hreal s₁ R₁ st₁ rfl hOk₁ hPub₁ hPre₁))
  have hd₂ := modelStepReaches_stepsUntilTrace_done hstd
    (fun _ _ hd => subroutineStop_of_outcome hd.1) hU₂ hNF₂
    (modelStepReaches_of_declassReaches_false hstd (hreal s₂ R₂ st₂ hleak.symm hOk₂ hPub₂ hPre₂))
  simp only [List.nil_append] at hd₁ hd₂
  exact ⟨trace, hd₁.2.2.2, hd₂.2.2.2⟩

/-- Self-simulation theorem: `subroutine_ct_declass_with` yields a single static `sites : CutMap`
    such that the projected trace, terminal status, and normal-return `ExitEnv` of any real
    first-stop run on secret `s` are reproduced identically by running the *same* binary from
    *any* dummy secret state `st₀` with `leak p s` spliced in at `sites`. -/
theorem subroutine_ct_declass_self_sim {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {leak : (p : Pub) → Sec p → List Declass} {entryInv : State → Prop}
    (hct : subroutine_ct_declass_with model envM abi codeLoaded entry_pc
      validLayout spec leak entryInv) :
    ∃ (sites : CutMap),
      ∀ {oracle cenv envPub loc p} (s s₀ : Sec p) {R R₀ st st₀ sf tr},
        envM.Valid oracle → validLayout cenv.sp loc p →
        CtEntryOk model codeLoaded entry_pc entryInv cenv st →
        envM.pubState st = envPub → (st.mem ⊨ spec.pre (loc, ⟨p, s⟩) st ∗ R) →
        StepsUntilTrace model envM oracle (SubroutineStop st) [] st sf tr →
        (Returned st sf → envM.prog.fetchState sf = none) →
        CtEntryOk model codeLoaded entry_pc entryInv cenv st₀ →
        envM.pubState st₀ = envPub → (st₀.mem ⊨ spec.pre (loc, ⟨p, s₀⟩) st₀ ∗ R₀) →
        ∃ (exitEnv : ExitEnv),
          (Returned st sf → model.Exit st sf ∧ ExitEnv.ofState sf = exitEnv) ∧
          DeclassReaches model envM oracle sites true
            (fun sf₀ tr₀ =>
              SubroutineStop st₀ sf₀ ∧
              sf₀.status = sf.status ∧
              (Returned st₀ sf₀ → model.Exit st₀ sf₀ ∧ ExitEnv.ofState sf₀ = exitEnv) ∧
              ctTrace? tr₀ = ctTrace? tr)
            (leak p s) st₀ [] := by
  rcases hct with ⟨sites, hdec⟩
  refine ⟨sites, fun {oracle cenv envPub loc p} s s₀ {R R₀ st st₀ sf tr}
      hval hloc hOk hPub hPre hU hNF hOk₀ hPub₀ hPre₀ => ?_⟩
  obtain ⟨trace, exitEnv, exitStatus, hreal, hsim⟩ :=
    hdec oracle hval cenv envPub loc p hloc (leak p s) ⟨s, rfl⟩
  have hd := modelStepReaches_stepsUntilTrace_done hstd
    (fun _ _ hd => subroutineStop_of_outcome hd.1) hU hNF
    (modelStepReaches_of_declassReaches_false hstd (hreal s R st rfl hOk hPub hPre))
  simp only [List.nil_append] at hd
  refine ⟨exitEnv, hd.2.2.1, ?_⟩
  rw [hd.2.1, hd.2.2.2]
  exact hsim s₀ R₀ st₀ hOk₀ hPub₀ hPre₀

/-- `HasTraceDivergence` refutes `subroutine_ct_with` (for every `abi` and postcondition). -/
theorem not_subroutine_ct_of_traceDivergence {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop}
    (hdiv : HasTraceDivergence model envM codeLoaded entry_pc validLayout
      (fun loc p s => spec.pre (loc, ⟨p, s⟩)) entryInv) :
    ¬ subroutine_ct_with model envM abi codeLoaded entry_pc validLayout spec entryInv := by
  intro hct
  rcases hdiv with ⟨oracle, cenv, envPub, loc, p, s₁, s₂, R₁, R₂, st₁, st₂, sf₁, sf₂,
    tr₁, tr₂, t₁, t₂, hval, hloc, hOk₁, hPub₁, hPre₁, hOk₂, hPub₂, hPre₂,
    hU₁, hU₂, hNF₁, hNF₂, ht₁, ht₂, hne⟩
  have heq := subroutine_ct_declass_relational hstd
    ((subroutine_ct_iff_declass_nil hstd).mp hct)
    hval hloc rfl hOk₁ hPub₁ hPre₁ hOk₂ hPub₂ hPre₂ hU₁ hU₂ hNF₁ hNF₂
  rcases heq with ⟨t, h1, h2⟩
  rw [ht₁, Option.some.injEq] at h1
  rw [ht₂, Option.some.injEq] at h2
  exact hne (h1.trans h2.symm)

/-- `HitsVarTime` refutes `subroutine_ct_declass_with` (and therefore `subroutine_ct_with`) for
    every declassification policy `leak`. -/
theorem not_subroutine_ct_declass_of_hitsVarTime {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {leak : (p : Pub) → Sec p → List Declass} {entryInv : State → Prop}
    (hvt : HitsVarTime model envM codeLoaded entry_pc validLayout
      (fun loc p s => spec.pre (loc, ⟨p, s⟩)) entryInv) :
    ¬ subroutine_ct_declass_with model envM abi codeLoaded entry_pc
        validLayout spec leak entryInv := by
  rintro ⟨_sites, hdec⟩
  rcases hvt with ⟨oracle, cenv, loc, p, s, R, st, sf, tr,
    hval, hloc, hOk, hPre, hU, hNF, hnone⟩
  obtain ⟨trace, _exit, _status, hreal, _⟩ :=
    hdec oracle hval cenv (envM.pubState st) loc p hloc (leak p s) ⟨s, rfl⟩
  have hd := modelStepReaches_stepsUntilTrace_done hstd
    (fun _ _ hd => subroutineStop_of_outcome hd.1) hU hNF
    (modelStepReaches_of_declassReaches_false hstd (hreal s R st rfl hOk rfl hPre))
  simp only [List.nil_append, hnone] at hd
  cases hd.2.2.2

theorem not_subroutine_ct_of_hitsVarTime {Layout Pub : Type} {Sec : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} (hstd : envM.StandardNonSvc)
    {abi : AbiPolicy} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {validLayout : BitVec 64 → Layout → Pub → Prop} {spec : Spec (Layout × Sigma Sec)}
    {entryInv : State → Prop}
    (hvt : HitsVarTime model envM codeLoaded entry_pc validLayout
      (fun loc p s => spec.pre (loc, ⟨p, s⟩)) entryInv) :
    ¬ subroutine_ct_with model envM abi codeLoaded entry_pc validLayout spec entryInv :=
  fun hct => not_subroutine_ct_declass_of_hitsVarTime hstd hvt
    ((subroutine_ct_iff_declass_nil hstd).mp hct)

/-- `FnEncoding.TotalOnSecrets` rejects any encoding whose `pre` excludes even one `s : Sec p`. -/
theorem not_totalOnSecrets_of_excluded_secret {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout Pub Sec Out} {entryInv : State → Prop}
    (p : Pub) (s : Sec p)
    (hexcl : ∀ loc s0 R, ¬ (s0.mem ⊨ enc.pre loc p s s0 ∗ R)) :
    ¬ enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv := by
  rintro ⟨_, _, _, hex, hall, _⟩
  obtain ⟨sp, loc, hsp, hloc⟩ := hex p
  obtain ⟨_tpidr, _fpcr, _cpu, _envPub, hs⟩ := hall sp loc p hsp hloc
  have hdit : model.entryDit true := by
    cases model with
    | armFeatDit d | armFeatDitPlusFmov d => cases d <;> trivial
    | classicCt => trivial
  obtain ⟨s0, R, _, _, hpre⟩ := hs 0#64 true [] 0#32 hdit s
  exact hexcl loc s0 R hpre

/-! ## 5. Little-Endian Byte-Slice Round-Trip -/

theorem bvToLeBytes_length {w : Nat} (v : BitVec w) (n : Nat) :
    (bvToLeBytes v n).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [bvToLeBytes, ih]

private theorem bvWriteLeBytes_bvToLeBytes_getLsbD {w : Nat} (n : Nat) (old v : BitVec w) (i : Nat)
    (hi : i < w) (hn : i < 8 * n) :
    (bvWriteLeBytes old (bvToLeBytes v n)).getLsbD i = v.getLsbD i := by
  induction n generalizing old v i with
  | zero => omega
  | succ n ih =>
    simp only [bvToLeBytes, bvWriteLeBytes, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · simp [h8]
    · simp only [h8, decide_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.or_false]
      rw [ih (old >>> 8) (v >>> 8) (i - 8) (by omega) (by omega), BitVec.getLsbD_ushiftRight]
      congr 1; omega

theorem bvWriteLeBytes_bvToLeBytes_64 (old v : BitVec 64) :
    bvWriteLeBytes old (bvToLeBytes v 8) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact bvWriteLeBytes_bvToLeBytes_getLsbD 8 old v i hi hi

/-! ## 6. Helpers for Concrete Raw-Assembly Examples -/

private def mkRxMem (base : BitVec 64) (bs : List (BitVec 8)) : Memory :=
  ⟨fun a =>
    let off := (a - base).toNat
    match bs[off]? with
    | some b => some (some (Perm.rx, VmMeta.defaultMeta), b)
    | none => none⟩

private theorem mkRxMem_loaded (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length < 2 ^ 64) :
    CodeBytesLoaded base bs (mkRxMem base bs) := by
  intro i hi
  have hsub : (base + BitVec.ofNat 64 i - base).toNat = i := by
    have : base + BitVec.ofNat 64 i - base = BitVec.ofNat 64 i := by bv_omega
    rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hget : bs[(base + BitVec.ofNat 64 i - base).toNat]? = some (bs[i]'hi) := by
    rw [hsub, List.getElem?_eq_getElem hi]
  refine ⟨?_, ?_, ?_⟩
  · simp only [mkRxMem, Mem.perm, hget]
  · simp only [mkRxMem, AsmCore.Mem.isLazyFree, hget, VmMeta.defaultMeta]
  · simp only [mkRxMem, Mem.read8, hget]

private theorem mkRxMem_userVa (base : BitVec 64) (bs : List (BitVec 8))
    (hbound : base.toNat + bs.length ≤ USER_VA_LIMIT) :
    UserVaMapped (mkRxMem base bs) := by
  intro a hmap
  simp only [mkRxMem, Mem.perm] at hmap
  cases hget : bs[(a - base).toNat]? with
  | none => rw [hget] at hmap; cases hmap
  | some _ =>
    have hlt : (a - base).toNat < bs.length := by
      by_cases h : (a - base).toNat < bs.length
      · exact h
      · rw [List.getElem?_eq_none (by omega)] at hget; cases hget
    have hsub : (a - base).toNat = (2 ^ 64 - base.toNat + a.toNat) % 2 ^ 64 := by
      simp [BitVec.toNat_sub]
    have hbase : base.toNat < 2 ^ 64 := base.isLt
    have ha : a.toNat < 2 ^ 64 := a.isLt
    have hlim : USER_VA_LIMIT = 2 ^ 48 := rfl
    omega

private theorem sat_pure_sep_emp (m : Memory) {φ : Prop} (hφ : φ) :
    m ⊨ (⌜φ⌝ : SepProp) ∗ emp := by
  refine ⟨Heap.empty, ⟨Heap.empty, Heap.empty, ?_, ?_, ⟨rfl, hφ⟩, rfl⟩, ?_⟩
  · simp [Heap.Disjoint, Heap.empty]
  · simp [Heap.union, Heap.empty]
  · simp [Heap.Matches, Heap.GhostValid, Heap.empty]

private theorem sat_pure_sep_elim {m : Memory} {φ ψ : Prop} {R : SepProp}
    (h : m ⊨ (⌜φ⌝ : SepProp) ∗ R) (hψ : ψ) :
    φ ∧ (m ⊨ (⌜ψ⌝ : SepProp) ∗ R) := by
  rcases h with ⟨hp, ⟨h1, h2, hdisj, heq, ⟨hh1, hφ⟩, hR⟩, hmat⟩
  exact ⟨hφ, hp, ⟨h1, h2, hdisj, heq, ⟨hh1, hψ⟩, hR⟩, hmat⟩

private theorem fetchMem_of_codeBytesLoaded_word {prog : Program} {m : Memory}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {w : BitVec 32}
    (hcode : CodeBytesLoaded base bs m)
    (halign : (base + BitVec.ofNat 64 off).toNat % 4 = 0)
    (h0 : off + 3 < bs.length)
    (hw : bs[off + 3]'(by omega) ++ bs[off + 2]'(by omega) ++
          bs[off + 1]'(by omega) ++ bs[off]'(by omega) = w) :
    prog.fetchMem m (base + BitVec.ofNat 64 off) = decode w := by
  have hc0 := hcode off (by omega)
  have hc1 := hcode (off + 1) (by omega)
  have hc2 := hcode (off + 2) (by omega)
  have hc3 := hcode (off + 3) (by omega)
  have ha1 : base + BitVec.ofNat 64 off + 1#64 = base + BitVec.ofNat 64 (off + 1) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha2 : base + BitVec.ofNat 64 off + 2#64 = base + BitVec.ofNat 64 (off + 2) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha3 : base + BitVec.ofNat 64 off + 3#64 = base + BitVec.ofNat 64 (off + 3) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have ha0 : base + BitVec.ofNat 64 off + 0#64 = base + BitVec.ofNat 64 off := BitVec.add_zero _
  have hcan : m.canExec (base + BitVec.ofNat 64 off) 4 = true := by
    simp only [Mem.canExec, Mem.allPerm, ha1,
      show base + BitVec.ofNat 64 (off + 1) + 1#64 = base + BitVec.ofNat 64 (off + 2) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      show base + BitVec.ofNat 64 (off + 2) + 1#64 = base + BitVec.ofNat 64 (off + 3) by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add],
      hc0.1, hc1.1, hc2.1, hc3.1]
    rfl
  have hread : m.read32 (base + BitVec.ofNat 64 off) = w := by
    simp only [Mem.read32, ha0, ha1, ha2, ha3, hc0.2.2, hc1.2.2, hc2.2.2, hc3.2.2, hw]
  simp only [CpuProgram.fetchMem, halign, ne_eq, not_true_eq_false, ↓reduceIte, hcan,
    Bool.not_true, Bool.false_eq_true, hread]

private theorem calleeSaved_write_x0 (s : State) (v : BitVec 64) :
    CalleeSavedPreserved s (s.writeReg64 .x0 v) := by
  simp [CalleeSavedPreserved, calleeSavedVRegs, CpuState.writeReg64, CpuState.readReg64,
    RegFile.write, RegFile.read]

private theorem calleeSaved_write_v0 (s : State) (v : BitVec 64) :
    CalleeSavedPreserved s (s.writeVReg64 0#5 v) := by
  simp [CalleeSavedPreserved, calleeSavedVRegs, CpuState.writeVReg64, CpuState.writeVReg128,
    CpuState.readReg64, VRegFile.write, VRegFile.read]

private theorem step_exec_pure {prog : Program} {s : State} {inst : Instr}
    (hrun : s.status = .Running)
    (hf : prog.fetchState s = some inst)
    (hnsvc : inst ≠ .system false 0#16)
    (hmov : s.sve.pendingMovprfx = none := by first | rfl | assumption)
    (hdet : execInstCore inst s = .det (execInstPure inst s) := by rfl) :
    Step prog s (execInstPure inst s) :=
  Step.exec hrun hf hnsvc (by simp [execInst, hmov, hdet, ExecResult.Rel])

private def ditCpu : CpuProfile := { CpuProfile.baseline with dit := true }

private theorem ditCpu_valid : ditCpu.Valid := by decide

private def mkRegState (m : Memory) (cenv : CallEnv) (p s : BitVec 64) : State :=
  ({ pc := 0x1000#64, sp := cenv.sp, tpidrEl0 := cenv.tpidrEl0, dit := cenv.dit,
     exclFails := cenv.exclFails, fpcr := cenv.fpcr, fpsr := cenv.fpsr,
     cpu := cenv.cpu,
     mem := m, os := {} } : State)
    |>.writeReg64 .x0 p |>.writeReg64 .x1 s |>.writeReg64 Reg.lr cenv.lr

private def defaultCenv : CallEnv :=
  { sp := 0x2000#64, lr := 0xdead0000#64, tpidrEl0 := 0#64, dit := true, exclFails := [],
    cpu := ditCpu }

private theorem mkRegState_cenv (m : Memory) (cenv : CallEnv) (p s : BitVec 64) :
    CallEnv.ofState (mkRegState m cenv p s) = cenv := by
  cases cenv
  simp [CallEnv.ofState, mkRegState, CpuState.writeReg64, CpuState.readReg64,
    RegFile.write, RegFile.read]

private theorem mkRegState_x0 (m : Memory) (cenv : CallEnv) (p s : BitVec 64) :
    (mkRegState m cenv p s).readReg64 .x0 = p := by
  simp [mkRegState, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]

private theorem mkRegState_x1 (m : Memory) (cenv : CallEnv) (p s : BitVec 64) :
    (mkRegState m cenv p s).readReg64 .x1 = s := by
  simp [mkRegState, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]

/-! ## 7. Concrete Positive & Negative Assembly Examples -/

/-- Register encoding with trivial `Layout := Unit`: public `p` in `X0`, secret `s` in `X1`,
    output `y` in `X0`. -/
def regPairEnc : FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  pre  _ p s   s0   := ⌜s0.readReg64 .x0 = p ∧ s0.readReg64 .x1 = s⌝
  post _ _ _ y _ sf := ⌜sf.readReg64 .x0 = y⌝

/-- `ADD X0, X0, X1` (`0x8b010000`); `RET` (`0xd65f03c0`). -/
def addRetBytes : List (BitVec 8) :=
  leBytes32 0x8b010000#32 ++ leBytes32 0xd65f03c0#32

/-- Reusable full-domain realizability witness for `regPairEnc` on any code snippet at `0x1000`. -/
private theorem regPairEnc_totalOnSecrets (model : LeakageModel) (bs : List (BitVec 8))
    (hlen : bs.length < 2 ^ 64) (hbound : (0x1000#64 : BitVec 64).toNat + bs.length ≤ USER_VA_LIMIT) :
    regPairEnc.TotalOnSecrets model .noSyscalls (CodeBytesLoaded 0x1000#64 bs) 0x1000#64 := by
  let m := mkRxMem 0x1000#64 bs
  refine ⟨⟨0#64⟩, fun _ => ⟨0#64⟩, ⟨(), trivial⟩, fun _ => ⟨0x2000#64, (), by decide, trivial⟩, ?_, ?_⟩
  · intro sp () p hsp _
    refine ⟨0#64, 0#32, ditCpu, (), fun lr dit exclFails fpsr hdit s =>
      ⟨mkRegState m { sp, lr, tpidrEl0 := 0#64, dit, exclFails, fpcr := 0#32, fpsr, cpu := ditCpu } p s, emp, ?_, rfl, ?_⟩⟩
    · refine ⟨⟨rfl, rfl, ?_, rfl⟩, mkRegState_cenv m _ p s, ?_,
        ⟨mkRxMem_userVa _ _ hbound, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, rfl⟩,
        mkRxMem_loaded _ _ hlen, fun _ _ => rfl⟩
      · simp [CpuState.spAligned, mkRegState, CpuState.writeReg64, hsp]
      · have hval : ditCpu.Valid := by decide
        cases model with
        | classicCt => exact ⟨trivial, hval⟩
        | armFeatDit dp => cases dp <;> exact ⟨hdit, hval, rfl⟩
        | armFeatDitPlusFmov dp => cases dp <;> exact ⟨hdit, hval, rfl⟩
    · exact sat_pure_sep_emp _ ⟨mkRegState_x0 m _ p s, mkRegState_x1 m _ p s⟩
  · intro cenv () () p _ _ s0₁ _ ⟨⟨_, _, hsp, _⟩, hcenv, hdit, hwf, _, _⟩ _ _ s₂
    have hsp' : (cenv.sp &&& 0b1111#64) = 0#64 := by
      have : s0₁.sp = cenv.sp := congrArg CallEnv.sp hcenv
      simpa [CpuState.spAligned, this] using hsp
    have hdit' : model.Entry (mkRegState m cenv p s₂) := by
      have hd : s0₁.dit = cenv.dit := congrArg CallEnv.dit hcenv
      have hc : s0₁.cpu = cenv.cpu := congrArg CallEnv.cpu hcenv
      cases model <;> simpa [LeakageModel.Entry, mkRegState, CpuState.writeReg64, ← hd, ← hc] using hdit
    have hfpcr' : cenv.fpcr = 0#32 :=
      (congrArg CallEnv.fpcr hcenv).symm.trans hwf.2.2.2
    refine ⟨mkRegState m cenv p s₂, emp, ?_, rfl, ?_⟩
    · refine ⟨⟨rfl, rfl, ?_, rfl⟩, mkRegState_cenv m cenv p s₂, hdit',
        ⟨mkRxMem_userVa _ _ hbound, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, hfpcr'⟩,
        mkRxMem_loaded _ _ hlen, fun _ _ => rfl⟩
      simp [CpuState.spAligned, mkRegState, CpuState.writeReg64, hsp']
    · exact sat_pure_sep_emp _ ⟨mkRegState_x0 m cenv p s₂, mkRegState_x1 m cenv p s₂⟩

/-- Full-domain realizability: `regPairEnc` encodes *every* 64-bit secret `s` at every `p`. -/
theorem add_ret_totalOnSecrets :
    regPairEnc.TotalOnSecrets (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 addRetBytes) 0x1000#64 :=
  regPairEnc_totalOnSecrets (.armFeatDit .callerEnabled) addRetBytes (by decide) (by decide)

/-- `ADD X0, X0, X1; RET` computes `fun p s => p + s` in strict constant time under
    `LeakageModel.armFeatDit .callerEnabled` and `EnvModel.noSyscalls`. -/
theorem add_ret_computesCT :
    ComputesCT (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 addRetBytes) 0x1000#64
      (fun p s => p + s) regPairEnc := by
  refine ⟨add_ret_totalOnSecrets, ?_⟩
  intro () _ cenv () () p _
  refine ⟨[.pc 0x1000#64, .pc 0x1004#64], ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running,
    fun s R s0 hOk _ hPre => ?_⟩
  rcases hOk with ⟨⟨hpc, hrun, _hsp, hmov⟩, hcenv, ⟨hdit, _hcpu⟩, _hinv, hcode, hic⟩
  rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1⟩, _⟩
  have hf0 : Program.noSyscalls.fetchMem s0.mem 0x1000#64 =
      some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0x8b010000#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem s0.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hns0 : Instr.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0 ≠
      .system false 0#16 := by intro h; cases h
  have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
  have hf0s : Program.noSyscalls.fetchState s0 =
      some (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) := by
    rw [fetchState_eq_fetchMem_of_codeIcacheSynced (off := 0) hic hpc (by decide), hpc]; exact hf0
  refine .step hrun ⟨_, step_exec_pure hrun hf0s hns0 hmov⟩ fun s1 hs1 => ?_
  have hs1_eq := step_det_of_fetch hf0s hns0 hmov rfl hs1; subst hs1_eq
  have heff0 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls s0
      (execInstPure (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) s0) =
      [.pc 0x1000#64] := by
    simp [LeakageModel.stepEffects, stepEffects, hpc, hf0s, instEffects, instEffectsBase,
      isDitCovered, show s0.dit = true from hdit]
  change ModelStepReaches _ _ _ _ _ ([] ++ _)
  rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff0]
  have hs1_simp :
      execInstPure (.addSubShift .W64 .ADD (.gpr 0#5) (.gpr 0#5) (.gpr 1#5) .LSL 0) s0 =
        (s0.writeReg64 .x0 (p + s)).advancePC := by
    have hadd : (AddWithCarry64 p (shift64 s .LSL 0) false).1 = p + s := by
      simp only [AddWithCarry64, shift64, Nat.zero_mod, BitVec.shiftLeft_zero,
        Bool.false_eq_true, ↓reduceIte]
      bv_omega
    simp only [execInstPure, execAddSubShift, shiftVal, evalAddSub, CpuState.readReg,
      CpuState.writeReg, show s0.readReg64 (.gpr 0#5) = p from hx0,
      show s0.readReg64 (.gpr 1#5) = s from hx1, Bool.false_eq_true, ↓reduceIte, hadd]
  rw [hs1_simp]
  have hpc1 : (s0.writeReg64 .x0 (p + s)).advancePC.pc = 0x1004#64 := by
    simp [CpuState.advancePC, CpuState.writeReg64, hpc]
  have hf1' : Program.noSyscalls.fetchState (s0.writeReg64 .x0 (p + s)).advancePC =
      some (.ret (.gpr 30#5)) := by
    rw [fetchState_eq_fetchMem_of_codeIcacheSynced (s := (s0.writeReg64 .x0 (p + s)).advancePC)
      (off := 4) hic hpc1 (by decide), hpc1]; exact hf1
  refine .step hrun ⟨_, step_exec_pure hrun hf1' hns1 hmov⟩ fun s2 hs2 => ?_
  have hs2_eq := step_det_of_fetch hf1' hns1 hmov rfl hs2; subst hs2_eq
  have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
      (s0.writeReg64 .x0 (p + s)).advancePC
      (execInstPure (.ret (.gpr 30#5)) (s0.writeReg64 .x0 (p + s)).advancePC) =
      [.pc 0x1004#64] := by
    rw [LeakageModel.stepEffects, stepEffects, hf1', hpc1]
    simp [instEffects, instEffectsBase, isDitCovered, CpuState.advancePC, CpuState.writeReg64,
      show s0.dit = true from hdit]
  rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
  refine .here ⟨.inl ⟨?_, ?_, ?_⟩, hrun, fun _ => ⟨hdit, ?_⟩, rfl⟩
  · refine ⟨?_, rfl, hrun⟩
    simp [execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
      CpuState.readReg64, RegFile.write, RegFile.read]
  · exact ⟨⟨rfl, calleeSaved_write_x0 s0 (p + s)⟩, trivial, rfl⟩
  · have hx0' : (execInstPure (.ret (.gpr 30#5))
        (s0.writeReg64 .x0 (p + s)).advancePC).readReg64 .x0 = p + s := by
      simp [execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeReg64,
        CpuState.readReg64, RegFile.write, RegFile.read]
    exact (sat_pure_sep_elim hPre hx0').2
  · cases hcenv; rfl

/-- `FMOV D0, X1` (`0x9e670020`); `RET` (`0xd65f03c0`). -/
def fmovRetBytes : List (BitVec 8) :=
  leBytes32 0x9e670020#32 ++ leBytes32 0xd65f03c0#32

/-- Under strict `armFeatDit .callerEnabled`, bitwise `FMOV D0, X1` on a secret `X1` exposes `X1`
    via `.nonDit` and therefore satisfies `HasTraceDivergence`. -/
theorem fmov_secret_diverges_strict :
    HasTraceDivergence (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 fmovRetBytes) 0x1000#64
      regPairEnc.validLayout regPairEnc.pre := by
  let m := mkRxMem 0x1000#64 fmovRetBytes
  let st0 := mkRegState m defaultCenv 0#64 0#64
  let st1 := mkRegState m defaultCenv 0#64 1#64
  let i0 := Instr.fmovGprVec true 0b01#2 0b00#2 0b111#3 1#5 0#5
  let i1 := Instr.ret (.gpr 30#5)
  have hload : CodeBytesLoaded 0x1000#64 fmovRetBytes m := mkRxMem_loaded _ _ (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0x9e670020#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  let mid0 := execInstPure i0 st0
  let sf0 := execInstPure i1 mid0
  let mid1 := execInstPure i0 st1
  let sf1 := execInstPure i1 mid1
  have hmid0 : execInstPure i0 st0 = (st0.writeVReg64 0#5 0#64).advancePC := by
    simp [i0, execInstPure, Reg.fromZRBits, st0, mkRegState_x1]
  have hmid1 : execInstPure i0 st1 = (st1.writeVReg64 0#5 1#64).advancePC := by
    simp [i0, execInstPure, Reg.fromZRBits, st1, mkRegState_x1]
  have hU0 : StepsUntilTrace (.armFeatDit .callerEnabled) .noSyscalls ()
      (SubroutineStop st0) [] st0 sf0 _ :=
    .step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;> first | cases h | exact absurd h (by decide))
      (step_exec_pure rfl (by rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf0) (by decide))
      (.step (by rw [hmid0]; rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;>
                first | cases h | exact absurd h (by decide))
        (step_exec_pure (by rw [hmid0]; rfl)
          (by rw [hmid0, fetchState_eq_fetchMem (fun _ => rfl)]; exact hf1) (by decide)
          (by rw [hmid0]; rfl))
        (.done (.inl ⟨by decide, by decide, by decide⟩)))
  have hU1 : StepsUntilTrace (.armFeatDit .callerEnabled) .noSyscalls ()
      (SubroutineStop st1) [] st1 sf1 _ :=
    .step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;> first | cases h | exact absurd h (by decide))
      (step_exec_pure rfl (by rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf0) (by decide))
      (.step (by rw [hmid1]; rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;>
                first | cases h | exact absurd h (by decide))
        (step_exec_pure (by rw [hmid1]; rfl)
          (by rw [hmid1, fetchState_eq_fetchMem (fun _ => rfl)]; exact hf1) (by decide)
          (by rw [hmid1]; rfl))
        (.done (.inl ⟨by decide, by decide, by decide⟩)))
  refine ⟨(), defaultCenv, (), (), 0#64, 0#64, 1#64, emp, emp, st0, st1, sf0, sf1, _, _,
    [.pc 0x1000#64, .nonDit [0#64], .pc 0x1004#64],
    [.pc 0x1000#64, .nonDit [1#64], .pc 0x1004#64],
    trivial, trivial,
    ⟨⟨rfl, rfl, by decide, rfl⟩, mkRegState_cenv .., ⟨rfl, by decide, rfl⟩,
      ⟨mkRxMem_userVa _ _ (by decide), ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, hload, fun _ _ => rfl⟩,
    rfl, sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩,
    ⟨⟨rfl, rfl, by decide, rfl⟩, mkRegState_cenv .., ⟨rfl, by decide, rfl⟩,
      ⟨mkRxMem_userVa _ _ (by decide), ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, hload, fun _ _ => rfl⟩,
    rfl, sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩,
    hU0, hU1,
    fun _ => by
      apply fetchState_none_of_fetchMem_none (prog := Program.noSyscalls)
      have hmem : sf0.mem = m := by simp [sf0, mid0, i1, hmid0, execInstPure, CpuState.setPC,
        CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, st0, mkRegState,
        CpuState.writeReg64]
      rw [hmem, show sf0.pc = 0xdead0000#64 by decide]; exact hnoLr,
    fun _ => by
      apply fetchState_none_of_fetchMem_none (prog := Program.noSyscalls)
      have hmem : sf1.mem = m := by simp [sf1, mid1, i1, hmid1, execInstPure, CpuState.setPC,
        CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, st1, mkRegState,
        CpuState.writeReg64]
      rw [hmem, show sf1.pc = 0xdead0000#64 by decide]; exact hnoLr,
    by decide +kernel, by decide +kernel, by decide⟩

/-- Under `armFeatDitPlusFmov .callerEnabled`, `FMOV D0, X1; RET` satisfies `ComputesCT`. -/
theorem fmov_secret_computesCT_plusFmov :
    ComputesCT (.armFeatDitPlusFmov .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 fmovRetBytes) 0x1000#64
      (fun p _ => p) regPairEnc := by
  refine ⟨regPairEnc_totalOnSecrets (.armFeatDitPlusFmov .callerEnabled) fmovRetBytes
    (by decide) (by decide), ?_⟩
  intro () _ cenv () () p _
  refine ⟨[.pc 0x1000#64, .pc 0x1004#64], ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running,
    fun s R s0 hOk _ hPre => ?_⟩
  rcases hOk with ⟨⟨hpc, hrun, _hsp, hmov⟩, hcenv, ⟨hdit, _hcpu⟩, _hinv, hcode, hic⟩
  rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1⟩, _⟩
  let i0 := Instr.fmovGprVec true 0b01#2 0b00#2 0b111#3 1#5 0#5
  have hf0 : Program.noSyscalls.fetchMem s0.mem 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0x9e670020#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem s0.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
  have hns0 : i0 ≠ .system false 0#16 := by decide
  have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
  have hf0s : Program.noSyscalls.fetchState s0 = some i0 := by
    rw [fetchState_eq_fetchMem_of_codeIcacheSynced (off := 0) hic hpc (by decide), hpc]; exact hf0
  refine .step hrun ⟨_, step_exec_pure hrun hf0s hns0 hmov⟩ fun s1 hs1 => ?_
  have hs1_eq := step_det_of_fetch hf0s hns0 hmov rfl hs1; subst hs1_eq
  have heff0 : LeakageModel.stepEffects (.armFeatDitPlusFmov .callerEnabled) Program.noSyscalls s0
      (execInstPure i0 s0) = [.pc 0x1000#64] := by
    simp [LeakageModel.stepEffects, isBitwiseFmovAt, stepEffects, hpc, hf0s, i0,
      fmovGprVecIsBitwise, instEffects, instEffectsBase, isDitCovered, nonDitDataVals,
      show s0.dit = true from hdit, List.filter, isNotNonDit, Effect.pc, Effect.nonDit]
  rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff0]
  have hs1_simp : execInstPure i0 s0 = (s0.writeVReg64 0#5 s).advancePC := by
    simp [i0, execInstPure, Reg.fromZRBits, show s0.readReg64 (.gpr 1#5) = s from hx1]
  rw [hs1_simp]
  have hpc1 : (s0.writeVReg64 0#5 s).advancePC.pc = 0x1004#64 := by
    simp [CpuState.advancePC, CpuState.writeVReg64, CpuState.writeVReg128, hpc]
  have hf1' : Program.noSyscalls.fetchState (s0.writeVReg64 0#5 s).advancePC =
      some (.ret (.gpr 30#5)) := by
    rw [fetchState_eq_fetchMem_of_codeIcacheSynced (s := (s0.writeVReg64 0#5 s).advancePC)
      (off := 4) hic hpc1 (by decide), hpc1]; exact hf1
  refine .step hrun ⟨_, step_exec_pure hrun hf1' hns1 hmov⟩ fun s2 hs2 => ?_
  have hs2_eq := step_det_of_fetch hf1' hns1 hmov rfl hs2; subst hs2_eq
  have heff1 : LeakageModel.stepEffects (.armFeatDitPlusFmov .callerEnabled) Program.noSyscalls
      (s0.writeVReg64 0#5 s).advancePC
      (execInstPure (.ret (.gpr 30#5)) (s0.writeVReg64 0#5 s).advancePC) =
      [.pc 0x1004#64] := by
    rw [LeakageModel.stepEffects, isBitwiseFmovAt, stepEffects, hf1', hpc1]
    simp [instEffects, instEffectsBase, isDitCovered, CpuState.advancePC, CpuState.writeVReg64,
      CpuState.writeVReg128, show s0.dit = true from hdit]
  rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
  refine .here ⟨.inl ⟨?_, ?_, ?_⟩, hrun, fun _ => ⟨hdit, ?_⟩, rfl⟩
  · refine ⟨?_, rfl, hrun⟩
    simp [execInstPure, CpuState.setPC, CpuState.advancePC, CpuState.writeVReg64,
      CpuState.writeVReg128, CpuState.readReg64]
  · exact ⟨⟨rfl, calleeSaved_write_v0 s0 s⟩, trivial, rfl⟩
  · exact (sat_pure_sep_elim hPre hx0).2
  · cases hcenv; rfl

/-- `SCVTF D0, X1` (`0x9e620020`); `RET` (`0xd65f03c0`). -/
def scvtfRetBytes : List (BitVec 8) :=
  leBytes32 0x9e620020#32 ++ leBytes32 0xd65f03c0#32

/-- FP conversion `SCVTF D0, X1; RET` triggers `HitsVarTime` even under `classicCt`. -/
theorem scvtf_hitsVarTime :
    HitsVarTime .classicCt .noSyscalls
      (CodeBytesLoaded 0x1000#64 scvtfRetBytes) 0x1000#64
      regPairEnc.validLayout regPairEnc.pre := by
  let m := mkRxMem 0x1000#64 scvtfRetBytes
  let st := mkRegState m defaultCenv 0#64 0#64
  let i0 := Instr.fmovGprVec true 0b01#2 0b00#2 0b010#3 1#5 0#5
  let i1 := Instr.ret (.gpr 30#5)
  have hload : CodeBytesLoaded 0x1000#64 scvtfRetBytes m := mkRxMem_loaded _ _ (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0x9e620020#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  let mid := execInstPure i0 st
  let sf := execInstPure i1 mid
  have hmid_pc : mid.pc = 0x1004#64 := by decide +kernel
  have hmid_run : mid.status = .Running := by decide +kernel
  have hmid_mem : mid.mem = m := by
    have hfpcr : st.fpcr = 0#32 := rfl
    simp [mid, i0, execInstPure, hfpcr, fpcrRModeMask, CpuState.advancePC, CpuState.orFpsr,
      CpuState.writeVReg64, CpuState.writeVReg128]
    rfl
  have hmid_ic : ∀ a, mid.icache a = .synced := fun _ => by
    have hfpcr : st.fpcr = 0#32 := rfl
    simp [mid, i0, execInstPure, hfpcr, fpcrRModeMask, CpuState.advancePC, CpuState.orFpsr,
      CpuState.writeVReg64, CpuState.writeVReg128]
    rfl
  have hmid_mov : mid.sve.pendingMovprfx = none := by
    have hfpcr : st.fpcr = 0#32 := rfl
    simp [mid, i0, execInstPure, hfpcr, fpcrRModeMask, CpuState.advancePC, CpuState.orFpsr,
      CpuState.writeVReg64, CpuState.writeVReg128]
    rfl
  have hU : StepsUntilTrace .classicCt .noSyscalls () (SubroutineStop st) [] st sf _ :=
    .step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;> first | cases h | exact absurd h (by decide))
      (step_exec_pure rfl (by rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf0) (by decide))
      (.step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;>
                first | (rw [hmid_run] at h; cases h) | (rw [hmid_pc] at h; exact absurd h (by decide)))
        (step_exec_pure hmid_run (by rw [fetchState_eq_fetchMem hmid_ic, hmid_mem, hmid_pc]; exact hf1) (by decide) hmid_mov)
        (.done (.inl ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩)))
  refine ⟨(), defaultCenv, (), 0#64, 0#64, emp, st, sf, _,
    trivial, trivial,
    ⟨⟨rfl, rfl, by decide, rfl⟩, mkRegState_cenv .., ⟨trivial, ditCpu_valid⟩,
      ⟨mkRxMem_userVa _ _ (by decide), ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, hload, fun _ _ => rfl⟩,
    sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩,
    hU,
    fun _ => by
      apply fetchState_none_of_fetchMem_none (prog := Program.noSyscalls)
      have hsf_mem : sf.mem = m := by
        simpa [sf, i1, execInstPure, CpuState.setPC] using hmid_mem
      rw [hsf_mem, show sf.pc = 0xdead0000#64 by decide +kernel]; exact hnoLr,
    by decide +kernel⟩

/-- `CBZ X1, .+4` (`0xb4000021`); `RET` (`0xd65f03c0`). Both branches land on `0x1004` (`RET`). -/
def cbzRetBytes : List (BitVec 8) :=
  leBytes32 0xb4000021#32 ++ leBytes32 0xd65f03c0#32

/-- `CBZ X1, .+4; RET` diverges on `s₁ = 0` vs `s₂ = 1` via `Effect.branch` even though both runs
    visit the exact same PCs `[0x1000, 0x1004]`. -/
theorem cbz_fallthrough_hasTraceDivergence :
    HasTraceDivergence (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 cbzRetBytes) 0x1000#64
      regPairEnc.validLayout regPairEnc.pre := by
  let m := mkRxMem 0x1000#64 cbzRetBytes
  let st0 := mkRegState m defaultCenv 0#64 0#64
  let st1 := mkRegState m defaultCenv 0#64 1#64
  let i0 := Instr.cbz .W64 false (.gpr 1#5) 4#64
  let i1 := Instr.ret (.gpr 30#5)
  let mid0 := execInstPure i0 st0
  let sf0 := execInstPure i1 mid0
  let mid1 := execInstPure i0 st1
  let sf1 := execInstPure i1 mid1
  have hload : CodeBytesLoaded 0x1000#64 cbzRetBytes m := mkRxMem_loaded _ _ (by decide)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0xb4000021#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  have hmid0 : execInstPure i0 st0 = st0.setPC 0x1004#64 := by
    simp [i0, execInstPure, CpuState.readReg, st0, mkRegState, CpuState.writeReg64,
      CpuState.readReg64, RegFile.write, RegFile.read]
  have hmid1 : execInstPure i0 st1 = st1.advancePC := by
    simp [i0, execInstPure, CpuState.readReg, st1, mkRegState_x1]
  have hU0 : StepsUntilTrace (.armFeatDit .callerEnabled) .noSyscalls ()
      (SubroutineStop st0) [] st0 sf0 _ :=
    .step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;> first | cases h | exact absurd h (by decide))
      (step_exec_pure rfl (by rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf0) (by decide))
      (.step (by rw [hmid0]; rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;>
                first | cases h | exact absurd h (by decide))
        (step_exec_pure (by rw [hmid0]; rfl)
          (by rw [hmid0, fetchState_eq_fetchMem (fun _ => rfl)]; exact hf1) (by decide)
          (by rw [hmid0]; rfl))
        (.done (.inl ⟨by decide, by decide, by decide⟩)))
  have hU1 : StepsUntilTrace (.armFeatDit .callerEnabled) .noSyscalls ()
      (SubroutineStop st1) [] st1 sf1 _ :=
    .step (by rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;> first | cases h | exact absurd h (by decide))
      (step_exec_pure rfl (by rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf0) (by decide))
      (.step (by rw [hmid1]; rintro (⟨h, _, _⟩ | h | ⟨_, h⟩ | h) <;>
                first | cases h | exact absurd h (by decide))
        (step_exec_pure (by rw [hmid1]; rfl)
          (by rw [hmid1, fetchState_eq_fetchMem (fun _ => rfl)]; exact hf1) (by decide)
          (by rw [hmid1]; rfl))
        (.done (.inl ⟨by decide, by decide, by decide⟩)))
  refine ⟨(), defaultCenv, (), (), 0#64, 0#64, 1#64, emp, emp, st0, st1, sf0, sf1, _, _,
    [.pc 0x1000#64, .branch true, .pc 0x1004#64],
    [.pc 0x1000#64, .branch false, .pc 0x1004#64],
    trivial, trivial,
    ⟨⟨rfl, rfl, by decide, rfl⟩, mkRegState_cenv .., ⟨rfl, by decide, rfl⟩,
      ⟨mkRxMem_userVa _ _ (by decide), ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, hload, fun _ _ => rfl⟩,
    rfl, sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩,
    ⟨⟨rfl, rfl, by decide, rfl⟩, mkRegState_cenv .., ⟨rfl, by decide, rfl⟩,
      ⟨mkRxMem_userVa _ _ (by decide), ⟨by decide, by decide⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, hload, fun _ _ => rfl⟩,
    rfl, sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩,
    hU0, hU1,
    fun _ => by
      apply fetchState_none_of_fetchMem_none (prog := Program.noSyscalls)
      have hmem : sf0.mem = m := by simp [sf0, mid0, i1, hmid0, execInstPure, CpuState.setPC, st0,
        mkRegState, CpuState.writeReg64]
      rw [hmem, show sf0.pc = 0xdead0000#64 by decide]; exact hnoLr,
    fun _ => by
      apply fetchState_none_of_fetchMem_none (prog := Program.noSyscalls)
      have hmem : sf1.mem = m := by simp [sf1, mid1, i1, hmid1, execInstPure, CpuState.setPC,
        CpuState.advancePC, st1, mkRegState, CpuState.writeReg64]
      rw [hmem, show sf1.pc = 0xdead0000#64 by decide]; exact hnoLr,
    by decide +kernel, by decide +kernel, by decide⟩

theorem cbz_fallthrough_not_computesCT (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCT (.armFeatDit .callerEnabled) .noSyscalls
        (CodeBytesLoaded 0x1000#64 cbzRetBytes) 0x1000#64 f regPairEnc :=
  fun hct => not_subroutine_ct_of_traceDivergence noSyscalls_standardNonSvc
    cbz_fallthrough_hasTraceDivergence hct.2

/-- Positive `.branch` cut: `CBZ X1, .+4; RET` satisfies `ComputesCTDeclass` when declassifying
    the single bit `s == 0#64` at static breakpoint `[(0x1000#64, .branch false)]`. -/
theorem cbz_fallthrough_computesCTDeclass_branch :
    ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 cbzRetBytes) 0x1000#64
      (fun p _ => p) (fun _ s => [.bit (s == 0#64)]) regPairEnc := by
  refine ⟨regPairEnc_totalOnSecrets (.armFeatDit .callerEnabled) cbzRetBytes
    (by decide) (by decide), [(0x1000#64, .branch false)], fun () _ cenv () () p _ vs hvs => ?_⟩
  rcases hvs with ⟨sWit, rfl⟩
  let b := sWit == 0#64
  refine ⟨[.pc 0x1000#64, .branch b, .pc 0x1004#64],
    ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running, ?_, ?_⟩
  · -- Real run (`splice = false`)
    intro s R st hleak hOk _ hPre
    have hb : (s == 0#64) = b := by simpa [b] using hleak
    rcases hOk with ⟨⟨hpc, hrun, _hsp, hmov⟩, hcenv, ⟨hdit, _hcpu⟩, _hinv, hcode, hic⟩
    rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1⟩, _⟩
    have hf0 : Program.noSyscalls.fetchMem st.mem 0x1000#64 =
        some (.cbz .W64 false (.gpr 1#5) 4#64) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xb4000021#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.noSyscalls.fetchMem st.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
        (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf0s : Program.noSyscalls.fetchState st = some (.cbz .W64 false (.gpr 1#5) 4#64) := by
      rw [fetchState_eq_fetchMem_of_codeIcacheSynced (off := 0) hic hpc (by decide), hpc]; exact hf0
    have hf1s : Program.noSyscalls.fetchState (st.setPC 0x1004#64) = some (.ret (.gpr 30#5)) := by
      rw [fetchState_eq_fetchMem_of_codeIcacheSynced (s := st.setPC 0x1004#64) (off := 4) hic rfl (by decide)]; exact hf1
    refine .stepBranch (invert := false) (actual := s == 0#64) (offset := 4#64) hrun
      (by simp [CutMap.lookup, hpc]) hf0s
      (by simp [condBranchInfo?, hmov, CpuState.readReg, show st.readReg64 (.gpr 1#5) = s from hx1])
      (fun _ => by simp [hb, b]) ?_
    dsimp only []
    have hnext_eq : (if (b != false) = true then st.setPC (st.pc + 4#64) else st.advancePC) =
        st.setPC 0x1004#64 := by
      cases b <;> simp [CpuState.setPC, CpuState.advancePC, hpc]
    have hfe : forcedBranchEffects (.armFeatDit .callerEnabled) st (st.setPC 0x1004#64)
        (.cbz .W64 false (.gpr 1#5) 4#64) (b != false) = [.pc 0x1000#64, .branch b] := by
      simp [forcedBranchEffects, hpc, show st.dit = true from hdit, b]
    rw [hnext_eq, hfe]
    have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
    refine .stepNormal hrun (by simp [CutMap.lookup, CpuState.setPC])
      ⟨_, step_exec_pure hrun hf1s hns1 hmov⟩ fun s2 hs2 => ?_
    have hs2_eq := step_det_of_fetch hf1s hns1 hmov rfl hs2; subst hs2_eq
    have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
        (st.setPC 0x1004#64) (execInstPure (.ret (.gpr 30#5)) (st.setPC 0x1004#64)) =
        [.pc 0x1004#64] := by
      rw [LeakageModel.stepEffects, stepEffects, hf1s]
      simp [CpuState.setPC, instEffects, instEffectsBase, isDitCovered,
        show st.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
    refine .here ⟨.inl ⟨⟨rfl, rfl, hrun⟩, ⟨⟨rfl, ?_⟩, trivial, rfl⟩, ?_⟩, hrun,
      fun _ => ⟨hdit, by cases hcenv; rfl⟩, rfl⟩
    · simp [CalleeSavedPreserved, calleeSavedVRegs, execInstPure, CpuState.setPC,
        CpuState.readReg64]
    · exact (sat_pure_sep_elim hPre hx0).2
  · -- Spliced dummy run (`splice = true`) for ANY `s₀ : BitVec 64`
    intro s₀ R₀ st₀ hOk _ _hPre
    rcases hOk with ⟨⟨hpc, hrun, _hsp, hmov⟩, hcenv, ⟨hdit, _hcpu⟩, _hinv, hcode, hic⟩
    have hf0 : Program.noSyscalls.fetchMem st₀.mem 0x1000#64 =
        some (.cbz .W64 false (.gpr 1#5) 4#64) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xb4000021#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.noSyscalls.fetchMem st₀.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
        (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf0s : Program.noSyscalls.fetchState st₀ = some (.cbz .W64 false (.gpr 1#5) 4#64) := by
      rw [fetchState_eq_fetchMem_of_codeIcacheSynced (off := 0) hic hpc (by decide), hpc]; exact hf0
    have hf1s : Program.noSyscalls.fetchState (st₀.setPC 0x1004#64) = some (.ret (.gpr 30#5)) := by
      rw [fetchState_eq_fetchMem_of_codeIcacheSynced (s := st₀.setPC 0x1004#64) (off := 4) hic rfl (by decide)]; exact hf1
    refine .stepBranch (invert := false) (actual := st₀.readReg64 (.gpr 1#5) == 0#64)
      (offset := 4#64) hrun
      (by simp [CutMap.lookup, hpc]) hf0s
      (by simp [condBranchInfo?, hmov, CpuState.readReg]) (fun h => by cases h) ?_
    dsimp only []
    have hnext_eq : (if (b != false) = true then st₀.setPC (st₀.pc + 4#64) else st₀.advancePC) =
        st₀.setPC 0x1004#64 := by
      cases b <;> simp [CpuState.setPC, CpuState.advancePC, hpc]
    have hfe : forcedBranchEffects (.armFeatDit .callerEnabled) st₀ (st₀.setPC 0x1004#64)
        (.cbz .W64 false (.gpr 1#5) 4#64) (b != false) = [.pc 0x1000#64, .branch b] := by
      simp [forcedBranchEffects, hpc, show st₀.dit = true from hdit, b]
    rw [hnext_eq, hfe]
    have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
    refine .stepNormal hrun (by simp [CutMap.lookup, CpuState.setPC])
      ⟨_, step_exec_pure hrun hf1s hns1 hmov⟩ fun s2 hs2 => ?_
    have hs2_eq := step_det_of_fetch hf1s hns1 hmov rfl hs2; subst hs2_eq
    have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
        (st₀.setPC 0x1004#64) (execInstPure (.ret (.gpr 30#5)) (st₀.setPC 0x1004#64)) =
        [.pc 0x1004#64] := by
      rw [LeakageModel.stepEffects, stepEffects, hf1s]
      simp [CpuState.setPC, instEffects, instEffectsBase, isDitCovered,
        show st₀.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
    exact .here ⟨.inl ⟨rfl, rfl, hrun⟩, hrun, fun _ => ⟨hdit, by cases hcenv; rfl⟩, rfl⟩

/-- Positive `.value` cut: `CBZ X1, .+4; RET` also satisfies `ComputesCTDeclass` when splicing the
    8 little-endian bytes of `X1` directly via `CutTarget.value [⟨0, 8, .gpr 1#5⟩]`. -/
theorem cbz_fallthrough_computesCTDeclass_value :
    ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls
      (CodeBytesLoaded 0x1000#64 cbzRetBytes) 0x1000#64
      (fun p _ => p) (fun _ s => [.bytes (bvToLeBytes s 8)]) regPairEnc := by
  refine ⟨regPairEnc_totalOnSecrets (.armFeatDit .callerEnabled) cbzRetBytes
    (by decide) (by decide), [(0x1000#64, .value [⟨0, 8, .gpr 1#5⟩])],
    fun () _ cenv () () p _ vs hvs => ?_⟩
  rcases hvs with ⟨sWit, rfl⟩
  refine ⟨[.pc 0x1000#64, .branch (sWit == 0#64), .pc 0x1004#64],
    ⟨cenv.tpidrEl0, cenv.dit, cenv.exclFails, cenv.fpcr, cenv.fpsr⟩, .Running, ?_, ?_⟩
  · intro s R st hleak hOk _ hPre
    have hbs : bvToLeBytes s 8 = bvToLeBytes sWit 8 := by simpa using hleak
    have hseq : s = sWit := by
      have h1 := bvWriteLeBytes_bvToLeBytes_64 0#64 s
      have h2 := bvWriteLeBytes_bvToLeBytes_64 0#64 sWit
      rw [hbs, h2] at h1; exact h1.symm
    subst hseq
    rcases hOk with ⟨⟨hpc, hrun, _hsp, hmov⟩, hcenv, ⟨hdit, _hcpu⟩, _hinv, hcode, hic⟩
    rcases sat_pure_sep_elim hPre (ψ := True) trivial with ⟨⟨hx0, hx1⟩, _⟩
    have hf0 : Program.noSyscalls.fetchMem st.mem 0x1000#64 =
        some (.cbz .W64 false (.gpr 1#5) 4#64) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xb4000021#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.noSyscalls.fetchMem st.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
        (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf0s : Program.noSyscalls.fetchState st = some (.cbz .W64 false (.gpr 1#5) 4#64) := by
      rw [fetchState_eq_fetchMem_of_codeIcacheSynced (off := 0) hic hpc (by decide), hpc]; exact hf0
    have hf1s : Program.noSyscalls.fetchState (st.setPC 0x1004#64) = some (.ret (.gpr 30#5)) := by
      rw [fetchState_eq_fetchMem_of_codeIcacheSynced (s := st.setPC 0x1004#64) (off := 4) hic rfl (by decide)]; exact hf1
    have hns0 : Instr.cbz .W64 false (.gpr 1#5) 4#64 ≠ .system false 0#16 := by intro h; cases h
    have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
    have hchk : checkCopies st [⟨0, 8, .gpr 1#5⟩] (bvToLeBytes s 8) = true := by
      simp [checkCopies, ByteLoc.read?, bvToLeBytes_length,
        show st.readReg64 (.gpr 1#5) = s from hx1, List.take_of_length_le]
    refine .stepValue hrun (by simp [CutMap.lookup, hpc]) ⟨hchk, rfl⟩
      ⟨_, step_exec_pure hrun hf0s hns0 hmov⟩ fun s1 hs1 => ?_
    have hs1_eq := step_det_of_fetch hf0s hns0 hmov rfl hs1; subst hs1_eq
    have heff0 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls st
        (execInstPure (.cbz .W64 false (.gpr 1#5) 4#64) st) =
        [.pc 0x1000#64, .branch (s == 0#64)] := by
      simp [LeakageModel.stepEffects, stepEffects, hpc, hf0s, instEffects, instEffectsBase,
        isDitCovered, CpuState.readReg, show st.readReg64 (.gpr 1#5) = s from hx1,
        show st.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff0]
    have hs1_simp : execInstPure (.cbz .W64 false (.gpr 1#5) 4#64) st = st.setPC 0x1004#64 := by
      simp only [execInstPure, CpuState.readReg, show st.readReg64 (.gpr 1#5) = s from hx1,
        Bool.false_eq_true, ↓reduceIte]
      cases s == 0#64 <;> simp [CpuState.setPC, CpuState.advancePC, hpc]
    rw [hs1_simp]
    refine .stepNormal hrun (by simp [CutMap.lookup, CpuState.setPC])
      ⟨_, step_exec_pure hrun hf1s hns1 hmov⟩ fun s2 hs2 => ?_
    have hs2_eq := step_det_of_fetch hf1s hns1 hmov rfl hs2; subst hs2_eq
    have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
        (st.setPC 0x1004#64) (execInstPure (.ret (.gpr 30#5)) (st.setPC 0x1004#64)) =
        [.pc 0x1004#64] := by
      rw [LeakageModel.stepEffects, stepEffects, hf1s]
      simp [CpuState.setPC, instEffects, instEffectsBase, isDitCovered,
        show st.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
    refine .here ⟨.inl ⟨⟨rfl, rfl, hrun⟩, ⟨⟨rfl, ?_⟩, trivial, rfl⟩, ?_⟩, hrun,
      fun _ => ⟨hdit, by cases hcenv; rfl⟩, rfl⟩
    · simp [CalleeSavedPreserved, calleeSavedVRegs, execInstPure, CpuState.setPC,
        CpuState.readReg64]
    · exact (sat_pure_sep_elim hPre hx0).2
  · intro s₀ R₀ st₀ hOk _ _hPre
    rcases hOk with ⟨⟨hpc, hrun, _hsp, hmov⟩, hcenv, ⟨hdit, _hcpu⟩, _hinv, hcode, hic⟩
    let sCut := st₀.writeReg64 (.gpr 1#5) sWit
    have hspl : spliceCopies? st₀ [⟨0, 8, .gpr 1#5⟩] (bvToLeBytes sWit 8) = some sCut := by
      simp [spliceCopies?, ByteLoc.writeAt?, bvToLeBytes_length, List.take_of_length_le,
        bvWriteLeBytes_bvToLeBytes_64, sCut]
    have hf0 : Program.noSyscalls.fetchMem sCut.mem 0x1000#64 =
        some (.cbz .W64 false (.gpr 1#5) 4#64) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
        (w := 0xb4000021#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hf1 : Program.noSyscalls.fetchMem sCut.mem 0x1004#64 = some (.ret (.gpr 30#5)) :=
      (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
        (w := 0xd65f03c0#32) hcode (by decide) (by decide) (by decide)).trans (by decide)
    have hns0 : Instr.cbz .W64 false (.gpr 1#5) 4#64 ≠ .system false 0#16 := by intro h; cases h
    have hns1 : Instr.ret (.gpr 30#5) ≠ .system false 0#16 := by intro h; cases h
    have hpcCut : sCut.pc = 0x1000#64 := hpc
    have hx1Cut : sCut.readReg64 (.gpr 1#5) = sWit := by
      simp [sCut, CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
    have hf0s : Program.noSyscalls.fetchState sCut = some (.cbz .W64 false (.gpr 1#5) 4#64) := by
      rw [fetchState_eq_fetchMem_of_codeIcacheSynced (s := sCut) (off := 0) hic hpcCut (by decide), hpcCut]; exact hf0
    have hf1s : Program.noSyscalls.fetchState (sCut.setPC 0x1004#64) = some (.ret (.gpr 30#5)) := by
      rw [fetchState_eq_fetchMem_of_codeIcacheSynced (s := sCut.setPC 0x1004#64) (off := 4) hic rfl (by decide)]; exact hf1
    refine .stepValue hrun (by simp [CutMap.lookup, hpc]) hspl
      ⟨_, step_exec_pure hrun hf0s hns0 hmov⟩ fun s1 hs1 => ?_
    have hs1_eq := step_det_of_fetch hf0s hns0 hmov rfl hs1; subst hs1_eq
    have heff0 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls sCut
        (execInstPure (.cbz .W64 false (.gpr 1#5) 4#64) sCut) =
        [.pc 0x1000#64, .branch (sWit == 0#64)] := by
      simp [LeakageModel.stepEffects, stepEffects, hpcCut, hf0s, instEffects, instEffectsBase,
        isDitCovered, CpuState.readReg, hx1Cut,
        show sCut.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff0]
    have hs1_simp : execInstPure (.cbz .W64 false (.gpr 1#5) 4#64) sCut = sCut.setPC 0x1004#64 := by
      simp only [execInstPure, CpuState.readReg, hx1Cut, Bool.false_eq_true, ↓reduceIte]
      cases sWit == 0#64 <;> simp [CpuState.setPC, CpuState.advancePC, hpcCut]
    rw [hs1_simp]
    refine .stepNormal hrun (by simp [CutMap.lookup, CpuState.setPC])
      ⟨_, step_exec_pure hrun hf1s hns1 hmov⟩ fun s2 hs2 => ?_
    have hs2_eq := step_det_of_fetch hf1s hns1 hmov rfl hs2; subst hs2_eq
    have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
        (sCut.setPC 0x1004#64) (execInstPure (.ret (.gpr 30#5)) (sCut.setPC 0x1004#64)) =
        [.pc 0x1004#64] := by
      rw [LeakageModel.stepEffects, stepEffects, hf1s]
      simp [CpuState.setPC, instEffects, instEffectsBase, isDitCovered,
        show sCut.dit = true from hdit]
    rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1]
    refine .here ⟨.inl ⟨?_, rfl, hrun⟩, hrun, fun _ => ⟨hdit, by cases hcenv; rfl⟩, rfl⟩
    simp [execInstPure, CpuState.setPC, sCut, CpuState.writeReg64, CpuState.readReg64,
      RegFile.write, RegFile.read]

/-- Singleton-fiber leak program:
    - `0x1000`: `CBNZ X1, .+8` (`0xb5000041`) — if `s ≠ 0`, skip to `RET`
    - `0x1004`: `TBZ X1, #0, .+4` (`0x36000021`) — on the `s = 0` branch, branch on bit 0 of `X1`!
    - `0x1008`: `RET` (`0xd65f03c0`)

    Under information-theoretic delimited release modulo `s == 0`, this program would pass because
    the `s == 0` fiber is a singleton (`{0}`). Under `ComputesCTDeclass`, it is rejected for *every*
    possible static `CutMap`, because splicing the `s == 0` branch onto dummy secrets `s₀ = 1` and
    `s₀ = 2` exposes the second branch on `X1`. -/
def singletonLeakBytes : List (BitVec 8) :=
  leBytes32 0xb5000041#32 ++ leBytes32 0x36000021#32 ++ leBytes32 0xd65f03c0#32

private theorem declass_nil_at_unmapped_done {model : LeakageModel} {sites : CutMap}
    {splice : Bool} {done : State → List Effect → Prop} {s : State} {tr : List Effect}
    (hnoFetch : Program.noSyscalls.fetchMem s.mem s.pc = none)
    (hnoHalt : ∀ s' tr', s'.status = .Halted → ¬ done s' tr')
    (h : DeclassReaches model .noSyscalls () sites splice done [] s tr) :
    done s tr := by
  cases h with
  | here hd => exact hd
  | stepNormal hrun _ _ hnext =>
    have hh := hnext _ (Step.halt_unmapped hrun (fetchState_none_of_fetchMem_none hnoFetch))
    cases hh with
    | here hd => exact (hnoHalt _ _ rfl hd).elim
    | stepNormal hr _ _ _ => simp at hr

theorem singleton_fiber_leak_not_computesCTDeclass (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCTDeclass (.armFeatDit .callerEnabled) .noSyscalls
        (CodeBytesLoaded 0x1000#64 singletonLeakBytes) 0x1000#64
        f (fun _ s => [.bit (s == 0#64)]) regPairEnc := by
  rintro ⟨_htot, sites, hdec⟩
  let m := mkRxMem 0x1000#64 singletonLeakBytes
  have hload : CodeBytesLoaded 0x1000#64 singletonLeakBytes m := mkRxMem_loaded _ _ (by decide)
  have huva : UserVaMapped m := mkRxMem_userVa _ _ (by decide)
  let i0 := Instr.cbz .W64 true (.gpr 1#5) 8#64
  let i1 := Instr.tbz .W32 false (.gpr 1#5) 0 4#64
  let i2 := Instr.ret (.gpr 30#5)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0xb5000041#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0x36000021#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf2 : Program.noSyscalls.fetchMem m 0x1008#64 = some i2 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 8)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  have mkOk : ∀ s, CtEntryOk (.armFeatDit .callerEnabled)
      (CodeBytesLoaded 0x1000#64 singletonLeakBytes) 0x1000#64 WellFormedEntry
      defaultCenv (mkRegState m defaultCenv 0#64 s) := fun s =>
    ⟨⟨rfl, rfl, by simp [CpuState.spAligned, mkRegState, defaultCenv, CpuState.writeReg64], rfl⟩,
      mkRegState_cenv .., ⟨rfl, ditCpu_valid, rfl⟩, ⟨huva, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, rfl⟩, hload,
      fun _ _ => rfl⟩
  have mkPre : ∀ s, (mkRegState m defaultCenv 0#64 s).mem ⊨
      (regPairEnc.toSpec f).pre ((), ⟨0#64, s⟩) (mkRegState m defaultCenv 0#64 s) ∗ emp := fun s =>
    sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩
  -- Inspect the static cut entry at `0x1000`.
  cases hcut0 : sites.lookup 0x1000#64 with
  | none =>
    -- On `s = 1`, the real run jumps straight from `0x1000` to `0x1008` (`RET`) and never
    -- encounters a conditional branch at which to consume `[.bit false]`.
    obtain ⟨_tr, _ex, _st, hreal, _⟩ := hdec () trivial defaultCenv () () 0#64 trivial
      [.bit false] ⟨1#64, by decide⟩
    have hr := hreal 1#64 emp (mkRegState m defaultCenv 0#64 1#64) (by decide) (mkOk 1#64) rfl (mkPre 1#64)
    cases hr with
    | stepBranch _ hc _ _ _ _ =>
      change sites.lookup 0x1000#64 = _ at hc; rw [hcut0] at hc; cases hc
    | stepNormal _ _ _ hnext =>
      have h1 := hnext _ (step_exec_pure rfl
        (by rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf0) (by decide))
      have hmid : execInstPure i0 (mkRegState m defaultCenv 0#64 1#64) =
          (mkRegState m defaultCenv 0#64 1#64).setPC 0x1008#64 := by
        simp [i0, execInstPure, CpuState.readReg, mkRegState, CpuState.writeReg64,
          CpuState.readReg64, RegFile.write, RegFile.read]
      rw [hmid] at h1
      cases h1 with
      | stepBranch _ _ hf hbr _ _ =>
        rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl,
          fetchState_eq_fetchMem (fun _ => rfl)] at hf
        change Program.noSyscalls.fetchMem m 0x1008#64 = _ at hf
        rw [hf2] at hf; cases hf; simp [condBranchInfo?, i2] at hbr
      | stepNormal _ _ _ hnext2 =>
        have h2 := hnext2 _ (step_exec_pure rfl
          (by rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf2) (by decide))
        have hret : execInstPure i2 ((mkRegState m defaultCenv 0#64 1#64).setPC 0x1008#64) =
            (mkRegState m defaultCenv 0#64 1#64).setPC 0xdead0000#64 := by
          simp [i2, execInstPure, CpuState.setPC, mkRegState, defaultCenv,
            CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
        rw [hret] at h2
        cases h2 with
        | stepBranch _ _ hf _ _ _ =>
          rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl,
            fetchState_eq_fetchMem (fun _ => rfl)] at hf
          change Program.noSyscalls.fetchMem m 0xdead0000#64 = _ at hf
          rw [hnoLr] at hf; cases hf
        | stepNormal _ _ _ hnext3 =>
          have h3 := hnext3 _ (Step.halt_unmapped rfl (fetchState_none_of_fetchMem_none hnoLr))
          cases h3 with
          | stepNormal hr _ _ _ => simp at hr
          | stepBranch hr _ _ _ _ _ => simp at hr
  | some target =>
    cases target with
    | value copies =>
      obtain ⟨_tr, _ex, _st, hreal, _⟩ := hdec () trivial defaultCenv () () 0#64 trivial
        [.bit true] ⟨0#64, by decide⟩
      have hr := hreal 0#64 emp (mkRegState m defaultCenv 0#64 0#64) (by decide) (mkOk 0#64) rfl (mkPre 0#64)
      cases hr with
      | stepNormal _ hc _ _ =>
        change sites.lookup 0x1000#64 = none at hc; rw [hcut0] at hc; cases hc
      | stepBranch _ hc _ _ _ _ =>
        change sites.lookup 0x1000#64 = _ at hc; rw [hcut0] at hc; cases hc
    | branch invert =>
      -- On the `s = 0` (`[.bit true]`) fiber, the real run forces `invert = true` (fallthrough to
      -- `0x1004`), then splicing `s₀ = 1` vs `s₀ = 2` diverges on `TBZ X1, #0, .+4` at `0x1004`.
      obtain ⟨trace, _ex, _st, hreal, hsim⟩ := hdec () trivial defaultCenv () () 0#64 trivial
        [.bit true] ⟨0#64, by decide⟩
      have hinv : invert = true := by
        have hr := hreal 0#64 emp (mkRegState m defaultCenv 0#64 0#64) (by decide) (mkOk 0#64) rfl (mkPre 0#64)
        cases hr with
        | stepNormal _ hc _ _ =>
          change sites.lookup 0x1000#64 = none at hc; rw [hcut0] at hc; cases hc
        | stepBranch _ hc hf hbr hchk _ =>
          change sites.lookup 0x1000#64 = _ at hc; rw [hcut0] at hc; cases hc
          rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl,
            fetchState_eq_fetchMem (fun _ => rfl)] at hf
          change Program.noSyscalls.fetchMem m 0x1000#64 = _ at hf; rw [hf0] at hf; cases hf
          have hact := hchk rfl
          simp [condBranchInfo?, i0, CpuState.readReg, mkRegState, CpuState.writeReg64,
            CpuState.readReg64, RegFile.write, RegFile.read, SveState.empty] at hbr
          rcases hbr with ⟨rfl, _⟩
          cases invert <;> simp at hact; rfl
      subst hinv
      -- Helper to extract the forced trace for any dummy secret `s₀`.
      have runDummy (s₀ : BitVec 64) :
          ctTrace? ([.pc 0x1000#64, .branch false, .pc 0x1004#64,
            .branch (s₀.getLsbD 0 == false), .pc 0x1008#64] : List Effect) = some trace := by
        let st₀ := mkRegState m defaultCenv 0#64 s₀
        have hs := hsim s₀ emp st₀ (mkOk s₀) rfl (mkPre s₀)
        cases hs with
        | stepNormal _ hc _ _ =>
          change sites.lookup 0x1000#64 = none at hc; rw [hcut0] at hc; cases hc
        | stepBranch _ hc hf hbr _ hnext =>
          change sites.lookup 0x1000#64 = _ at hc; rw [hcut0] at hc; cases hc
          rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl,
            fetchState_eq_fetchMem (fun _ => rfl)] at hf
          change Program.noSyscalls.fetchMem m 0x1000#64 = _ at hf; rw [hf0] at hf; cases hf
          simp only [condBranchInfo?, i0, st₀, mkRegState, CpuState.writeReg64, SveState.empty,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbr
          rcases hbr with ⟨_, rfl⟩
          dsimp only [] at hnext
          have hfe : forcedBranchEffects (.armFeatDit .callerEnabled) st₀ st₀.advancePC i0 false =
              [.pc 0x1000#64, .branch false] := by
            simp [forcedBranchEffects, st₀, mkRegState, defaultCenv, CpuState.writeReg64]
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, List.nil_append] at hnext
          rw [hfe] at hnext
          have hpc1 : st₀.advancePC.pc = 0x1004#64 := rfl
          cases hnext with
          | here hd =>
            rcases hd.1 with ⟨hp, _, _⟩ | h | ⟨_, h⟩ | h
            · change (0x1004#64 : BitVec 64) = _ at hp
              simp [st₀, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
                RegFile.write, RegFile.read] at hp
            · cases h
            · cases h
            · cases h
          | stepNormal _ _ _ hnext1 =>
            have hf1s : Program.noSyscalls.fetchState st₀.advancePC = some i1 := by
              rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf1
            have h1 := hnext1 _ (step_exec_pure rfl hf1s (by decide))
            have heff1 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
                st₀.advancePC (execInstPure i1 st₀.advancePC) =
                [.pc 0x1004#64, .branch (s₀.getLsbD 0 == false)] := by
              rw [LeakageModel.stepEffects, stepEffects, hf1s]
              simp [i1, instEffects, instEffectsBase, isDitCovered, CpuState.advancePC, st₀,
                mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64, RegFile.write,
                RegFile.read]
            have hmid1 : execInstPure i1 st₀.advancePC = st₀.setPC 0x1008#64 := by
              simp only [i1, execInstPure]
              cases (st₀.advancePC.readReg64 (.gpr 1#5)).getLsbD 0 == false <;>
                simp [CpuState.setPC, CpuState.advancePC, st₀, mkRegState, CpuState.writeReg64]
            rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff1, hmid1] at h1
            cases h1 with
            | here hd =>
              rcases hd.1 with ⟨hp, _, _⟩ | h | ⟨_, h⟩ | h
              · change (0x1008#64 : BitVec 64) = _ at hp
                simp [st₀, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
                  RegFile.write, RegFile.read] at hp
              · cases h
              · cases h
              · cases h
            | stepNormal _ _ _ hnext2 =>
              have hf2s : Program.noSyscalls.fetchState (st₀.setPC 0x1008#64) = some i2 := by
                rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf2
              have h2 := hnext2 _ (step_exec_pure rfl hf2s (by decide))
              have heff2 : LeakageModel.stepEffects (.armFeatDit .callerEnabled) Program.noSyscalls
                  (st₀.setPC 0x1008#64) (execInstPure i2 (st₀.setPC 0x1008#64)) =
                  [.pc 0x1008#64] := by
                rw [LeakageModel.stepEffects, stepEffects, hf2s]
                simp [CpuState.setPC, i2, instEffects, instEffectsBase, isDitCovered, st₀,
                  mkRegState, defaultCenv, CpuState.writeReg64]
              have hret : execInstPure i2 (st₀.setPC 0x1008#64) = st₀.setPC 0xdead0000#64 := by
                simp [i2, execInstPure, CpuState.setPC, st₀, mkRegState, defaultCenv,
                  CpuState.writeReg64, CpuState.readReg64, RegFile.write, RegFile.read]
              rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl, heff2, hret] at h2
              have hdone := declass_nil_at_unmapped_done hnoLr
                (fun _ _ hh hd => by
                  rcases hd.1 with ⟨_, _, hr⟩ | hr | ⟨_, hr⟩ | hr <;> rw [hh] at hr <;> cases hr)
                h2
              simpa [List.append_assoc] using hdone.2.2.2
      have h1 := runDummy 1#64
      have h2 := runDummy 2#64
      exact absurd (h1.trans h2.symm) (by decide +kernel)

/-! ## 8. Hardening Regressions (LR/DIT Pinning, `ExitEnv` Smuggling, `ByteLoc` Guards) -/

/-- `TotalOnSecrets` (and therefore `ComputesCT`) rejects any encoding whose `pre` pins `LR` to
    an internal address (or any single fixed value), because `lr` is universally quantified. -/
theorem not_totalOnSecrets_of_pinned_lr {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout Pub Sec Out} {entryInv : State → Prop}
    (p : Pub) (s : Sec p) (pinnedLr : BitVec 64)
    (hpin : ∀ loc s0 R, (s0.mem ⊨ enc.pre loc p s s0 ∗ R) → s0.readReg64 Reg.lr = pinnedLr) :
    ¬ enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv := by
  rintro ⟨_, _, _, hex, hall, _⟩
  obtain ⟨sp, loc, hsp, hloc⟩ := hex p
  obtain ⟨_tpidr, _fpcr, _cpu, _envPub, hs⟩ := hall sp loc p hsp hloc
  have hdit : model.entryDit true := by
    cases model with
    | armFeatDit d | armFeatDitPlusFmov d => cases d <;> trivial
    | classicCt => trivial
  obtain ⟨s0, R, hok, _, hpre⟩ := hs (pinnedLr + 4#64) true [] 0#32 hdit s
  have hlr : s0.readReg64 Reg.lr = pinnedLr + 4#64 := congrArg CallEnv.lr hok.2.1
  have hEq : pinnedLr + 4#64 = pinnedLr := hlr.symm.trans (hpin loc s0 R hpre)
  have hne : pinnedLr + 4#64 ≠ pinnedLr := by bv_omega
  exact hne hEq

/-- `TotalOnSecrets` under `.armFeatDit .selfEnabled` (and therefore `ComputesCT`) rejects any
    encoding whose `pre` pins `s0.dit = true`, because `dit = false` satisfies `entryDit`. -/
theorem not_totalOnSecrets_selfEnabled_of_pinned_dit {Layout Pub : Type} {Sec Out : Pub → Type}
    {envM : EnvModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout Pub Sec Out} {entryInv : State → Prop}
    (p : Pub) (s : Sec p)
    (hpin : ∀ loc s0 R, (s0.mem ⊨ enc.pre loc p s s0 ∗ R) → s0.dit = true) :
    ¬ enc.TotalOnSecrets (.armFeatDit .selfEnabled) envM codeLoaded entry_pc entryInv := by
  rintro ⟨_, _, _, hex, hall, _⟩
  obtain ⟨sp, loc, hsp, hloc⟩ := hex p
  obtain ⟨_tpidr, _fpcr, _cpu, _envPub, hs⟩ := hall sp loc p hsp hloc
  obtain ⟨s0, R, hok, _, hpre⟩ := hs 0#64 false [] 0#32 trivial s
  have hdit0 : s0.dit = false := congrArg CallEnv.dit hok.2.1
  have hdit1 : s0.dit = true := hpin loc s0 R hpre
  rw [hdit0] at hdit1
  cases hdit1

/-- `TotalOnSecrets` rejects any encoding with an empty public input domain (`Pub = PEmpty`). -/
theorem not_totalOnSecrets_of_empty_pub {Layout : Type} {Sec Out : PEmpty → Type}
    {model : LeakageModel} {envM : EnvModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout PEmpty Sec Out} {entryInv : State → Prop} :
    ¬ enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv := by
  rintro ⟨⟨p⟩, _⟩
  exact p.elim

/-- `TotalOnSecrets` rejects any encoding with an empty secret fiber (`Sec p₀ = PEmpty`). -/
theorem not_totalOnSecrets_of_empty_sec {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {envM : EnvModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout Pub Sec Out} {entryInv : State → Prop}
    (p₀ : Pub) (hempty : Sec p₀ → False) :
    ¬ enc.TotalOnSecrets model envM codeLoaded entry_pc entryInv := by
  rintro ⟨_, hsec, _⟩
  rcases hsec p₀ with ⟨s⟩
  exact hempty s

/-- `TotalOnSecrets` rejects any `EnvModel` whose `Valid` predicate is unsatisfiable. -/
theorem not_totalOnSecrets_of_unsat_envValid {Layout Pub : Type} {Sec Out : Pub → Type}
    {model : LeakageModel} {codeLoaded : Memory → Prop} {entry_pc : BitVec 64}
    {enc : FnEncoding Layout Pub Sec Out} {entryInv : State → Prop} :
    let unsatEnv : EnvModel :=
      { Oracle := Unit
        Valid := fun _ => False
        PubState := Unit
        pubState := fun _ => ()
        prog := Program.noSyscalls
        step := fun _ _ s s' => Step Program.noSyscalls s s' }
    ¬ enc.TotalOnSecrets model unsatEnv codeLoaded entry_pc entryInv := by
  rintro _ ⟨_, _, ⟨_, hfalse⟩, _⟩
  exact hfalse

/-- `CMP X0, #42; B.NE +8; MSR TPIDR_EL0, X0; RET`: attempts to smuggle the secret into
    `sf.tpidrEl0` on the singleton `s == 42` fiber under `.classicCt`. -/
def tpidrSmuggleBytes : List (BitVec 8) :=
  leBytes32 0xf100a81f#32 ++ leBytes32 0x54000041#32 ++
  leBytes32 0xd51bd040#32 ++ leBytes32 0xd65f03c0#32

/-- Register encoding with trivial `Layout := Unit`, secret `s` in `X0`, output `y` in `X0`. -/
def x0RegEnc : FnEncoding Unit (BitVec 64) (fun _ => BitVec 64) (fun _ => BitVec 64) where
  pre  _ _ s   s0   := ⌜s0.readReg64 .x0 = s⌝
  post _ _ _ y _ sf := ⌜sf.readReg64 .x0 = y⌝

/-- `ComputesCTDeclass` rejects `tpidrSmuggleBytes` for ALL `sites : CutMap` even under
    `.classicCt` with singleton-fiber declassification `leak _ s := [.bit (s == 42#64)]`, because
    the spliced dummy run must match `ExitEnv` (`sf₀.tpidrEl0 = exitEnv.tpidrEl0`). -/
theorem tpidr_smuggle_not_computesCTDeclass (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCTDeclass .classicCt .noSyscalls
        (CodeBytesLoaded 0x1000#64 tpidrSmuggleBytes) 0x1000#64
        f (fun _ s => [.bit (s == 42#64)]) x0RegEnc := by
  rintro ⟨_htot, sites, hdec⟩
  let m := mkRxMem 0x1000#64 tpidrSmuggleBytes
  have hload : CodeBytesLoaded 0x1000#64 tpidrSmuggleBytes m := mkRxMem_loaded _ _ (by decide)
  have huva : UserVaMapped m := mkRxMem_userVa _ _ (by decide)
  let i0 := Instr.addSubImm .W64 .SUBS .xzr (.gpr 0#5) 42#12 false
  let i1 := Instr.bCond .NE 8#64
  let i2 := Instr.sysReg false 0x5e82#15 (.gpr 0#5)
  let i3 := Instr.ret (.gpr 30#5)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0xf100a81f#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0x54000041#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf2 : Program.noSyscalls.fetchMem m 0x1008#64 = some i2 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 8)
      (w := 0xd51bd040#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf3 : Program.noSyscalls.fetchMem m 0x100c#64 = some i3 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 12)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  have mkOk : ∀ s, CtEntryOk .classicCt
      (CodeBytesLoaded 0x1000#64 tpidrSmuggleBytes) 0x1000#64 WellFormedEntry
      defaultCenv (mkRegState m defaultCenv s 0#64) := fun s =>
    ⟨⟨rfl, rfl, by simp [CpuState.spAligned, mkRegState, defaultCenv, CpuState.writeReg64], rfl⟩,
      mkRegState_cenv .., ⟨trivial, ditCpu_valid⟩, ⟨huva, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, rfl⟩,
      hload, fun _ _ => rfl⟩
  have mkPre : ∀ s, (mkRegState m defaultCenv s 0#64).mem ⊨
      (⌜(mkRegState m defaultCenv s 0#64).readReg64 .x0 = s⌝ : SepProp) ∗ emp := fun s =>
    sat_pure_sep_emp _ (mkRegState_x0 ..)
  obtain ⟨_trace, exitEnv, _exitStatus, hreal, hsim⟩ :=
    hdec () trivial defaultCenv () () 0#64 trivial [.bit true] ⟨42#64, by decide⟩
  -- Helper: stepping from any state with `x0 = s` on the `[.bit true]` fiber must consume the bit
  -- at `0x1004` (`B.NE`), then execute `MSR TPIDR_EL0, X0; RET`, yielding `sf.tpidrEl0 = s`.
  have hcut0 : sites.lookup 0x1000#64 = none := by
    have hr := hreal 42#64 emp (mkRegState m defaultCenv 42#64 0#64) (by decide)
      (mkOk 42#64) rfl (mkPre 42#64)
    cases hr with
    | stepNormal _ hc _ _ => exact hc
    | stepBranch _ _ hf hbr _ _ =>
      rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl,
        fetchState_eq_fetchMem (fun _ => rfl)] at hf
      change Program.noSyscalls.fetchMem m 0x1000#64 = _ at hf
      rw [hf0] at hf; cases hf; simp [condBranchInfo?, i0] at hbr
  have stepFrom0 : ∀ (splice : Bool) (done : State → List Effect → Prop) (s : BitVec 64)
      (h : DeclassReaches .classicCt .noSyscalls () sites splice done [.bit true]
        (mkRegState m defaultCenv s 0#64) [])
      (hnoHalt : ∀ s' tr', s'.status = .Halted → ¬ done s' tr')
      (hnoEarly : ∀ s' tr', s'.pc ≠ 0xdead0000#64 → ¬ done s' tr'),
      (splice = false → s = 42#64) →
      ∃ sf tr, done sf tr ∧ sf.pc = 0xdead0000#64 ∧ sf.sp = 0x2000#64 ∧
        sf.status = .Running ∧
        (sites.lookup 0x1004#64 = some (.branch true) → sf.tpidrEl0 = s) ∧
        (splice = false → sites.lookup 0x1004#64 = some (.branch true)) := by
    intro splice done s h hnoHalt hnoEarly hreal42
    cases h with
    | stepBranch _ hc _ _ _ _ =>
      change sites.lookup 0x1000#64 = _ at hc; rw [hcut0] at hc; cases hc
    | stepNormal _ _ _ hnext0 =>
      have h1 := hnext0 _ (step_exec_pure rfl
        (by rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf0) (by decide))
      have hs1_pc : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).pc = 0x1004#64 := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, mkRegState]
      have hs1_mem : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).mem = m := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, mkRegState]
      have hs1_ic : ∀ a, (execInstPure i0 (mkRegState m defaultCenv s 0#64)).icache a = .synced := by
        intro a; simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC,
          CpuState.setPState, CpuState.writeReg, CpuState.writeReg64, mkRegState]
      have hs1_x0 : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).readReg64 (.gpr 0#5) = s := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, CpuState.readReg64, mkRegState,
          RegFile.read, RegFile.write]
      have hs1_lr : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).readReg64 Reg.lr = 0xdead0000#64 := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, CpuState.readReg64, mkRegState, defaultCenv,
          RegFile.read, RegFile.write]
      have hs1_sp : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).sp = 0x2000#64 := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, mkRegState, defaultCenv]
      have hs1_run : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).status = .Running := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, mkRegState]
      have hs1_mov : (execInstPure i0 (mkRegState m defaultCenv s 0#64)).sve.pendingMovprfx = none := by
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC, CpuState.setPState,
          CpuState.writeReg, CpuState.writeReg64, mkRegState]
        rfl
      have hs1_pstate : s = 42#64 →
          ConditionHolds .NE (execInstPure i0 (mkRegState m defaultCenv s 0#64)).pstate = false := by
        intro hs42; subst hs42
        simp [i0, execInstPure, execAddSubImm, evalAddSub, CpuState.advancePC,
          CpuState.setPState, CpuState.writeReg, CpuState.writeReg64, CpuState.readReg,
          mkRegState_x0]; decide
      revert h1 hs1_pc hs1_mem hs1_ic hs1_x0 hs1_lr hs1_sp hs1_run hs1_mov hs1_pstate
      generalize execInstPure i0 (mkRegState m defaultCenv s 0#64) = s1
      intro h1 hs1_pc hs1_mem hs1_ic hs1_x0 hs1_lr hs1_sp hs1_run hs1_mov hs1_pstate
      cases h1 with
      | stepNormal _ _ _ hnext1 =>
        exfalso
        have hf1' : Program.noSyscalls.fetchState s1 = some i1 := by
          rw [fetchState_eq_fetchMem hs1_ic, hs1_mem, hs1_pc]; exact hf1
        have h2 := hnext1 _ (step_exec_pure hs1_run hf1' (by decide) hs1_mov)
        let s2 := execInstPure i1 s1
        have hs2_mem : s2.mem = m := by
          dsimp only [s2, i1, execInstPure]; split <;> exact hs1_mem
        have hs2_ic : ∀ a, s2.icache a = .synced := by
          intro a; dsimp only [s2, i1, execInstPure]; split <;> exact hs1_ic a
        have hs2_run : s2.status = .Running := by
          dsimp only [s2, i1, execInstPure]; split <;> exact hs1_run
        have hs2_mov : s2.sve.pendingMovprfx = none := by
          dsimp only [s2, i1, execInstPure]; split <;> exact hs1_mov
        have hs2_lr : s2.readReg64 Reg.lr = 0xdead0000#64 := by
          dsimp only [s2, i1, execInstPure]; split <;> exact hs1_lr
        have hs2_pc : s2.pc = 0x100c#64 ∨ s2.pc = 0x1008#64 := by
          dsimp only [s2, i1, execInstPure]
          split
          · left; simp [CpuState.setPC, hs1_pc]
          · right; simp [CpuState.advancePC, hs1_pc]
        have deadAtRet : ∀ (sr : State) (trr : List Effect),
            sr.pc = 0x100c#64 → sr.mem = m → (∀ a, sr.icache a = .synced) → sr.status = .Running →
            sr.sve.pendingMovprfx = none →
            sr.readReg64 Reg.lr = 0xdead0000#64 →
            DeclassReaches .classicCt .noSyscalls () sites splice done [.bit true] sr trr → False := by
          intro sr trr hpcr hmemr hicr hrunr hmovr hlrr hr
          cases hr with
          | stepBranch _ _ hf hbr _ _ =>
            rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl,
              fetchState_eq_fetchMem hicr] at hf
            rw [hmemr, hpcr, hf3] at hf; cases hf; simp [condBranchInfo?, i3] at hbr
          | stepNormal _ _ _ hnextr =>
            have hf3' : Program.noSyscalls.fetchState sr = some i3 := by
              rw [fetchState_eq_fetchMem hicr, hmemr, hpcr]; exact hf3
            have h3 := hnextr _ (step_exec_pure hrunr hf3' (by decide) hmovr)
            have hpc3 : (execInstPure i3 sr).pc = 0xdead0000#64 := by
              simp [i3, execInstPure, CpuState.setPC, hlrr]
            have hmem3 : (execInstPure i3 sr).mem = m := by
              simp [i3, execInstPure, CpuState.setPC, hmemr]
            have hic3 : ∀ a, (execInstPure i3 sr).icache a = .synced := by
              intro a; simp [i3, execInstPure, CpuState.setPC, hicr a]
            have hrun3 : (execInstPure i3 sr).status = .Running := by
              simp [i3, execInstPure, CpuState.setPC, hrunr]
            cases h3 with
            | stepBranch _ _ hf _ _ _ =>
              rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl,
                fetchState_eq_fetchMem hic3] at hf
              rw [hmem3, hpc3, hnoLr] at hf; cases hf
            | stepNormal _ _ _ hnexth =>
              have h4 := hnexth _ (Step.halt_unmapped hrun3
                (fetchState_none_of_fetchMem_none (by rw [hmem3, hpc3]; exact hnoLr)))
              cases h4 with
              | stepNormal hr' _ _ _ => simp at hr'
              | stepBranch hr' _ _ _ _ _ => simp at hr'
        rcases hs2_pc with hpcC | hpc8
        · exact deadAtRet s2 _ hpcC hs2_mem hs2_ic hs2_run hs2_mov hs2_lr h2
        · cases h2 with
          | stepBranch _ _ hf hbr _ _ =>
            rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl,
              fetchState_eq_fetchMem hs2_ic] at hf
            rw [hs2_mem, hpc8, hf2] at hf; cases hf; simp [condBranchInfo?, i2] at hbr
          | stepNormal _ _ _ hnext2 =>
            have hf2' : Program.noSyscalls.fetchState s2 = some i2 := by
              rw [fetchState_eq_fetchMem hs2_ic, hs2_mem, hpc8]; exact hf2
            have h3 := hnext2 _ (step_exec_pure hs2_run hf2' (by decide) hs2_mov)
            exact deadAtRet (execInstPure i2 s2) _
              (by simp [i2, execInstPure, CpuState.advancePC, hpc8])
              (by simp [i2, execInstPure, CpuState.advancePC, hs2_mem])
              (fun a => by simp [i2, execInstPure, CpuState.advancePC, hs2_ic a])
              (by simp [i2, execInstPure, CpuState.advancePC, hs2_run])
              (by simp [i2, execInstPure, CpuState.advancePC, hs2_mov])
              (by simpa [i2, execInstPure, CpuState.advancePC, CpuState.readReg64] using hs2_lr) h3
      | @stepBranch _ _ _ _ invert actual inst offset _ hcut1 hf1_eq hbr hchk hnext1 =>
        rw [show EnvModel.noSyscalls.prog = Program.noSyscalls from rfl,
          fetchState_eq_fetchMem hs1_ic] at hf1_eq
        rw [hs1_mem, hs1_pc, hf1] at hf1_eq; cases hf1_eq
        simp only [condBranchInfo?, hs1_mov, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          i1, Option.some.injEq, Prod.mk.injEq] at hbr
        rcases hbr with ⟨hact_eq, rfl⟩
        rw [hs1_pc] at hcut1
        by_cases hinv : invert = true
        · subst hinv
          dsimp only [] at hnext1
          simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hnext1
          let s2 := s1.advancePC
          have hs2_pc : s2.pc = 0x1008#64 := by simp [s2, CpuState.advancePC, hs1_pc]
          have hs2_mem : s2.mem = m := hs1_mem
          have hs2_ic : ∀ a, s2.icache a = .synced := hs1_ic
          have hs2_run : s2.status = .Running := hs1_run
          have hs2_mov : s2.sve.pendingMovprfx = none := hs1_mov
          cases hnext1 with
          | here hd => exact (hnoEarly s2 _ (by rw [hs2_pc]; decide) hd).elim
          | stepNormal _ _ _ hnext2 =>
            have hf2' : Program.noSyscalls.fetchState s2 = some i2 := by
              rw [fetchState_eq_fetchMem hs2_ic, hs2_mem, hs2_pc]; exact hf2
            have h3 := hnext2 _ (step_exec_pure hs2_run hf2' (by decide) hs2_mov)
            let s3 := execInstPure i2 s2
            have hs3_pc : s3.pc = 0x100c#64 := by simp [s3, i2, execInstPure, CpuState.advancePC, hs2_pc]
            have hs3_mem : s3.mem = m := by simp [s3, i2, execInstPure, CpuState.advancePC, hs2_mem]
            have hs3_ic : ∀ a, s3.icache a = .synced := fun a => by
              simp [s3, i2, execInstPure, CpuState.advancePC, hs2_ic a]
            have hs3_run : s3.status = .Running := by simp [s3, i2, execInstPure, CpuState.advancePC, hs2_run]
            have hs3_mov : s3.sve.pendingMovprfx = none := by simp [s3, i2, execInstPure, CpuState.advancePC, hs2_mov]
            have hs3_lr : s3.readReg64 Reg.lr = 0xdead0000#64 := by
              simpa [s3, i2, execInstPure, CpuState.advancePC, CpuState.readReg64, s2] using hs1_lr
            have hs3_tpidr : s3.tpidrEl0 = s := by
              simpa [s3, i2, execInstPure, CpuState.advancePC, CpuState.readReg64, s2] using hs1_x0
            have hs3_sp : s3.sp = 0x2000#64 := by
              simp [s3, i2, execInstPure, CpuState.advancePC, s2, hs1_sp]
            cases h3 with
            | here hd => exact (hnoEarly s3 _ (by rw [hs3_pc]; decide) hd).elim
            | stepNormal _ _ _ hnext3 =>
              have hf3' : Program.noSyscalls.fetchState s3 = some i3 := by
                rw [fetchState_eq_fetchMem hs3_ic, hs3_mem, hs3_pc]; exact hf3
              have h4 := hnext3 _ (step_exec_pure hs3_run hf3' (by decide) hs3_mov)
              let sf := execInstPure i3 s3
              have hsf_pc : sf.pc = 0xdead0000#64 := by simp [sf, i3, execInstPure, CpuState.setPC, hs3_lr]
              have hsf_mem : sf.mem = m := by simp [sf, i3, execInstPure, CpuState.setPC, hs3_mem]
              have hsf_run : sf.status = .Running := by simp [sf, i3, execInstPure, CpuState.setPC, hs3_run]
              have hsf_sp : sf.sp = 0x2000#64 := by simp [sf, i3, execInstPure, CpuState.setPC, hs3_sp]
              have hsf_tpidr : sf.tpidrEl0 = s := by simp [sf, i3, execInstPure, CpuState.setPC, hs3_tpidr]
              have hdone := declass_nil_at_unmapped_done (by rw [hsf_mem, hsf_pc]; exact hnoLr) hnoHalt h4
              exact ⟨sf, _, hdone, hsf_pc, hsf_sp, hsf_run, fun _ => hsf_tpidr, fun _ => hcut1⟩
        · have hinvF : invert = false := by cases invert <;> simp_all
          subst hinvF
          have hnotReal : splice = false → False := by
            intro hspF
            have hact : actual = true := hchk hspF
            have hcond := hs1_pstate (hreal42 hspF)
            rw [hcond] at hact_eq
            rw [hact] at hact_eq; cases hact_eq
          by_cases hspF : splice = false
          · exact (hnotReal hspF).elim
          · dsimp only [] at hnext1
            simp only [Bool.bne_false, ↓reduceIte] at hnext1
            let s2 := s1.setPC (s1.pc + 8#64)
            have hs2_pc : s2.pc = 0x100c#64 := by simp [s2, CpuState.setPC, hs1_pc]
            have hs2_mem : s2.mem = m := hs1_mem
            have hs2_ic : ∀ a, s2.icache a = .synced := hs1_ic
            have hs2_run : s2.status = .Running := hs1_run
            have hs2_mov : s2.sve.pendingMovprfx = none := hs1_mov
            have hs2_lr : s2.readReg64 Reg.lr = 0xdead0000#64 := hs1_lr
            have hs2_sp : s2.sp = 0x2000#64 := hs1_sp
            cases hnext1 with
            | here hd => exact (hnoEarly s2 _ (by rw [hs2_pc]; decide) hd).elim
            | stepNormal _ _ _ hnext2 =>
              have hf3' : Program.noSyscalls.fetchState s2 = some i3 := by
                rw [fetchState_eq_fetchMem hs2_ic, hs2_mem, hs2_pc]; exact hf3
              have h3 := hnext2 _ (step_exec_pure hs2_run hf3' (by decide) hs2_mov)
              let sf := execInstPure i3 s2
              have hsf_pc : sf.pc = 0xdead0000#64 := by simp [sf, i3, execInstPure, CpuState.setPC, hs2_lr]
              have hsf_mem : sf.mem = m := by simp [sf, i3, execInstPure, CpuState.setPC, hs2_mem]
              have hsf_run : sf.status = .Running := by simp [sf, i3, execInstPure, CpuState.setPC, hs2_run]
              have hsf_sp : sf.sp = 0x2000#64 := by simp [sf, i3, execInstPure, CpuState.setPC, hs2_sp]
              have hdone := declass_nil_at_unmapped_done (by rw [hsf_mem, hsf_pc]; exact hnoLr) hnoHalt h3
              exact ⟨sf, _, hdone, hsf_pc, hsf_sp, hsf_run,
                (fun h => by rw [hcut1] at h; cases h), (fun h => (hspF h).elim)⟩
  have hReal := stepFrom0 false _ 42#64
    (hreal 42#64 emp (mkRegState m defaultCenv 42#64 0#64) (by decide) (mkOk 42#64) rfl (mkPre 42#64))
    (fun _ _ hh hd => by
      rcases subroutineStop_of_outcome hd.1 with ⟨_, _, hr⟩ | hr | ⟨_, hr⟩ | hr <;>
        rw [hh] at hr <;> cases hr)
    (fun s' _ hne hd => by
      rcases hd.1 with ⟨⟨hpc, _, _⟩, _, _⟩ | ⟨_, hf⟩ | ⟨_, _, hf⟩ | ⟨_, hf⟩
      · have hlr : (mkRegState m defaultCenv 42#64 0#64).readReg64 Reg.lr = 0xdead0000#64 := by
          simp [mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write]
        exact hne (hpc.trans hlr)
      · exact (sat_pure_sep_elim hf True.intro).1
      · exact (sat_pure_sep_elim hf True.intro).1
      · exact (sat_pure_sep_elim hf True.intro).1)
    (fun _ => rfl)
  rcases hReal with ⟨sfR, _, hdR, hpcR, hspR, hrunR, htpidrR, hcut1⟩
  have hretR : Returned (mkRegState m defaultCenv 42#64 0#64) sfR := by
    refine ⟨?_, ?_, hrunR⟩
    · simp [hpcR, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
        RegFile.read, RegFile.write]
    · simp [hspR, mkRegState, defaultCenv, CpuState.writeReg64]
  have hexR : exitEnv.tpidrEl0 = 42#64 := by
    have h := congrArg ExitEnv.tpidrEl0 (hdR.2.2.1 hretR).2
    simpa [ExitEnv.ofState, htpidrR (hcut1 rfl)] using h.symm
  have hDummy := stepFrom0 true _ 0#64
    (hsim 0#64 emp (mkRegState m defaultCenv 0#64 0#64) (mkOk 0#64) rfl (mkPre 0#64))
    (fun _ _ hh hd => by
      rcases hd.1 with ⟨_, _, hr⟩ | hr | ⟨_, hr⟩ | hr <;> rw [hh] at hr <;> cases hr)
    (fun s' _ hne hd => by
      have hst : s'.status = .Running := hd.2.1.trans hdR.2.1.symm |>.trans hrunR
      rcases hd.1 with ⟨hpc, _, _⟩ | hp | ⟨_, he⟩ | ho
      · have hlr : (mkRegState m defaultCenv 0#64 0#64).readReg64 Reg.lr = 0xdead0000#64 := by
          simp [mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write]
        exact hne (hpc.trans hlr)
      · rw [hst] at hp; cases hp
      · rw [hst] at he; cases he
      · rw [hst] at ho; cases ho)
    (fun h => by cases h)
  rcases hDummy with ⟨sfD, _, hdD, hpcD, hspD, hrunD, htpidrD, _⟩
  have hretD : Returned (mkRegState m defaultCenv 0#64 0#64) sfD := by
    refine ⟨?_, ?_, hrunD⟩
    · simp [hpcD, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
        RegFile.read, RegFile.write]
    · simp [hspD, mkRegState, defaultCenv, CpuState.writeReg64]
  have hexD : exitEnv.tpidrEl0 = 0#64 := by
    have h := congrArg ExitEnv.tpidrEl0 (hdD.2.2.1 hretD).2
    simpa [ExitEnv.ofState, htpidrD (hcut1 rfl)] using h.symm
  rw [hexR] at hexD
  cases hexD

/-- `ByteLoc`, `checkCopies`, and `spliceCopies?` reject `LR` (`gpr 30`), empty copy lists,
    and zero-length slice copies. -/
theorem byteLoc_and_copies_guards (s : State) (bs : List (BitVec 8)) :
    ByteLoc.read? s (.gpr 30#5) 8 = none ∧
    ByteLoc.write? s (.gpr 30#5) bs = none ∧
    checkCopies s [] bs = false ∧
    spliceCopies? s [] bs = none ∧
    checkCopies s [⟨0, 0, .gpr 0#5⟩] bs = false ∧
    spliceCopies? s [⟨0, 0, .gpr 0#5⟩] bs = none := by
  refine ⟨by simp [ByteLoc.read?], ?_, rfl, rfl, rfl, rfl⟩
  simp [ByteLoc.write?, ByteLoc.writeAt?]

/-- `AbiPolicy.sysvPreserveTpidr` leaves `X18` caller-clobbered while requiring `TPIDR_EL0`
    preservation, and is the default `AbiPolicy` for `subroutine_ct` and `ComputesCT`. -/
theorem sysvPreserveTpidr_enforces_tpidr_allows_x18_clobber :
    let s0 : State := { (default : State) with tpidrEl0 := 0x1000#64 }
    let sfClobberX18 : State := s0.writeReg64 (.gpr 18#5) 0xdeadbeef#64
    let sfClobberTpidr : State := { s0 with tpidrEl0 := 0x2000#64 }
    AbiPolicyPreserved .sysvPreserveTpidr s0 sfClobberX18 ∧
    ¬ AbiPolicyPreserved .sysvPreserveTpidr s0 sfClobberTpidr ∧
    AbiPolicyPreserved .sysv s0 sfClobberTpidr := by
  refine ⟨⟨trivial, rfl⟩, ?_, ⟨trivial, trivial⟩⟩
  rintro ⟨_, htp⟩
  cases htp

/-- `MSR FPSR, X1; RET`: writes the secret `X1` into sticky `FPSR` (masked by `fpsrMask`) and
    returns, emitting identical `.classicCt` traces across secrets `0#64` and `1#64`. -/
def fpsrSmuggleBytes : List (BitVec 8) :=
  leBytes32 0xd51b4421#32 ++ leBytes32 0xd65f03c0#32

/-- Secret-dependent `FPSR` mutation violates `subroutine_ct` (and therefore `ComputesCT`) even
    under `.classicCt`, because `ExitEnv.ofState sf` pins `sf.fpsr` across all secrets. -/
theorem fpsr_smuggle_not_subroutine_ct (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ subroutine_ct .classicCt .noSyscalls
        (CodeBytesLoaded 0x1000#64 fpsrSmuggleBytes) 0x1000#64
        regPairEnc.validLayout (regPairEnc.toSpec f) := by
  intro hct
  let m := mkRxMem 0x1000#64 fpsrSmuggleBytes
  have hload : CodeBytesLoaded 0x1000#64 fpsrSmuggleBytes m := mkRxMem_loaded _ _ (by decide)
  have huva : UserVaMapped m := mkRxMem_userVa _ _ (by decide)
  let i0 := Instr.sysReg false 0x5a21#15 (.gpr 1#5)
  let i1 := Instr.ret (.gpr 30#5)
  have hf0 : Program.noSyscalls.fetchMem m 0x1000#64 = some i0 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 0)
      (w := 0xd51b4421#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hf1 : Program.noSyscalls.fetchMem m 0x1004#64 = some i1 :=
    (fetchMem_of_codeBytesLoaded_word (prog := Program.noSyscalls) (off := 4)
      (w := 0xd65f03c0#32) hload (by decide) (by decide) (by decide)).trans (by decide)
  have hnoLr : Program.noSyscalls.fetchMem m 0xdead0000#64 = none := by decide +kernel
  obtain ⟨_trace, exitEnv, _exitStatus, hrun⟩ := hct () trivial defaultCenv () () 0#64 trivial
  have runFor : ∀ s : BitVec 64, exitEnv.fpsr = (s.truncate 32 &&& fpsrMask) := by
    intro s
    let st := mkRegState m defaultCenv 0#64 s
    have hOk : CtEntryOk .classicCt (CodeBytesLoaded 0x1000#64 fpsrSmuggleBytes) 0x1000#64
        WellFormedEntry defaultCenv st :=
      ⟨⟨rfl, rfl, by simp [CpuState.spAligned, st, mkRegState, defaultCenv, CpuState.writeReg64], rfl⟩,
        mkRegState_cenv .., ⟨trivial, ditCpu_valid⟩, ⟨huva, ⟨BitVec.zero_and, BitVec.zero_and⟩, ⟨rfl, rfl, rfl⟩, rfl⟩,
        hload, fun _ _ => rfl⟩
    have hPre : st.mem ⊨ (regPairEnc.toSpec f).pre ((), ⟨0#64, s⟩) st ∗ emp :=
      sat_pure_sep_emp _ ⟨mkRegState_x0 .., mkRegState_x1 ..⟩
    have h0 := hrun s emp st hOk rfl hPre
    have hnotRet0 : ¬ Returned st st := by
      rintro ⟨hpc, _, _⟩
      simp [st, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
        RegFile.read, RegFile.write] at hpc
    cases h0 with
    | here hd =>
      rcases hd.1 with ⟨hr, _, _⟩ | ⟨hp, _⟩ | ⟨_, he, _⟩ | ⟨ho, _⟩
      · exact (hnotRet0 hr).elim
      · cases hp
      · cases he
      · cases ho
    | step _ _ hnext0 =>
      have h1 := hnext0 _ (step_exec_pure rfl (by rw [fetchState_eq_fetchMem (fun _ => rfl)]; exact hf0) (by decide))
      let s1 := execInstPure i0 st
      have hs1_eq : s1 = (st.setFpsr (s.truncate 32 &&& fpsrMask)).advancePC := by
        simp [s1, i0, execInstPure, st, mkRegState_x1]
      have hs1_pc : s1.pc = 0x1004#64 := by simp [hs1_eq, CpuState.advancePC, CpuState.setFpsr, st, mkRegState, CpuState.writeReg64]
      have hs1_mem : s1.mem = m := by simp [hs1_eq, CpuState.advancePC, CpuState.setFpsr, st, mkRegState, CpuState.writeReg64]
      have hs1_ic : ∀ a, s1.icache a = .synced := fun _ => by
        simp [hs1_eq, CpuState.advancePC, CpuState.setFpsr, st, mkRegState, CpuState.writeReg64]
      have hs1_run : s1.status = .Running := by simp [hs1_eq, CpuState.advancePC, CpuState.setFpsr, st, mkRegState, CpuState.writeReg64]
      have hs1_mov : s1.sve.pendingMovprfx = none := by simp [hs1_eq, CpuState.advancePC, CpuState.setFpsr, st, mkRegState, CpuState.writeReg64]; rfl
      cases h1 with
      | here hd =>
        rcases hd.1 with ⟨⟨hpc, _, _⟩, _, _⟩ | ⟨hp, _⟩ | ⟨_, he, _⟩ | ⟨ho, _⟩
        · rw [hs1_pc] at hpc
          simp [st, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write] at hpc
        · rw [hs1_run] at hp; cases hp
        · rw [hs1_run] at he; cases he
        · rw [hs1_run] at ho; cases ho
      | step _ _ hnext1 =>
        have h2 := hnext1 _ (step_exec_pure hs1_run (by rw [fetchState_eq_fetchMem hs1_ic, hs1_mem, hs1_pc]; exact hf1) (by decide) hs1_mov)
        let sf := execInstPure i1 s1
        have hsf_pc : sf.pc = 0xdead0000#64 := by
          simp [sf, i1, execInstPure, CpuState.setPC, hs1_eq, CpuState.advancePC, CpuState.setFpsr,
            st, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write]
        have hsf_mem : sf.mem = m := by simp [sf, i1, execInstPure, CpuState.setPC, hs1_mem]
        have hsf_run : sf.status = .Running := by simp [sf, i1, execInstPure, CpuState.setPC, hs1_run]
        have hsf_sp : sf.sp = st.sp := by
          simp [sf, i1, execInstPure, CpuState.setPC, hs1_eq, CpuState.advancePC, CpuState.setFpsr]
        have hsf_fpsr : sf.fpsr = (s.truncate 32 &&& fpsrMask) := by
          simp [sf, i1, execInstPure, CpuState.setPC, hs1_eq, CpuState.advancePC, CpuState.setFpsr]
        have hdone : Returned st sf → LeakageModel.classicCt.Exit st sf ∧ ExitEnv.ofState sf = exitEnv := by
          cases h2 with
          | here hd => exact hd.2.2.1
          | step _ _ hnext2 =>
            have h3 := hnext2 _ (Step.halt_unmapped hsf_run
              (fetchState_none_of_fetchMem_none (by rw [hsf_mem, hsf_pc]; exact hnoLr)))
            cases h3 with
            | here hd =>
              rcases hd.1 with ⟨⟨_, _, hr⟩, _, _⟩ | ⟨hr, _⟩ | ⟨_, hr, _⟩ | ⟨hr, _⟩ <;> cases hr
            | step hr _ _ => cases hr
        have hret : Returned st sf := by
          refine ⟨?_, hsf_sp, hsf_run⟩
          simp [hsf_pc, st, mkRegState, defaultCenv, CpuState.writeReg64, CpuState.readReg64,
            RegFile.read, RegFile.write]
        have h := congrArg ExitEnv.fpsr (hdone hret).2
        simpa [ExitEnv.ofState, hsf_fpsr] using h.symm
  have h0 := runFor 0#64
  have h1 := runFor 1#64
  have hneq : (0#64 : BitVec 64).truncate 32 &&& fpsrMask ≠ (1#64 : BitVec 64).truncate 32 &&& fpsrMask := by
    decide
  exact hneq (h0.symm.trans h1)

theorem fpsr_smuggle_not_computesCT (f : BitVec 64 → BitVec 64 → BitVec 64) :
    ¬ ComputesCT .classicCt .noSyscalls
        (CodeBytesLoaded 0x1000#64 fpsrSmuggleBytes) 0x1000#64 f regPairEnc :=
  fun hct => fpsr_smuggle_not_subroutine_ct f hct.2

end ProofLib.Testing.Effects.SubroutineCt

end
