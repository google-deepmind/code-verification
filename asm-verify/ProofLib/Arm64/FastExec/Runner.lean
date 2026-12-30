/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.FastExec
public import ProofLib.Arm64.FastExec.DecCache
public import ProofLib.Arm64.FastExec.HoareHookBridge
public import ProofLib.Arm64.Process.FastElf
public import ProofLib.Arm64.FastExec.State
public import ProofLib.Arm64.FastExec.EvalHotAlu
public import ProofLib.Arm64.FastExec.EvalHotMem
public import ProofLib.Arm64.FastExec.EvalFallback
public import ProofLib.Arm64.FastExec.FastSyscalls
public import ProofLib.Arm64.FastExec.ReconvergentDiamond
public import ProofLib.Arm64.FastExec.MuslMemsetDiamond

/-!
# AArch64 Fast Partial-Execution Runner & Whole-Binary Drivers (`ProofLib.Arm64.FastExec.Runner`)

- **Layer / Role**: Top-level AArch64 fast-execution driver (`ProofLibFastExecArm64`, `Role::Proof`).
- **Purpose & Key Exports**:
  1. **Cached Instruction Fetch & Decode (`fastFetchDecode`, `fastFetchDecode_sound`,
     `fastFetchDecode_guarded`)**:
     Queries the frozen `DecCache` in $O(1)$ before falling back to `FastMem.fastRead32Exec?`
     (populating the cache on frozen executable misses) or `FastMem.fastCanExec` (uncached
     fallback), proved sound against `Arm64.Program.pureMem.fetchMem`.
  2. **Unified Single-Step Dispatchers (`fastStep1PartialCore`, `fastStep1Partial`,
     `fastStep1PartialNoVarTimeCore`, `fastStep1PartialNoVarTime`, `fastStep1PartialCtCore`,
     `fastStep1PartialCt`)**:
     `fastStep1PartialCore` strictly dispatches 1 step: `SVC #0` to `fastExecSyscallPartial` (all
     25 modeled syscalls) and all other instructions through `evalHotAluPartial` →
     `evalHotMemPartial` → `evalFallbackPartial` with $O(1)$ hot-field WHNF forcing
     (`forceHotStep`) to prevent thunk accumulation during kernel reduction. `fastStep1Partial`,
     `fastStep1PartialNoVarTime`, and `fastStep1PartialCt` add a zero-overhead cold-path fallback
     to `tryStepZeroSlackDiamond`, `tryStepMuslMemsetZvaDiamond`, and `tryStepCbzDiamond` for
     reconvergent branch diamonds, with guarded soundness theorems preserving `Agrees`,
     `KeepsFrozen`, `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved` for both
     `Arm64.StepReaches` and `Arm64.StepReachesTrace`.
  3. **Balanced Binary-Tree & Exact-Count Multi-Step Runners (`fastRunPowPartial`,
     `fastRunStepsPartial`, `fastRunUntilPcPartial`, `fastRunUntilExitPartial`, and CT variants)**:
     Run up to `2 ^ k` or exact `n` steps with logarithmic recursion depth, short-circuiting on
     non-`.Running` states or breakpoint `targetPc`, with both standard (`*_sound`) and guarded
     (`*_guarded_sound`) `StepReaches` / `StepReachesTrace` soundness theorems.
  4. **Computable ELF Initialization (`initElfPartialState`, `initElfPartialState_agrees`,
     `initElfPartialState_exists_loadState`, `initElfPartialState_guardedStaticMapped`)**:
     Computably initializes `Arm64PartialFastState` directly from a validated
     `FastElfCore.FastElfDesc`, lazy `FastRegion`s, and `AsmCore.Process.ProcessInputs`, proving
     both `ElfImage.loadState` success and initial `Agrees (fun _ => 0#64) s0`.
  5. **Whole-Binary Process & Hook Composition Theorems (`FastOutcomeAgrees`,
     `FastOutcomeAgrees.checkStderrIn_sound`, `FastOutcomeAgrees.matchesFilesExcluding_sound`,
     `processRunsTo_of_fastRunUntilExit`, `elfRunsTo_of_fastRunUntilExit`,
     `composePartialHookStep`, `elfRunsTo_of_fastRunWithHook`, and CT counterparts)**:
     Lift fast partial execution—optionally spliced with verified Hoare/subroutine hooks via
     `HoareHookBridge` and `applyHookReturn`—directly to `Arm64.Process.ProcessRunsTo` and
     `Arm64.Process.ElfRunsTo`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. $O(1)$ Hot-Field WHNF Forcing & Cached Fetch/Decode (`fastFetchDecode`) -/

/-- Force the outer `FastMem` constructor and top dirty-map root to WHNF in $O(1)$ without
    traversing segment lists or previous VMA layers. -/
@[expose, inline] def forceFastMemHead {α : Type} : FastMem → (FastMem → α) → α
  | .init baseRegs stackBase stackLen dirty, k =>
    dirty.force fun dirty' => k (.init baseRegs stackBase stackLen dirty')
  | .vmaOp prev op dirty, k =>
    dirty.force fun dirty' => k (.vmaOp prev op dirty')

@[simp] theorem forceFastMemHead_eq {α : Type} (fm : FastMem) (k : FastMem → α) :
    forceFastMemHead fm k = k fm := by
  cases fm <;> simp [forceFastMemHead]

/-- Force hot per-step fields of `Arm64PartialFastState` to WHNF in $O(1)$ (never traversing
    `FastFs` byte lists, `trace`, `mmaps`, or `memTags.layers`), preventing lazy thunk buildup
    across long kernel-reduction runs. -/
@[expose, inline] def forceHotStep {α : Type} (ps : Arm64PartialFastState)
    (k : Arm64PartialFastState → α) : α :=
  Arm64PartialFastState.casesOn (motive := fun _ => α) ps
    fun fs gprTags vregTags pstatePoison fpsrPoison fpcrPoison ditPoison memTags mmaps nextMmapId
        staticLoEnd staticHiStart guardedStatic exclMon exclMonState cpuExact =>
      Arm64FastState.casesOn (motive := fun _ => α) fs
        fun regs vregs sp pc pstate fpsr fpcr tpidrEl0 dit exclFails cpu status mem ffs decCache
            brkStart brk physMemAvail trace sigActions sigAltStack sigMask sigPending
            trackCt ctTrace? =>
          forceR32 regs fun regs =>
          forceR32 vregs fun vregs =>
          forceBv64 sp fun sp =>
          forceBv64 pc fun pc =>
          forcePState pstate fun pstate =>
          forceExecStatus status fun status =>
          forceFastMemHead mem fun mem =>
          decCache.force fun decCache =>
          forceR32 gprTags fun gprTags =>
          forceR32 vregTags fun vregTags =>
          forceBool pstatePoison fun pstatePoison =>
          forceBool fpsrPoison fun fpsrPoison =>
          forceBool fpcrPoison fun fpcrPoison =>
          forceBool ditPoison fun ditPoison =>
            k ⟨⟨regs, vregs, sp, pc, pstate, fpsr, fpcr, tpidrEl0, dit, exclFails, cpu, status, mem,
                ffs, decCache, brkStart, brk, physMemAvail, trace, sigActions, sigAltStack,
                sigMask, sigPending, trackCt, ctTrace?⟩,
               gprTags, vregTags, pstatePoison, fpsrPoison, fpcrPoison, ditPoison, memTags, mmaps,
               nextMmapId, staticLoEnd, staticHiStart, guardedStatic, exclMon, exclMonState, cpuExact⟩

@[simp] theorem forceHotStep_eq {α : Type} (ps : Arm64PartialFastState)
    (k : Arm64PartialFastState → α) : forceHotStep ps k = k ps := by
  rcases ps with ⟨fs, gprTags, vregTags, pstatePoison, fpsrPoison, fpcrPoison, ditPoison, memTags,
    mmaps, nextMmapId, staticLoEnd, staticHiStart, guardedStatic, exclMon, exclMonState, cpuExact⟩
  cases fs
  simp only [forceHotStep, forceR32_eq, forceBv64_eq, forcePState_eq, forceExecStatus_eq,
    forceFastMemHead_eq, DecCache.force_eq, forceBool_eq]

/-- Force the result of a single step (`Option Arm64PartialFastState`) to WHNF in $O(1)$. -/
@[expose, inline] def forceOptHot (o : Option Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState) o none fun ps' =>
    forceHotStep ps' some

@[simp] theorem forceOptHot_eq (o : Option Arm64PartialFastState) :
    forceOptHot o = o := by
  cases o <;> simp [forceOptHot]

/-- Cached instruction fetch and decode at `ps.fs.pc`:
    1. Checks `ps.fs.decCache.get? ps.fs.pc` first ($O(1)$ hit, zero `FastMem` lookup or decode).
    2. On miss, verifies 4-byte alignment, 48-bit user VA bounds, and concrete memory tags across
       `[pc, pc + 4)`.
    3. Reads via `ps.fs.mem.fastRead32Exec? pc` (frozen executable `.text`), decodes via
       `Arm64.decode`, and inserts `(pc, inst)` into `decCache`; falls back to uncached
       `fastCanExec` + `read32` if executable memory is writable. -/
@[expose] def fastFetchDecode (ps : Arm64PartialFastState) :
    Option (Arm64.Instr × Arm64PartialFastState) :=
  let pc := ps.fs.pc
  Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
    (ps.fs.decCache.get? pc)
    (if (pc.toNat &&& 3) == 0 && decide (pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT) &&
        ps.memTags.isRangeAllConc pc 4 then
      Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
        (ps.fs.mem.fastRead32Exec? pc)
        (if ps.fs.mem.fastCanExec pc 4 then
          Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
            (Arm64.decode (ps.fs.mem.read32 pc))
            none
            fun inst => some (inst, ps)
        else none)
        fun w =>
          Option.casesOn (motive := fun _ => Option (Arm64.Instr × Arm64PartialFastState))
            (Arm64.decode w)
            none
            fun inst => some (inst, ps.setDecCache (ps.fs.decCache.set pc inst))
    else none)
    fun inst => some (inst, ps)

private theorem bv64_and3_nat_eq_zero_iff (pc : BitVec 64) :
    ((pc.toNat &&& 3) == 0) = true ↔ pc.toNat % 4 = 0 := by
  rw [beq_iff_eq, Nat.and_two_pow_sub_one_eq_mod pc.toNat 2]

private theorem bv64_and3_eq_zero_of_mod4 {pc : BitVec 64} (h : pc.toNat % 4 = 0) :
    pc &&& 3#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [Nat.and_two_pow_sub_one_eq_mod pc.toNat 2]
  exact h

private theorem not_inActiveMmap_of_shadow_mapped {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) {a : BitVec 64} (hmap : (ps.fs.mem.perm a).mapped = true) :
    ∀ r ∈ ps.mmaps, ¬ InActiveMmap ρ r a := by
  intro r hr ⟨hact, hlo, hhi⟩
  have hlim : (ρ r.id).toNat + r.len ≤ Arm64.USER_VA_LIMIT := (h.placementOk.2.2.2.2.1 r hr hact).2.2.2.2.2
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  let off := a.toNat - (ρ r.id).toNat
  have hoff : off < r.len := by omega
  have ha_eq : ρ r.id + BitVec.ofNat 64 off = a := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hnone := h.relDisjointStatic r hr hact off hoff
  rw [ha_eq] at hnone
  rw [hnone] at hmap
  cases hmap

private theorem perm_mapped_of_x {p : Option AsmCore.Perm} (hx : p.x = true) :
    p.mapped = true := by
  cases p with
  | none => cases hx
  | some _ => rfl

private theorem fetchMem_of_static_exec {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hmod : ps.fs.pc.toNat % 4 = 0)
    (hlim : ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT)
    (hconc : ps.memTags.isRangeAllConc ps.fs.pc 4 = true)
    (hex : ps.fs.mem.toMem.canExec ps.fs.pc 4 = true) :
    s.mem.canExec ps.fs.pc 4 = true ∧
    (∀ j < 4, s.mem.perm (ps.fs.pc + BitVec.ofNat 64 j) =
      ps.fs.mem.toMem.perm (ps.fs.pc + BitVec.ofNat 64 j)) ∧
    s.mem.read32 ps.fs.pc = ps.fs.mem.toMem.read32 ps.fs.pc := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hex4 := DecCache.allPerm_four_iff.mp hex
  have hconc4 := PartialMemTags.isRangeAllConc_sound hconc
  have hbyte : ∀ j < 4,
      s.mem.perm (ps.fs.pc + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.perm (ps.fs.pc + BitVec.ofNat 64 j) ∧
      s.mem.read8 (ps.fs.pc + BitVec.ofNat 64 j) =
        ps.fs.mem.toMem.read8 (ps.fs.pc + BitVec.ofNat 64 j) := by
    intro j hj
    have hj_lt : (ps.fs.pc + BitVec.ofNat 64 j).toNat < Arm64.USER_VA_LIMIT := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hxj : (ps.fs.mem.perm (ps.fs.pc + BitVec.ofNat 64 j)).x = true := by
      rw [FastMem.perm_eq]; exact hex4 j hj
    have hmapj : (ps.fs.mem.perm (ps.fs.pc + BitVec.ofNat 64 j)).mapped = true :=
      perm_mapped_of_x hxj
    have hno := not_inActiveMmap_of_shadow_mapped hag hmapj
    obtain ⟨hperm, _, hread⟩ := hag.staticMem (ps.fs.pc + BitVec.ofNat 64 j) hj_lt hno
    have htag := hconc4 j hj
    have hread_eq := hread hmapj
    rw [htag] at hread_eq
    exact ⟨by rwa [FastMem.perm_eq] at hperm, by simpa [ByteTag.agrees, FastMem.read8_eq] using hread_eq⟩
  have hcanExec : s.mem.canExec ps.fs.pc 4 = true := by
    unfold AsmCore.Mem.canExec
    rw [DecCache.allPerm_four_iff]
    intro j hj
    rw [(hbyte j hj).1]
    exact hex4 j hj
  have hr0 := (hbyte 0 (by omega)).2
  have hr1 := (hbyte 1 (by omega)).2
  have hr2 := (hbyte 2 (by omega)).2
  have hr3 := (hbyte 3 (by omega)).2
  have hread32 : s.mem.read32 ps.fs.pc = ps.fs.mem.toMem.read32 ps.fs.pc := by
    unfold AsmCore.Mem.read32
    rw [show ps.fs.pc = ps.fs.pc + BitVec.ofNat 64 0 from by simp] at *
    rw [hr0, hr1, hr2, hr3]
  exact ⟨hcanExec, fun j hj => (hbyte j hj).1, hread32⟩

/-- Soundness of `fastFetchDecode`: a successful fetch certifies `Program.pureMem.fetchMem` on `s`
    and preserves `Agrees` (including `DecCache.Inv` when a newly fetched frozen instruction is
    cached). -/
theorem fastFetchDecode_sound {ρ : Nat → BitVec 64} {ps ps1 : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hfetch : fastFetchDecode ps = some (inst, ps1)) :
    Arm64.Program.pureMem.fetchMem s.mem s.pc = some inst ∧ ps1.Agrees ρ s := by
  unfold fastFetchDecode at hfetch
  dsimp only at hfetch
  cases hget : ps.fs.decCache.get? ps.fs.pc with
  | some cached =>
    rw [hget] at hfetch
    injection hfetch with hpair
    injection hpair with hinst hps1
    subst hinst hps1
    refine ⟨?_, hag⟩
    rw [hag.pc]
    exact DecCache.fetchMem_of_get? hag.decCacheInv hget Arm64.Program.pureMem
  | none =>
    rw [hget] at hfetch
    dsimp only at hfetch
    by_cases hchk : (((ps.fs.pc.toNat &&& 3) == 0 &&
        decide (ps.fs.pc.toNat + 4 ≤ Arm64.USER_VA_LIMIT) &&
        ps.memTags.isRangeAllConc ps.fs.pc 4)) = true
    · simp only [hchk, ↓reduceIte] at hfetch
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨hmod_b, hlim⟩, hconc⟩ := hchk
      have hmod : ps.fs.pc.toNat % 4 = 0 := (bv64_and3_nat_eq_zero_iff ps.fs.pc).mp hmod_b
      cases hfr : ps.fs.mem.fastRead32Exec? ps.fs.pc with
      | some w =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        cases hdec : Arm64.decode w with
        | none => rw [hdec] at hfetch; cases hfetch
        | some decInst =>
          rw [hdec] at hfetch
          injection hfetch with hpair
          injection hpair with hinst hps1
          subst hinst hps1
          obtain ⟨hex, hfrozen, hw_eq⟩ := FastMem.fastRead32Exec?_eq_some hag.permSound hfr
          obtain ⟨hcanExec_s, hperm_s, hread32_s⟩ :=
            fetchMem_of_static_exec hag hmod hlim hconc hex
          have hdec_s : Arm64.decode (s.mem.read32 ps.fs.pc) = some decInst := by
            rw [hread32_s, ← hw_eq, hdec]
          have hfm_s : Arm64.Program.pureMem.fetchMem s.mem s.pc = some decInst := by
            rw [hag.pc]
            unfold Arm64.CpuProgram.fetchMem
            simp [hmod, hcanExec_s, hdec_s]
          have hfr_s : ∀ j < 4, s.mem.Frozen (ps.fs.pc + BitVec.ofNat 64 j) := by
            intro j hj
            unfold AsmCore.Mem.Frozen
            rw [hperm_s j hj]
            exact hfrozen j hj
          have hdc_s : (ps.fs.decCache.set ps.fs.pc decInst).Inv s.mem :=
            DecCache.inv_set hag.decCacheInv (bv64_and3_eq_zero_of_mod4 hmod)
              hcanExec_s hfr_s hdec_s
          exact ⟨hfm_s, Arm64PartialFastState.setDecCache_agrees hag hdc_s⟩
      | none =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        by_cases hce : ps.fs.mem.fastCanExec ps.fs.pc 4 = true
        · simp only [hce, ↓reduceIte] at hfetch
          cases hdec : Arm64.decode (ps.fs.mem.read32 ps.fs.pc) with
          | none => rw [hdec] at hfetch; cases hfetch
          | some decInst =>
            rw [hdec] at hfetch
            injection hfetch with hpair
            injection hpair with hinst hps1
            subst hinst hps1
            have hex : ps.fs.mem.toMem.canExec ps.fs.pc 4 = true := by
              rwa [FastMem.fastCanExec_eq hag.permSound] at hce
            obtain ⟨hcanExec_s, _, hread32_s⟩ :=
              fetchMem_of_static_exec hag hmod hlim hconc hex
            have hdec_s : Arm64.decode (s.mem.read32 ps.fs.pc) = some decInst := by
              rw [hread32_s, ← FastMem.read32_eq, hdec]
            refine ⟨?_, hag⟩
            rw [hag.pc]
            unfold Arm64.CpuProgram.fetchMem
            simp [hmod, hcanExec_s, hdec_s]
        · simp only [hce, Bool.false_eq_true, ↓reduceIte] at hfetch
          cases hfetch
    · simp only [hchk, Bool.false_eq_true, ↓reduceIte] at hfetch
      cases hfetch

/-- `fastFetchDecode` only updates `decCache`, leaving `guardedStatic`, `fs.mem`, and `exclMon`
    unchanged. -/
theorem fastFetchDecode_exclMon {ps ps1 : Arm64PartialFastState} {inst : Arm64.Instr}
    (hfetch : fastFetchDecode ps = some (inst, ps1)) :
    ps1.exclMon = ps.exclMon := by
  unfold fastFetchDecode at hfetch
  dsimp only at hfetch
  cases hget : ps.fs.decCache.get? ps.fs.pc with
  | some cached =>
    rw [hget] at hfetch
    injection hfetch with hpair
    injection hpair with _ hps1
    subst hps1; rfl
  | none =>
    rw [hget] at hfetch
    dsimp only at hfetch
    split at hfetch
    · cases hfr : ps.fs.mem.fastRead32Exec? ps.fs.pc with
      | some w =>
        rw [hfr] at hfetch; dsimp only at hfetch
        cases hdec : Arm64.decode w with
        | none => rw [hdec] at hfetch; cases hfetch
        | some decInst =>
          rw [hdec] at hfetch
          injection hfetch with hpair
          injection hpair with _ hps1
          subst hps1; rfl
      | none =>
        rw [hfr] at hfetch; dsimp only at hfetch
        split at hfetch
        · cases hdec : Arm64.decode (ps.fs.mem.read32 ps.fs.pc) with
          | none => rw [hdec] at hfetch; cases hfetch
          | some decInst =>
            rw [hdec] at hfetch
            injection hfetch with hpair
            injection hpair with _ hps1
            subst hps1; rfl
        · cases hfetch
    · cases hfetch

/-- `fastFetchDecode` only updates `decCache`, leaving `guardedStatic` and `fs.mem` unchanged. -/
theorem fastFetchDecode_guarded {ps ps1 : Arm64PartialFastState} {inst : Arm64.Instr}
    (hfetch : fastFetchDecode ps = some (inst, ps1)) :
    ps1.guardedStatic = ps.guardedStatic ∧ ps1.fs.mem = ps.fs.mem := by
  unfold fastFetchDecode at hfetch
  dsimp only at hfetch
  cases hget : ps.fs.decCache.get? ps.fs.pc with
  | some cached =>
    rw [hget] at hfetch
    injection hfetch with hpair
    injection hpair with _ hps1
    subst hps1
    exact ⟨rfl, rfl⟩
  | none =>
    rw [hget] at hfetch
    dsimp only at hfetch
    split at hfetch
    · cases hfr : ps.fs.mem.fastRead32Exec? ps.fs.pc with
      | some w =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        cases hdec : Arm64.decode w with
        | none => rw [hdec] at hfetch; cases hfetch
        | some decInst =>
          rw [hdec] at hfetch
          injection hfetch with hpair
          injection hpair with _ hps1
          subst hps1
          exact ⟨rfl, by simp [Arm64PartialFastState.setDecCache, Arm64FastState.withDecCache]⟩
      | none =>
        rw [hfr] at hfetch
        dsimp only at hfetch
        split at hfetch
        · cases hdec : Arm64.decode (ps.fs.mem.read32 ps.fs.pc) with
          | none => rw [hdec] at hfetch; cases hfetch
          | some decInst =>
            rw [hdec] at hfetch
            injection hfetch with hpair
            injection hpair with _ hps1
            subst hps1
            exact ⟨rfl, rfl⟩
        · cases hfetch
    · cases hfetch

private theorem guardedStaticMapped_of_eq {ps ps1 : Arm64PartialFastState}
    (hgs : ps1.guardedStatic = ps.guardedStatic) (hfm : ps1.fs.mem = ps.fs.mem)
    (hgm : GuardedStaticMapped ps) : GuardedStaticMapped ps1 :=
  guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm

private theorem guarded_post_trans {ps0 ps1 ps2 : Arm64PartialFastState}
    {m0 m1 m2 : AsmCore.Memory}
    (hgs01 : ps1.guardedStatic = ps0.guardedStatic)
    (hg01 : GuardedStaticMapped ps0 →
      GuardedStaticMapped ps1 ∧ GuardedPreserved ps0.guardedStatic m0 m1)
    (hgs12 : ps2.guardedStatic = ps1.guardedStatic)
    (hg12 : GuardedStaticMapped ps1 →
      GuardedStaticMapped ps2 ∧ GuardedPreserved ps1.guardedStatic m1 m2) :
    ps2.guardedStatic = ps0.guardedStatic ∧
    (GuardedStaticMapped ps0 →
      GuardedStaticMapped ps2 ∧ GuardedPreserved ps0.guardedStatic m0 m2) :=
  ⟨hgs12.trans hgs01, fun hgm0 =>
    let ⟨hgm1, hgp01⟩ := hg01 hgm0
    let ⟨hgm2, hgp12⟩ := hg12 hgm1
    ⟨hgm2, GuardedPreserved.trans hgp01 (by rw [← hgs01]; exact hgp12)⟩⟩

/-! ## 2. Unified Single-Step Partial Dispatchers (`fastStep1PartialCore`, `fastStep1Partial`, & CT Variants) -/

/-- Check whether `inst` is allowed under the tracked local exclusive-monitor occupancy bit `mon`:
    `STXR*`/`STXP*` fail closed (`false`) unless `mon = true`. -/
@[expose, inline] def fastExclMonReady (inst : Arm64.Instr) (mon : Bool) : Bool :=
  match inst with
  | .stxr .. | .stxp .. => mon
  | _ => true

/-- Single-thread transition function for the tracked local exclusive-monitor occupancy bit
    `ps.exclMon`, matching `Arm64.Process.arm64ExclMonNext`. -/
@[expose, inline] def fastExclMonNext (inst : Arm64.Instr) (ps' : Arm64PartialFastState)
    (mon : Bool) : Bool :=
  match inst with
  | .ldxr .. | .ldxp .. => isRunningStatus ps'.fs.status
  | .stxr .. | .stxp .. => false
  | .barrier _ op2 => if op2 == 2#3 then false else mon
  | .system isHvc imm => if !isHvc && imm == 0#16 then false else mon
  | _ => mon

/-- Tiered monitored non-`SVC #0` partial evaluator: `evalHotAluPartial` → `evalHotMemPartial` →
    monitored `evalFallbackPartial`. Hot ALU and memory instructions execute with zero
    `fastExclMonReady`, `fastExclMonNext`, or `withExclMon` overhead. -/
@[expose, inline] def evalNonSvcPartial (ps : Arm64PartialFastState) (inst : Arm64.Instr) :
    Option Arm64PartialFastState :=
  optOrElse (evalHotAluPartial ps inst) fun _ =>
    optOrElse (evalHotMemPartial ps inst) fun _ =>
      if !fastExclMonReady inst ps.exclMon then none
      else
        optBind (evalFallbackPartial ps inst) fun ps' =>
          some (ps'.withExclMon (fastExclMonNext inst ps' ps.exclMon))

private theorem fastExclMonNext_withExclMon (inst : Arm64.Instr) (ps' : Arm64PartialFastState)
    (m mon : Bool) :
    fastExclMonNext inst (ps'.withExclMon m) mon = fastExclMonNext inst ps' mon := by
  unfold fastExclMonNext
  cases inst <;> simp

/-- Monitored guarded soundness of `evalNonSvcPartial`: preserves `Agrees`, `KeepsFrozen`,
    `inst ≠ SVC #0`, `guardedStatic`, `GuardedStaticMapped`, `GuardedPreserved`, and certifies
    `fastExclMonReady` and `ps'.exclMon = fastExclMonNext inst ps' ps.exclMon`. -/
theorem evalNonSvcPartial_guarded_mon_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalNonSvcPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) ∧
    fastExclMonReady inst ps.exclMon = true ∧
    ps'.exclMon = fastExclMonNext inst ps' ps.exclMon := by
  unfold evalNonSvcPartial at hstep
  cases h1 : evalHotAluPartial ps inst with
  | some ps1 =>
    rw [h1] at hstep
    injection hstep with hps'; subst hps'
    obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := evalHotAluPartial_guarded_sound hag h1
    obtain ⟨hex, hni⟩ := evalHotAluPartial_exclMon h1
    refine ⟨h1a, h1b, h1c, h1d, h1e, ?_, ?_⟩
    · cases inst <;> first | rfl | exact False.elim hni
    · cases inst <;> first | exact hex | exact False.elim hni
  | none =>
    rw [h1] at hstep
    dsimp only [optOrElse] at hstep
    cases h2 : evalHotMemPartial ps inst with
    | some ps2 =>
      rw [h2] at hstep
      injection hstep with hps'; subst hps'
      obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := evalHotMemPartial_guarded_sound hag h2
      obtain ⟨hex, hni⟩ := evalHotMemPartial_exclMon h2
      refine ⟨h2a, h2b, h2c, h2d, h2e, ?_, ?_⟩
      · cases inst <;> first | rfl | exact False.elim hni
      · cases inst <;> first | exact hex | exact False.elim hni
    | none =>
      rw [h2] at hstep
      dsimp only [optOrElse] at hstep
      by_cases hrdy : fastExclMonReady inst ps.exclMon = true
      · simp only [hrdy, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hfb : evalFallbackPartial ps inst with
        | none => rw [hfb] at hstep; cases hstep
        | some ps2 =>
          rw [hfb] at hstep
          dsimp only [optBind] at hstep
          injection hstep with hps'; subst hps'
          obtain ⟨h3a, h3b, h3c, h3d, h3e⟩ := evalFallbackPartial_guarded_sound hag hfb
          refine ⟨h3a.withExclMon _, h3b, h3c, by simpa using h3d, fun hgm => ?_, hrdy, ?_⟩
          · obtain ⟨hgm', hgp'⟩ := h3e hgm
            exact ⟨Arm64PartialFastState.guardedStaticMapped_withExclMon _ hgm', hgp'⟩
          · rw [Arm64PartialFastState.withExclMon_exclMon, fastExclMonNext_withExclMon]
      · have hrdy_f : fastExclMonReady inst ps.exclMon = false := Bool.eq_false_iff.mpr hrdy
        simp only [hrdy_f, Bool.not_false, ↓reduceIte] at hstep
        cases hstep

/-- Deterministic `Arm64.execInst` agreement for `evalNonSvcPartial`: whenever
    `evalNonSvcPartial ps inst = some ps'` under `ps.Agrees ρ s`, `Arm64.execInst inst s`
    reduces deterministically to `.det (Arm64.execInstPure inst s)`. -/
theorem evalNonSvcPartial_execInst_eq_det {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalNonSvcPartial ps inst = some ps') :
    Arm64.execInst inst s = .det (Arm64.execInstPure inst s) := by
  unfold evalNonSvcPartial at hstep
  cases h1 : evalHotAluPartial ps inst with
  | some ps1 => exact evalHotAluPartial_execInst_eq_det hag h1
  | none =>
    rw [h1] at hstep
    dsimp only [optOrElse] at hstep
    cases h2 : evalHotMemPartial ps inst with
    | some ps2 => exact evalHotMemPartial_execInst_eq_det hag h2
    | none =>
      rw [h2] at hstep
      dsimp only [optOrElse] at hstep
      by_cases hrdy : fastExclMonReady inst ps.exclMon = true
      · simp only [hrdy, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        cases hfb : evalFallbackPartial ps inst with
        | none => rw [hfb] at hstep; cases hstep
        | some ps2 => exact evalFallbackPartial_execInst_eq_det hag hfb
      · have hrdy_f : fastExclMonReady inst ps.exclMon = false := Bool.eq_false_iff.mpr hrdy
        simp only [hrdy_f, Bool.not_false, ↓reduceIte] at hstep
        cases hstep

/-- Guarded soundness of `evalNonSvcPartial`: preserves `Agrees`, `KeepsFrozen`, `inst ≠ SVC #0`,
    `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem evalNonSvcPartial_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalNonSvcPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
  obtain ⟨h1, h2, h3, h4, h5, _, _⟩ := evalNonSvcPartial_guarded_mon_sound hag hstep
  exact ⟨h1, h2, h3, h4, h5⟩

theorem evalNonSvcPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalNonSvcPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 := by
  obtain ⟨h1, h2, h3, _, _⟩ := evalNonSvcPartial_guarded_sound hag hstep
  exact ⟨h1, h2, h3⟩

theorem arm64ExclMonReady_of_fastExclMonReady {prog : Arm64.Program} {s : Arm64.State}
    {inst : Arm64.Instr} {psMon mon : Bool}
    (hfetch : prog.fetchState s = some inst)
    (hle : psMon = true → mon = true)
    (hready : fastExclMonReady inst psMon = true) :
    Arm64.Process.arm64ExclMonReady prog s mon := by
  unfold Arm64.Process.arm64ExclMonReady
  rw [hfetch]
  cases inst with
  | stxr _ _ _ _ _ => exact hle hready
  | stxp _ _ _ _ _ _ => exact hle hready
  | _ => trivial

theorem arm64ExclMonNext_of_fastExclMonNext {prog : Arm64.Program} {s s' : Arm64.State}
    {inst : Arm64.Instr} {ps' : Arm64PartialFastState} {psMon mon : Bool}
    (hfetch : prog.fetchState s = some inst)
    (hstatus : s'.status = ps'.fs.status)
    (hle : psMon = true → mon = true) :
    fastExclMonNext inst ps' psMon = true →
      Arm64.Process.arm64ExclMonNext prog s s' mon = true := by
  intro hnext
  unfold Arm64.Process.arm64ExclMonNext
  rw [hfetch]
  unfold fastExclMonNext at hnext
  cases inst with
  | ldxr _ _ _ _ =>
    dsimp only at hnext ⊢
    rw [hstatus]
    cases hst : ps'.fs.status <;> (simp_all [isRunningStatus]; try rfl)
  | ldxp _ _ _ _ _ =>
    dsimp only at hnext ⊢
    rw [hstatus]
    cases hst : ps'.fs.status <;> (simp_all [isRunningStatus]; try rfl)
  | stxr _ _ _ _ _ => cases hnext
  | stxp _ _ _ _ _ _ => cases hnext
  | barrier _ op2 =>
    dsimp only at hnext ⊢
    cases hop : (op2 == 2#3)
    · simp only [hop, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
      exact hle hnext
    · simp only [hop, ↓reduceIte] at hnext
      cases hnext
  | system isHvc imm =>
    dsimp only at hnext ⊢
    cases hsvc : (!isHvc && imm == 0#16)
    · simp only [hsvc, Bool.false_eq_true, ↓reduceIte] at hnext ⊢
      exact hle hnext
    · simp only [hsvc, ↓reduceIte] at hnext
      cases hnext
  | _ => exact hle hnext

theorem optBind_some {α β : Type} (a : α) (f : α → Option β) :
    optBind (some a) f = f a := rfl

/-- Equivalence between the hot-path-first tiered body (`evalHotAluPartial` → `evalHotMemPartial` →
    `SVC #0` / monitored `evalFallbackPartial`) and the `instIsSvc0`-factored form. -/
theorem stepPartialBody_eq (ps1 : Arm64PartialFastState) (inst : Arm64.Instr) :
    (optOrElse (evalHotAluPartial ps1 inst) fun _ =>
      optOrElse (evalHotMemPartial ps1 inst) fun _ =>
        if instIsSvc0 inst then
          optBind (fastExecSyscallPartial ps1) fun ps' => some (ps'.withExclMon false)
        else if !fastExclMonReady inst ps1.exclMon then none
        else
          optBind (evalFallbackPartial ps1 inst) fun ps' =>
            some (ps'.withExclMon (fastExclMonNext inst ps' ps1.exclMon))) =
    (if instIsSvc0 inst then
      optBind (fastExecSyscallPartial ps1) fun ps' => some (ps'.withExclMon false)
     else evalNonSvcPartial ps1 inst) := by
  by_cases hsvc : instIsSvc0 inst = true
  · have hinst := (instIsSvc0_eq_true_iff inst).mp hsvc
    subst hinst
    have h1 : evalHotAluPartial ps1 (.system false 0#16) = none := rfl
    have h2 : evalHotMemPartial ps1 (.system false 0#16) = none := rfl
    rw [h1, h2, hsvc]
    rfl
  · have hsvc_f : instIsSvc0 inst = false := Bool.eq_false_iff.mpr hsvc
    simp only [hsvc_f, Bool.false_eq_true, ↓reduceIte, evalNonSvcPartial]

/-- Strictly 1-step partial AArch64 dispatcher (without multi-step diamond fusion):
    - Returns `some ps` immediately if `ps.fs.status ≠ .Running`.
    - Fetches `(inst, ps1)` via `fastFetchDecode`.
    - Dispatches hot ALU (`evalHotAluPartial`) and hot memory (`evalHotMemPartial`) instructions
      directly with zero `instIsSvc0`, `fastExclMonReady`, `fastExclMonNext`, or `withExclMon`
      overhead (`CLREX` clears `exclMon` inline).
    - On the cold path, routes `SVC #0` to `fastExecSyscallPartial` (clearing `exclMon`) and all
      other fallback instructions through `fastExclMonReady` → `evalFallbackPartial` →
      `fastExclMonNext`.
    - Forces hot state fields to WHNF in $O(1)$ (`forceOptHot`) to prevent thunk buildup. -/
@[expose] def fastStep1PartialCore (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  if !isRunningStatus ps.fs.status then some ps
  else
    optBind (fastFetchDecode ps) fun pair =>
      let inst := pair.1
      let ps1 := pair.2
      forceOptHot
        (optOrElse (evalHotAluPartial ps1 inst) fun _ =>
          optOrElse (evalHotMemPartial ps1 inst) fun _ =>
            if instIsSvc0 inst then
              optBind (fastExecSyscallPartial ps1) fun ps' => some (ps'.withExclMon false)
            else if !fastExclMonReady inst ps1.exclMon then none
            else
              optBind (evalFallbackPartial ps1 inst) fun ps' =>
                some (ps'.withExclMon (fastExclMonNext inst ps' ps1.exclMon)))

/-- Unified single-step partial AArch64 dispatcher: runs `fastStep1PartialCore` and, only when
    single-step partial execution fails (`none`), falls back to `tryStepZeroSlackDiamond`,
    `tryStepMuslMemsetZvaDiamond`, and then the generic bounded read-only `cbz`/`cbnz`
    reconvergent-diamond fallback (`tryStepCbzDiamond`) with zero hot-path overhead. -/
@[expose] def fastStep1Partial (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  optOrElse (fastStep1PartialCore ps) fun _ =>
    forceOptHot
      (optOrElse (tryStepZeroSlackDiamond ps) fun _ =>
        optOrElse (tryStepMuslMemsetZvaDiamond ps) fun _ => tryStepCbzDiamond ps)

/-- Strictly 1-step constant-time `.varTime`-guarded partial dispatcher covering all 25 modeled
    syscalls: fails closed (`none`) if a non-`SVC #0` instruction fails `instIsNoVarTime`, if an
    `SVC #0` step fails `svcStepIsNoVarTime`, or if `STXR*`/`STXP*` runs without an armed monitor. -/
@[expose] def fastStep1PartialNoVarTimeCore (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  if !isRunningStatus ps.fs.status then some ps
  else
    optBind (fastFetchDecode ps) fun pair =>
      let inst := pair.1
      let ps1 := pair.2
      forceOptHot
        (if instIsSvc0 inst then
          if !(ps1.getGprTag .x8).isConc then none
          else
            let nr := ps1.fs.readReg64 .x8
            optBind (fastExecSyscallPartial ps1) fun ps' =>
              if svcStepIsNoVarTime nr ps'.fs.status then some (ps'.withExclMon false) else none
         else if instIsNoVarTime inst then evalNonSvcPartial ps1 inst
         else none)

/-- Constant-time `.varTime`-guarded partial dispatcher with zero-slack, `DCZID_EL0` memset
    ZVA/STP tail, and generic bounded `.varTime`-free read-only `cbz`/`cbnz` reconvergent diamond
    fallbacks (`tryStepZeroSlackDiamond`, `tryStepMuslMemsetZvaDiamond`, `tryStepCbzDiamondCt`). -/
@[expose] def fastStep1PartialNoVarTime (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  optOrElse (fastStep1PartialNoVarTimeCore ps) fun _ =>
    forceOptHot
      (optOrElse (tryStepZeroSlackDiamond ps) fun _ =>
        optOrElse (tryStepMuslMemsetZvaDiamond ps) fun _ => tryStepCbzDiamondCt ps)

/-- Syscall numbers whose 1-step `StepReachesTrace` `.varTime`-freedom is certified directly
    (`exit`, `exit_group`, `set_tid_address`, `getpid`, `gettid`). -/
@[expose, inline] def isDirectCtSvc (nr : BitVec 64) : Bool :=
  nr == Arm64.SYS_EXIT || nr == Arm64.SYS_EXIT_GROUP ||
    nr == Arm64.SYS_SET_TID_ADDRESS || nr == Arm64.SYS_GETPID || nr == Arm64.SYS_GETTID

/-- Strictly 1-step zero-allocation constant-time (`StepReachesTrace`) partial dispatcher:
    certifies `(AsmCore.ctTrace? tr).isSome = true` along every step for all `.varTime`-free
    non-`SVC #0` instructions (`instIsNoVarTime`) and direct `.varTime`-free syscalls
    (`exit`, `exit_group`, `set_tid_address`, `getpid`, `gettid`), tracking `exclMon`. -/
@[expose] def fastStep1PartialCtCore (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  if !isRunningStatus ps.fs.status then some ps
  else
    optBind (fastFetchDecode ps) fun pair =>
      let inst := pair.1
      let ps1 := pair.2
      forceOptHot
        (if instIsSvc0 inst then
          if !(ps1.getGprTag .x8).isConc then none
          else
            let nr := ps1.fs.readReg64 .x8
            if isDirectCtSvc nr then
              optBind (fastExecSyscallPartial ps1) fun ps' =>
                if svcStepIsNoVarTime nr ps'.fs.status then some (ps'.withExclMon false) else none
            else none
         else if instIsNoVarTime inst then evalNonSvcPartial ps1 inst
         else none)

/-- Zero-allocation constant-time (`StepReachesTrace`) partial dispatcher with zero-slack,
    `DCZID_EL0` memset ZVA/STP tail, and generic bounded `.varTime`-free read-only `cbz`/`cbnz`
    reconvergent diamond fallbacks (`tryStepZeroSlackDiamond`, `tryStepMuslMemsetZvaDiamond`,
    `tryStepCbzDiamondCt`). -/
@[expose] def fastStep1PartialCt (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  optOrElse (fastStep1PartialCtCore ps) fun _ =>
    forceOptHot
      (optOrElse (tryStepZeroSlackDiamond ps) fun _ =>
        optOrElse (tryStepMuslMemsetZvaDiamond ps) fun _ => tryStepCbzDiamondCt ps)

private theorem isRunningStatus_eq_true_iff (st : AsmCore.ExecStatus) :
    isRunningStatus st = true ↔ st = .Running := by
  cases st <;> simp [isRunningStatus]

private theorem step_det_of_non_svc {prog : Arm64.Program} {s s' : Arm64.State} {inst : Arm64.Instr}
    (hfetch : prog.fetchState s = some inst)
    (hne : inst ≠ .system false 0#16)
    (hdet : Arm64.execInst inst s = .det (Arm64.execInstPure inst s))
    (hstep : Arm64.Step prog s s') :
    s' = Arm64.execInstPure inst s := by
  cases hstep with
  | exec _ hfetch' _ hexec =>
    rw [hfetch] at hfetch'
    injection hfetch' with hi
    subst hi
    rw [hdet] at hexec
    exact hexec
  | exec_svc _ hfetch' _ _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hi
    exact absurd hi hne
  | exec_svc_movprfx _ hfetch' _ =>
    rw [hfetch] at hfetch'
    injection hfetch' with hi
    exact absurd hi hne
  | halt_unmapped _ hfetch' =>
    rw [hfetch] at hfetch'
    cases hfetch'

/-- Exact single-step monitored guarded soundness of `fastStep1PartialCore` on a `.Running` state:
    certifies `arm64ExclMonReady`, progress (`∃ s', Step`), and universal 1-step post-state
    agreement (`exclMon` bound, `Agrees`, `KeepsFrozen`, `guardedStatic`, `GuardedStaticMapped`,
    and `GuardedPreserved`). -/
theorem fastStep1PartialCore_step_guarded_mon_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hrun_ps : ps.fs.status = .Running)
    (hstep : fastStep1PartialCore ps = some ps') :
    s.status = .Running ∧
    Arm64.Process.arm64ExclMonReady Arm64.Program.pureMem s mon ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      (ps'.exclMon = true → Arm64.Process.arm64ExclMonNext Arm64.Program.pureMem s s' mon = true) ∧
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) := by
  unfold fastStep1PartialCore at hstep
  have hrun_b : isRunningStatus ps.fs.status = true :=
    (isRunningStatus_eq_true_iff _).mpr hrun_ps
  simp only [hrun_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hfd : fastFetchDecode ps with
  | none => rw [hfd] at hstep; cases hstep
  | some pair =>
    rcases pair with ⟨inst, ps1⟩
    rw [hfd, optBind_some] at hstep
    dsimp only at hstep
    obtain ⟨hfetch, hag1⟩ := fastFetchDecode_sound hag hfd
    obtain ⟨hgs1, hfm1⟩ := fastFetchDecode_guarded hfd
    have hexcl1 : ps1.exclMon = ps.exclMon := fastFetchDecode_exclMon hfd
    rw [forceOptHot_eq, stepPartialBody_eq] at hstep
    by_cases hsvc : instIsSvc0 inst = true
    · simp only [hsvc, ↓reduceIte] at hstep
      have hinst_svc : inst = .system false 0#16 := (instIsSvc0_eq_true_iff inst).mp hsvc
      subst hinst_svc
      have hmon_rdy : Arm64.Process.arm64ExclMonReady Arm64.Program.pureMem s mon := by
        unfold Arm64.Process.arm64ExclMonReady
        rw [hag.fetchState_eq_fetchMem Arm64.Program.pureMem, hfetch]; trivial
      cases hinner : fastExecSyscallPartial ps1 with
      | none => rw [hinner] at hstep; cases hstep
      | some ps2 =>
        rw [hinner] at hstep
        simp only [optBind, Option.some.injEq] at hstep
        subst hstep
        obtain ⟨hrun, hprog, hnext⟩ := fastExecSyscallPartial_guarded_step_sound hag1 hfetch hinner
        refine ⟨hrun, hmon_rdy, hprog, fun s' hs' => ?_⟩
        obtain ⟨ρ', hag', hkf, hgs', hg'⟩ := hnext s' hs'
        refine ⟨?_, ρ', hag'.withExclMon false, hkf, by simpa using hgs'.trans hgs1, fun hgm => ?_⟩
        · rw [Arm64PartialFastState.withExclMon_exclMon]
          intro h; cases h
        · obtain ⟨hgm', hgp'⟩ := hg' (guardedStaticMapped_of_eq hgs1 hfm1 hgm)
          exact ⟨Arm64PartialFastState.guardedStaticMapped_withExclMon false hgm', by rw [← hgs1]; exact hgp'⟩
    · simp only [hsvc, Bool.false_eq_true, ↓reduceIte] at hstep
      obtain ⟨hag', hkf, hne, hgs', hg', hrdy, hexcl'⟩ :=
        evalNonSvcPartial_guarded_mon_sound hag1 hstep
      have hfetchS : Arm64.Program.pureMem.fetchState s = some inst :=
        (hag.fetchState_eq_fetchMem Arm64.Program.pureMem).trans hfetch
      have hmon_rdy : Arm64.Process.arm64ExclMonReady Arm64.Program.pureMem s mon :=
        arm64ExclMonReady_of_fastExclMonReady hfetchS (by rw [hexcl1]; exact hle) hrdy
      have hdet : Arm64.execInst inst s = .det (Arm64.execInstPure inst s) :=
        evalNonSvcPartial_execInst_eq_det hag1 hstep
      have hrun : s.status = .Running := hag.status.trans hrun_ps
      refine ⟨hrun, hmon_rdy, ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetchS hne (by rw [hdet]; rfl)⟩, fun s' hs' => ?_⟩
      rw [step_det_of_non_svc hfetchS hne hdet hs']
      refine ⟨?_, ρ, hag', hkf, hgs'.trans hgs1, fun hgm => ?_⟩
      · rw [hexcl']
        exact arm64ExclMonNext_of_fastExclMonNext hfetchS hag'.status (by rw [hexcl1]; exact hle)
      · obtain ⟨hgm', hgp'⟩ := hg' (guardedStaticMapped_of_eq hgs1 hfm1 hgm)
        exact ⟨hgm', by rw [← hgs1]; exact hgp'⟩

/-- Exact single-step guarded soundness of `fastStep1PartialCore` on a `.Running` state: certifies
    both progress (`∃ s', Step`) and universal 1-step post-state agreement (`Agrees`, `KeepsFrozen`,
    `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved`). -/
theorem fastStep1PartialCore_step_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun_ps : ps.fs.status = .Running)
    (hstep : fastStep1PartialCore ps = some ps') :
    s.status = .Running ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) := by
  obtain ⟨hrun, _, hprog, hnext⟩ :=
    fastStep1PartialCore_step_guarded_mon_sound (mon := true) hag (fun _ => rfl) hrun_ps hstep
  exact ⟨hrun, hprog, fun s' hs' => (hnext s' hs').2⟩

/-- Exact single-step soundness of `fastStep1PartialCore` on a `.Running` state. -/
theorem fastStep1PartialCore_step_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun_ps : ps.fs.status = .Running)
    (hstep : fastStep1PartialCore ps = some ps') :
    s.status = .Running ∧
    (∃ s', Arm64.Step Arm64.Program.pureMem s s') ∧
    (∀ s', Arm64.Step Arm64.Program.pureMem s s' →
      ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) := by
  obtain ⟨hrun, hprog, hnext⟩ := fastStep1PartialCore_step_guarded_sound hag hrun_ps hstep
  exact ⟨hrun, hprog, fun s' hs' =>
    let ⟨ρ', hag', hkf, _, _⟩ := hnext s' hs'
    ⟨ρ', hag', hkf⟩⟩

/-- Monitored guarded soundness of `fastStep1PartialCore` against
    `Arm64.Process.MonStepReachesTrace`. -/
theorem fastStep1PartialCore_guarded_mon_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hstep : fastStep1PartialCore ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem))
      mon s tr := by
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · have hrun_ps : ps.fs.status = .Running := (isRunningStatus_eq_true_iff _).mp hrun_b
    obtain ⟨hrun, hrdy, hprog, hnext⟩ :=
      fastStep1PartialCore_step_guarded_mon_sound hag hle hrun_ps hstep
    exact Arm64.Process.MonStepReachesTrace.step hrun hrdy hprog
      fun s' hs' => Arm64.Process.MonStepReachesTrace.here (hnext s' hs')
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    unfold fastStep1PartialCore at hstep
    simp only [hrun_f, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    exact Arm64.Process.MonStepReachesTrace.here
      ⟨hle, ρ, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩

/-- Guarded soundness of `fastStep1PartialCore` against `Arm64.StepReaches`. -/
theorem fastStep1PartialCore_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1PartialCore ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_monStepReachesTrace (fun _ _ _ h => h.2)
    (fastStep1PartialCore_guarded_mon_sound (mon := true) (tr := []) hag (fun _ => rfl) hstep)

private theorem running_of_fastStep1PartialCore_none {ps : Arm64PartialFastState}
    (h : fastStep1PartialCore ps = none) : ps.fs.status = .Running := by
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · exact (isRunningStatus_eq_true_iff _).mp hrun_b
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    unfold fastStep1PartialCore at h
    simp only [hrun_f, Bool.not_false, ↓reduceIte] at h
    cases h

private theorem running_of_fastStep1PartialNoVarTimeCore_none {ps : Arm64PartialFastState}
    (h : fastStep1PartialNoVarTimeCore ps = none) : ps.fs.status = .Running := by
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · exact (isRunningStatus_eq_true_iff _).mp hrun_b
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    unfold fastStep1PartialNoVarTimeCore at h
    simp only [hrun_f, Bool.not_false, ↓reduceIte] at h
    cases h

private theorem running_of_fastStep1PartialCtCore_none {ps : Arm64PartialFastState}
    (h : fastStep1PartialCtCore ps = none) : ps.fs.status = .Running := by
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · exact (isRunningStatus_eq_true_iff _).mp hrun_b
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    unfold fastStep1PartialCtCore at h
    simp only [hrun_f, Bool.not_false, ↓reduceIte] at h
    cases h

/-- Re-index a trace-independent `MonStepReachesTrace` derivation to any starting trace prefix. -/
theorem monStepReachesTrace_of_ignore_trace {prog : Arm64.Program}
    {done : Bool → Arm64.State → Prop} {mon : Bool} {s : Arm64.State}
    {tr0 tr1 : List Arm64.Effect}
    (h : Arm64.Process.MonStepReachesTrace prog (fun m sf _ => done m sf) mon s tr0) :
    Arm64.Process.MonStepReachesTrace prog (fun m sf _ => done m sf) mon s tr1 := by
  induction h generalizing tr1 with
  | here hd => exact .here hd
  | step hrun hready hprog _ ih => exact .step hrun hready hprog fun s' hs' => ih s' hs'

/-- Monitored guarded soundness of `fastStep1Partial` against
    `Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem`, covering `fastStep1PartialCore`,
    `tryStepZeroSlackDiamond`, and `tryStepCbzDiamond`. -/
theorem fastStep1Partial_guarded_mon_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hstep : fastStep1Partial ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem))
      mon s tr := by
  unfold fastStep1Partial at hstep
  cases hcore : fastStep1PartialCore ps with
  | some ps1 =>
    rw [hcore] at hstep
    injection hstep with hps'; subst hps'
    exact fastStep1PartialCore_guarded_mon_sound hag hle hcore
  | none =>
    rw [hcore] at hstep
    simp only [optOrElse, forceOptHot_eq] at hstep
    cases hzs : tryStepZeroSlackDiamond ps with
    | some ps1 =>
      rw [hzs] at hstep
      injection hstep with hps'; subst hps'
      have hrun : s.status = .Running :=
        hag.status.trans (running_of_fastStep1PartialCore_none hcore)
      exact monStepReachesTrace_of_ignore_trace (tr0 := [])
        (monStepReachesTrace_mono
          (fun mon' _ _ ⟨hmon', hexcl', ρ', hag', hkf, hgs, hg, _⟩ =>
            ⟨fun h => hmon' ▸ hle (hexcl' ▸ h), ρ', hag', hkf, hgs, hg⟩)
          (tryStepZeroSlackDiamond_guarded_mon_sound_ct (mon := mon) (tr := []) hag hrun rfl hzs))
    | none =>
      rw [hzs] at hstep
      cases hmz : tryStepMuslMemsetZvaDiamond ps with
      | some ps1 =>
        rw [hmz] at hstep
        injection hstep with hps'; subst hps'
        have hrun : s.status = .Running :=
          hag.status.trans (running_of_fastStep1PartialCore_none hcore)
        exact monStepReachesTrace_of_ignore_trace (tr0 := [])
          (monStepReachesTrace_mono
            (fun mon' _ _ ⟨hmon', hexcl', ρ', hag', hkf, hgs, hg, _⟩ =>
              ⟨fun h => hmon' ▸ hle (hexcl' ▸ h), ρ', hag', hkf, hgs, hg⟩)
            (tryStepMuslMemsetZvaDiamond_guarded_mon_sound_ct (mon := mon) (tr := []) hag hrun rfl hmz))
      | none =>
        rw [hmz] at hstep
        exact monStepReachesTrace_mono
          (fun mon' _ _ ⟨hmon', hexcl', ρ', hag', hkf, hgs, hg⟩ =>
            ⟨fun h => hmon' ▸ hle (hexcl' ▸ h), ρ', hag', hkf, hgs, hg⟩)
          (tryStepCbzDiamond_guarded_mon_sound (mon := mon) hag hstep)

/-- Monitored soundness of `fastStep1Partial` against
    `Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem`. -/
theorem fastStep1Partial_mon_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hstep : fastStep1Partial ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem)
      mon s tr :=
  monStepReachesTrace_mono
    (fun _ _ _ ⟨hle', ρ', hag', hkf, _, _⟩ => ⟨hle', ρ', hag', hkf⟩)
    (fastStep1Partial_guarded_mon_sound hag hle hstep)

/-- Guarded soundness of `fastStep1Partial` against `Arm64.StepReaches Arm64.Program.pureMem`,
    covering `fastStep1PartialCore`, `tryStepZeroSlackDiamond`, and `tryStepCbzDiamond` while
    preserving `Agrees`, `KeepsFrozen`, `guardedStatic`, `GuardedStaticMapped`, and
    `GuardedPreserved`. -/
theorem fastStep1Partial_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1Partial ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_monStepReachesTrace (fun _ _ _ h => h.2)
    (fastStep1Partial_guarded_mon_sound (mon := true) (tr := []) hag (fun _ => rfl) hstep)

/-- Soundness of `fastStep1Partial` against `Arm64.StepReaches Arm64.Program.pureMem`, preserving
    `Agrees` (under an updated relocation map `ρ'`) and `s.mem.KeepsFrozen`. -/
theorem fastStep1Partial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1Partial ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastStep1Partial_guarded_sound hag hstep)

/-- Every successful `fastStep1PartialNoVarTimeCore` step is also a valid `fastStep1PartialCore`
    step. -/
theorem fastStep1PartialCore_of_noVarTimeCore {ps ps' : Arm64PartialFastState}
    (h : fastStep1PartialNoVarTimeCore ps = some ps') :
    fastStep1PartialCore ps = some ps' := by
  unfold fastStep1PartialNoVarTimeCore at h
  unfold fastStep1PartialCore
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · simp only [hrun_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases hfd : fastFetchDecode ps with
    | none => rw [hfd] at h; cases h
    | some pair =>
      rcases pair with ⟨inst, ps1⟩
      rw [hfd, optBind_some] at h
      rw [optBind_some]
      dsimp only at h ⊢
      rw [forceOptHot_eq] at h ⊢
      rw [stepPartialBody_eq]
      by_cases hsvc : instIsSvc0 inst = true
      · simp only [hsvc, ↓reduceIte] at h ⊢
        by_cases ht8 : (!(ps1.getGprTag .x8).isConc) = true
        · simp only [ht8, ↓reduceIte] at h; cases h
        · simp only [ht8, Bool.false_eq_true, ↓reduceIte] at h
          cases hsy : fastExecSyscallPartial ps1 with
          | none => rw [hsy] at h; cases h
          | some ps2 =>
            rw [hsy] at h
            dsimp only [optBind] at h ⊢
            by_cases hct : svcStepIsNoVarTime (ps1.fs.readReg64 .x8) ps2.fs.status = true
            · simp only [hct, ↓reduceIte, Option.some.injEq] at h
              subst h; rfl
            · simp only [hct, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [hsvc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        by_cases hnvt : instIsNoVarTime inst = true
        · simp only [hnvt, ↓reduceIte] at h
          exact h
        · simp only [hnvt, Bool.false_eq_true, ↓reduceIte] at h; cases h
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    simp only [hrun_f, Bool.not_false, ↓reduceIte] at h ⊢
    exact h

/-- Guarded soundness of `fastStep1PartialNoVarTime` against `Arm64.StepReaches`. -/
theorem fastStep1PartialNoVarTime_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1PartialNoVarTime ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s := by
  unfold fastStep1PartialNoVarTime at hstep
  cases hcore : fastStep1PartialNoVarTimeCore ps with
  | some ps1 =>
    rw [hcore] at hstep
    injection hstep with hps'; subst hps'
    exact fastStep1PartialCore_guarded_sound hag (fastStep1PartialCore_of_noVarTimeCore hcore)
  | none =>
    rw [hcore] at hstep
    simp only [optOrElse, forceOptHot_eq] at hstep
    cases hzs : tryStepZeroSlackDiamond ps with
    | some ps1 =>
      rw [hzs] at hstep
      injection hstep with hps'; subst hps'
      have hrun : s.status = .Running :=
        hag.status.trans (running_of_fastStep1PartialNoVarTimeCore_none hcore)
      exact tryStepZeroSlackDiamond_guarded_sound hag hrun hzs
    | none =>
      rw [hzs] at hstep
      cases hmz : tryStepMuslMemsetZvaDiamond ps with
      | some ps1 =>
        rw [hmz] at hstep
        injection hstep with hps'; subst hps'
        have hrun : s.status = .Running :=
          hag.status.trans (running_of_fastStep1PartialNoVarTimeCore_none hcore)
        exact tryStepMuslMemsetZvaDiamond_guarded_sound hag hrun hmz
      | none =>
        rw [hmz] at hstep
        exact tryStepCbzDiamondCt_guarded_sound_reaches hag hstep

/-- Soundness of `fastStep1PartialNoVarTime` against `Arm64.StepReaches`. -/
theorem fastStep1PartialNoVarTime_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hstep : fastStep1PartialNoVarTime ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastStep1PartialNoVarTime_guarded_sound hag hstep)

/-! ### `StepReachesTrace` Helpers & Soundness of `fastStep1PartialCt` -/

/-- Weaken the postcondition of `Arm64.StepReachesTrace`. -/
theorem stepReachesTrace_mono {prog : Arm64.Program} {Q₁ Q₂ : Arm64.State → List Arm64.Effect → Prop}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (himp : ∀ sf tr', Q₁ sf tr' → Q₂ sf tr')
    (hr : Arm64.StepReachesTrace prog Q₁ s tr) :
    Arm64.StepReachesTrace prog Q₂ s tr := by
  induction hr with
  | here h => exact .here (himp _ _ h)
  | step hrun hprog _ ih => exact .step hrun hprog ih

/-- Sequential composition (`bind`) for `Arm64.StepReachesTrace`. -/
theorem stepReachesTrace_bind {prog : Arm64.Program} {Q₁ Q₂ : Arm64.State → List Arm64.Effect → Prop}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (h1 : Arm64.StepReachesTrace prog Q₁ s tr)
    (h2 : ∀ sf tr', Q₁ sf tr' → Arm64.StepReachesTrace prog Q₂ sf tr') :
    Arm64.StepReachesTrace prog Q₂ s tr := by
  induction h1 with
  | here h => exact h2 _ _ h
  | step hrun hprog _ ih => exact .step hrun hprog ih

private theorem ctTrace?_append_isSome {tr1 tr2 : List Arm64.Effect}
    (h1 : (AsmCore.ctTrace? tr1).isSome = true)
    (h2 : (AsmCore.ctTrace? tr2).isSome = true) :
    (AsmCore.ctTrace? (tr1 ++ tr2)).isSome = true := by
  rw [← appendCtTrace?_eq]
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h1
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h2
  rw [ha, hb]
  rfl

private theorem standard_dispatch_of_find_local {s s' : Arm64.State} {nr : BitVec 64}
    {h : Arm64.Syscall.SyscallRel}
    (hx8 : s.readReg64 .x8 = nr)
    (hfind : Arm64.Syscall.standardTable.find? (·.1 == nr) = some (nr, h)) :
    Arm64.Syscall.standard s s' ↔ h s s' := by
  dsimp only [Arm64.Syscall.standard, Arm64.Syscall.dispatch]
  rw [hx8, hfind]

private theorem standard_dispatch_exit_local {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_EXIT) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execExit s :=
  standard_dispatch_of_find_local h rfl

private theorem standard_dispatch_exit_group_local {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_EXIT_GROUP) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execExit s :=
  standard_dispatch_of_find_local h rfl

private theorem standard_dispatch_set_tid_address_local {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_SET_TID_ADDRESS) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execSetTidAddress s :=
  standard_dispatch_of_find_local h rfl

private theorem standard_dispatch_getpid_local {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_GETPID) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execGetpid s :=
  standard_dispatch_of_find_local h rfl

private theorem standard_dispatch_gettid_local {s s' : Arm64.State}
    (h : s.readReg64 .x8 = Arm64.SYS_GETTID) :
    Arm64.Syscall.standard s s' ↔ s' = Arm64.execGetpid s :=
  standard_dispatch_of_find_local h rfl

private theorem wrapSvcState_eq_clearExclMon_of_keepsFrozen {s sRaw : Arm64.State}
    (hkf : s.mem.KeepsFrozen sRaw.mem) (htp : sRaw.tpidrEl0 = s.tpidrEl0)
    (hcpu : sRaw.cpu = s.cpu)
    (hicache : ∀ a, sRaw.icache a = .synced) :
    Arm64.wrapSvcState s sRaw = sRaw.clearExclMon := by
  unfold Arm64.wrapSvcState Arm64.CpuState.clearExclMon
  rcases sRaw with ⟨regs, vregs, sp, pc, pstate, mem, tpidrEl0, fpsr, fpcr, tbi0, dit, exclFails, exclMon, cpu, sve, icache, status, os⟩
  dsimp only at hkf htp hcpu hicache ⊢
  subst htp; subst hcpu
  congr 1
  · apply AsmCore.Mem.ext
    funext a
    change (if (s.mem.perm a).frozen then s.mem.cells a else mem.cells a) = mem.cells a
    by_cases hf : (s.mem.perm a).frozen = true
    · simp only [hf, ↓reduceIte]
      have ⟨hr, hp, hv⟩ := hkf a hf
      unfold AsmCore.Mem.read8 at hr
      unfold AsmCore.Mem.perm at hp
      unfold AsmCore.Mem.vmMeta at hv
      cases hc1 : s.mem.cells a with
      | none =>
        unfold AsmCore.Mem.perm at hf; rw [hc1] at hf; cases hf
      | some c1 =>
        rcases c1 with ⟨pv1, b1⟩
        cases pv1 with
        | none =>
          unfold AsmCore.Mem.perm at hf; rw [hc1] at hf; cases hf
        | some pv1' =>
          rcases pv1' with ⟨p1, v1⟩
          cases hc2 : mem.cells a with
          | none =>
            rw [hc1, hc2] at hp; cases hp
          | some c2 =>
            rcases c2 with ⟨pv2, b2⟩
            cases pv2 with
            | none => rw [hc1, hc2] at hp; cases hp
            | some pv2' =>
              rcases pv2' with ⟨p2, v2⟩
              rw [hc1, hc2] at hr hp hv
              simp only [Option.some.injEq] at hp hv
              dsimp only at hr
              subst hp hr hv
              rfl
    · simp only [hf, Bool.false_eq_true, ↓reduceIte]
  · funext a
    split <;> simp [hicache a]

private theorem evalSvcRel_det_monStepReachesTrace_guarded {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {mon : Bool} {s sRaw : Arm64.State} {tr : List Arm64.Effect}
    (hrun : s.status = .Running)
    (hfetch : Arm64.Program.pureMem.fetchState s = some (.system false 0#16))
    (hmp : s.sve.pendingMovprfx = none)
    (hdisp : ∀ s', Arm64.Syscall.standard s s' ↔ s' = sRaw)
    (hag' : ps'.Agrees ρ sRaw)
    (hkf : s.mem.KeepsFrozen sRaw.mem)
    (htp : sRaw.tpidrEl0 = s.tpidrEl0)
    (hcpu : sRaw.cpu = s.cpu)
    (hgs : ps'.guardedStatic = ps.guardedStatic)
    (hfm : ps'.fs.mem = ps.fs.mem)
    (hmem : sRaw.mem = s.mem)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hct_svc : svcStepIsNoVarTime (s.readReg64 .x8) sRaw.status = true) :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => ((ps'.clearExclMonState.withExclMon false).exclMon = true → mon' = true) ∧
        ∃ ρ', (ps'.clearExclMonState.withExclMon false).Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          (ps'.clearExclMonState.withExclMon false).guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped (ps'.clearExclMonState.withExclMon false) ∧
            GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  have hwrap : Arm64.wrapSvcState s sRaw = sRaw.clearExclMon :=
    wrapSvcState_eq_clearExclMon_of_keepsFrozen hkf htp hcpu hag'.icacheSynced
  have hrdy : Arm64.Process.arm64ExclMonReady Arm64.Program.pureMem s mon := by
    simp [Arm64.Process.arm64ExclMonReady, hfetch]
  refine Arm64.Process.MonStepReachesTrace.step hrun hrdy
    ⟨{ sRaw.clearExclMon with sve := s.sve }, Arm64.Step.exec_svc hrun hfetch hmp
      ⟨sRaw, s.sve, (hdisp sRaw).mpr rfl, rfl, hmp, by rw [hwrap]⟩⟩
    fun s' hs' => ?_
  obtain ⟨sR, sve', hst, _, hmp', rfl⟩ : Arm64.evalSvcRel Arm64.Program.pureMem.svc s s' := by
    cases hs' with
    | exec _ hf hne _ => rw [hfetch] at hf; injection hf with hi; exact absurd hi.symm hne
    | exec_svc _ _ _ hsvc => exact hsvc
    | exec_svc_movprfx _ _ hmpBad => rw [hmp] at hmpBad; cases hmpBad
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  have hsR_eq : sR = sRaw := (hdisp sR).mp hst
  rw [hsR_eq, hwrap]
  have hct_step :
      (AsmCore.ctTrace? (Arm64.stepEffects Arm64.Program.pureMem s { sRaw.clearExclMon with sve := sve' })).isSome = true :=
    ctTrace?_stepEffects_of_svcStepIsNoVarTime Arm64.Program.pureMem s { sRaw.clearExclMon with sve := sve' } hfetch hct_svc
  exact Arm64.Process.MonStepReachesTrace.here
    ⟨fun h => by simp at h, ρ, (hag'.clearExclMonState.setSve sve' hmp').withExclMon false, hkf, by simpa using hgs,
      fun hgm => ⟨Arm64PartialFastState.guardedStaticMapped_withExclMon false
        (guardedStaticMapped_of_eq hgs hfm hgm), GuardedPreserved.of_eq hmem⟩,
      ctTrace?_append_isSome hct_tr hct_step⟩

/-- Monitored guarded soundness of `fastStep1PartialCtCore` against
    `Arm64.Process.MonStepReachesTrace`. -/
theorem fastStep1PartialCtCore_guarded_mon_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : fastStep1PartialCtCore ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  unfold fastStep1PartialCtCore at hstep
  by_cases hrun_b : isRunningStatus ps.fs.status = true
  · simp only [hrun_b, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
    cases hfd : fastFetchDecode ps with
    | none => rw [hfd] at hstep; cases hstep
    | some pair =>
      rcases pair with ⟨inst, ps1⟩
      rw [hfd] at hstep
      simp only [optBind] at hstep
      obtain ⟨hfetch, hag1⟩ := fastFetchDecode_sound hag hfd
      obtain ⟨hgs1, hfm1⟩ := fastFetchDecode_guarded hfd
      have hexcl1 : ps1.exclMon = ps.exclMon := fastFetchDecode_exclMon hfd
      have hrun : s.status = .Running :=
        hag.status.trans ((isRunningStatus_eq_true_iff _).mp hrun_b)
      rw [forceOptHot_eq] at hstep
      have hfetchS : Arm64.Program.pureMem.fetchState s = some inst :=
        (hag.fetchState_eq_fetchMem Arm64.Program.pureMem).trans hfetch
      by_cases hsvc : instIsSvc0 inst = true
      · simp only [hsvc, ↓reduceIte] at hstep
        have hinst_svc : inst = .system false 0#16 := (instIsSvc0_eq_true_iff inst).mp hsvc
        subst hinst_svc
        by_cases ht8 : (!(ps1.getGprTag .x8).isConc) = true
        · simp only [ht8, ↓reduceIte] at hstep; cases hstep
        · simp only [ht8, Bool.false_eq_true, ↓reduceIte] at hstep
          have ht8_eq : ps1.getGprTag .x8 = .conc := by
            cases h : ps1.getGprTag .x8 with
            | conc => rfl
            | _ => simp [h, RegTag.isConc] at ht8
          have hx8 : s.readReg64 .x8 = ps1.fs.readReg64 .x8 := by
            have h8 := hag1.readReg64_agrees .x8; rwa [ht8_eq] at h8
          by_cases hdir : isDirectCtSvc (ps1.fs.readReg64 .x8) = true
          · simp only [hdir, ↓reduceIte] at hstep
            cases hsy : fastExecSyscallPartial ps1 with
            | none => rw [hsy] at hstep; cases hstep
            | some ps2 =>
              rw [hsy] at hstep
              dsimp only [optBind] at hstep
              by_cases hct : svcStepIsNoVarTime (ps1.fs.readReg64 .x8) ps2.fs.status = true
              · simp only [hct, ↓reduceIte, Option.some.injEq] at hstep
                subst hstep
                unfold isDirectCtSvc at hdir
                simp only [Bool.or_eq_true, beq_iff_eq] at hdir
                have hrun1 : isRunningStatus ps1.fs.status = true := by
                  rw [isRunningStatus_eq_true_iff]; exact hag1.status.symm.trans hrun
                have hpre_f : (!isRunningStatus ps1.fs.status || !(ps1.getGprTag .x8).isConc) = false := by
                  simp [hrun1, ht8_eq, RegTag.isConc]
                unfold fastExecSyscallPartial at hsy
                rcases Option.map_eq_some_iff.mp hsy with ⟨ps2Core, hsyCore, rfl⟩
                rcases hdir with (((hex | hexg) | htid_addr) | hpid) | htid
                · -- SYS_EXIT
                  unfold fastExecSyscallPartialCore at hsyCore
                  simp only [hpre_f, Bool.false_eq_true, ↓reduceIte, hex] at hsyCore
                  simp only [Arm64.SYS_EXIT, Arm64.SYS_READ, Arm64.SYS_WRITE, Arm64.SYS_WRITEV,
                    Arm64.SYS_MMAP, Arm64.SYS_MUNMAP, Arm64.SYS_BRK, Arm64.SYS_MPROTECT,
                    Arm64.SYS_MADVISE, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE, Arm64.SYS_LSEEK,
                    Arm64.SYS_FSTAT, Arm64.SYS_IOCTL, Arm64.SYS_FCNTL, Arm64.SYS_SET_TID_ADDRESS,
                    Arm64.SYS_GETPID, Arm64.SYS_GETTID, beq_self_eq_true, Bool.true_or, ↓reduceIte] at hsyCore
                  change (if (ps1.getGprTag .x0).isConc then
                    some (ps1.setStatus (.Exited (ps1.fs.readReg64 .x0 &&& 0xff#64))) else none) = some ps2Core at hsyCore
                  by_cases ht0 : (ps1.getGprTag .x0).isConc = true
                  · simp only [ht0, ↓reduceIte, Option.some.injEq] at hsyCore
                    subst hsyCore
                    have ht0_eq : ps1.getGprTag .x0 = .conc := by
                      cases h : ps1.getGprTag .x0 with
                      | conc => rfl
                      | _ => simp [h, RegTag.isConc] at ht0
                    have hx0 : s.readReg64 .x0 = ps1.fs.readReg64 .x0 := by
                      have h0 := hag1.readReg64_agrees .x0; rwa [ht0_eq] at h0
                    have hexec : Arm64.execExit s = s.setStatus (.Exited (ps1.fs.readReg64 .x0 &&& 0xff#64)) := by
                      unfold Arm64.execExit AsmCore.execExit Arm64.arm64Args; dsimp only; rw [hx0]; rfl
                    exact evalSvcRel_det_monStepReachesTrace_guarded hrun hfetchS hag.pendingMovprfx
                      (fun _ => standard_dispatch_exit_local (hx8.trans hex))
                      (by rw [hexec]; exact Arm64PartialFastState.setStatus_agrees hag1 _)
                      (by rw [hexec]; exact keepsFrozen_refl s.mem)
                      (by rw [hexec]; rfl) (by rw [hexec]; rfl)
                      hgs1 (by simp [Arm64PartialFastState.setStatus, Arm64FastState.withStatus,
                        forceExecStatus_eq, hfm1])
                      (by rw [hexec]; rfl)
                      hct_tr (by rw [hx8, hexec]; exact hct)
                  · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hsyCore; cases hsyCore
                · -- SYS_EXIT_GROUP
                  unfold fastExecSyscallPartialCore at hsyCore
                  simp only [hpre_f, Bool.false_eq_true, ↓reduceIte, hexg] at hsyCore
                  simp only [Arm64.SYS_EXIT_GROUP, Arm64.SYS_EXIT, Arm64.SYS_READ, Arm64.SYS_WRITE,
                    Arm64.SYS_WRITEV, Arm64.SYS_MMAP, Arm64.SYS_MUNMAP, Arm64.SYS_BRK,
                    Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
                    Arm64.SYS_LSEEK, Arm64.SYS_FSTAT, Arm64.SYS_IOCTL, Arm64.SYS_FCNTL,
                    Arm64.SYS_SET_TID_ADDRESS, Arm64.SYS_GETPID, Arm64.SYS_GETTID,
                    beq_self_eq_true, Bool.or_true, ↓reduceIte] at hsyCore
                  change (if (ps1.getGprTag .x0).isConc then
                    some (ps1.setStatus (.Exited (ps1.fs.readReg64 .x0 &&& 0xff#64))) else none) = some ps2Core at hsyCore
                  by_cases ht0 : (ps1.getGprTag .x0).isConc = true
                  · simp only [ht0, ↓reduceIte, Option.some.injEq] at hsyCore
                    subst hsyCore
                    have ht0_eq : ps1.getGprTag .x0 = .conc := by
                      cases h : ps1.getGprTag .x0 with
                      | conc => rfl
                      | _ => simp [h, RegTag.isConc] at ht0
                    have hx0 : s.readReg64 .x0 = ps1.fs.readReg64 .x0 := by
                      have h0 := hag1.readReg64_agrees .x0; rwa [ht0_eq] at h0
                    have hexec : Arm64.execExit s = s.setStatus (.Exited (ps1.fs.readReg64 .x0 &&& 0xff#64)) := by
                      unfold Arm64.execExit AsmCore.execExit Arm64.arm64Args; dsimp only; rw [hx0]; rfl
                    exact evalSvcRel_det_monStepReachesTrace_guarded hrun hfetchS hag.pendingMovprfx
                      (fun _ => standard_dispatch_exit_group_local (hx8.trans hexg))
                      (by rw [hexec]; exact Arm64PartialFastState.setStatus_agrees hag1 _)
                      (by rw [hexec]; exact keepsFrozen_refl s.mem)
                      (by rw [hexec]; rfl) (by rw [hexec]; rfl)
                      hgs1 (by simp [Arm64PartialFastState.setStatus, Arm64FastState.withStatus,
                        forceExecStatus_eq, hfm1])
                      (by rw [hexec]; rfl)
                      hct_tr (by rw [hx8, hexec]; exact hct)
                  · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hsyCore; cases hsyCore
                · -- SYS_SET_TID_ADDRESS
                  unfold fastExecSyscallPartialCore at hsyCore
                  simp only [hpre_f, Bool.false_eq_true, ↓reduceIte, htid_addr] at hsyCore
                  have hsy' : some (retSyscallConc ps1 AsmCore.SIM_TID) = some ps2Core := by
                    simpa [Arm64.SYS_SET_TID_ADDRESS, Arm64.SYS_READ, Arm64.SYS_WRITE,
                      Arm64.SYS_WRITEV, Arm64.SYS_MMAP, Arm64.SYS_MUNMAP, Arm64.SYS_BRK,
                      Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
                      Arm64.SYS_LSEEK, Arm64.SYS_FSTAT, Arm64.SYS_IOCTL, Arm64.SYS_FCNTL] using hsyCore
                  injection hsy' with hps2; subst hps2
                  have hexec : Arm64.execSetTidAddress s = (s.writeReg64 .x0 AsmCore.SIM_TID).advancePC := rfl
                  have hag2 : (retSyscallConc ps1 AsmCore.SIM_TID).Agrees ρ
                      (Arm64.execSetTidAddress s) := by
                    rw [hexec]
                    exact Arm64PartialFastState.advancePc_agrees
                      (Arm64PartialFastState.setReg64Conc_agrees hag1 .x0 AsmCore.SIM_TID)
                  exact evalSvcRel_det_monStepReachesTrace_guarded hrun hfetchS hag.pendingMovprfx
                    (fun _ => standard_dispatch_set_tid_address_local (hx8.trans htid_addr))
                    hag2 (by rw [hexec]; exact keepsFrozen_refl s.mem) (by rw [hexec]; rfl)
                    (by rw [hexec]; rfl)
                    hgs1 (by simp [retSyscallConc, Arm64PartialFastState.advancePc,
                      Arm64PartialFastState.setReg64Conc, hfm1])
                    (by rw [hexec]; rfl)
                    hct_tr (by rw [hx8, htid_addr, hexec]; simp [Arm64.CpuState.advancePC,
                      Arm64.CpuState.writeReg64, hrun, Arm64.SYS_SET_TID_ADDRESS]; rfl)
                · -- SYS_GETPID
                  unfold fastExecSyscallPartialCore at hsyCore
                  simp only [hpre_f, Bool.false_eq_true, ↓reduceIte, hpid] at hsyCore
                  have hsy' : some (retSyscallConc ps1 AsmCore.SIM_TID) = some ps2Core := by
                    simpa [Arm64.SYS_GETPID, Arm64.SYS_READ, Arm64.SYS_WRITE,
                      Arm64.SYS_WRITEV, Arm64.SYS_MMAP, Arm64.SYS_MUNMAP, Arm64.SYS_BRK,
                      Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
                      Arm64.SYS_LSEEK, Arm64.SYS_FSTAT, Arm64.SYS_IOCTL, Arm64.SYS_FCNTL,
                      Arm64.SYS_SET_TID_ADDRESS] using hsyCore
                  injection hsy' with hps2; subst hps2
                  have hexec : Arm64.execGetpid s = (s.writeReg64 .x0 AsmCore.SIM_TID).advancePC := rfl
                  have hag2 : (retSyscallConc ps1 AsmCore.SIM_TID).Agrees ρ
                      (Arm64.execGetpid s) := by
                    rw [hexec]
                    exact Arm64PartialFastState.advancePc_agrees
                      (Arm64PartialFastState.setReg64Conc_agrees hag1 .x0 AsmCore.SIM_TID)
                  exact evalSvcRel_det_monStepReachesTrace_guarded hrun hfetchS hag.pendingMovprfx
                    (fun _ => standard_dispatch_getpid_local (hx8.trans hpid))
                    hag2 (by rw [hexec]; exact keepsFrozen_refl s.mem) (by rw [hexec]; rfl)
                    (by rw [hexec]; rfl)
                    hgs1 (by simp [retSyscallConc, Arm64PartialFastState.advancePc,
                      Arm64PartialFastState.setReg64Conc, hfm1])
                    (by rw [hexec]; rfl)
                    hct_tr (by rw [hx8, hpid, hexec]; simp [Arm64.CpuState.advancePC,
                      Arm64.CpuState.writeReg64, hrun, Arm64.SYS_GETPID]; rfl)
                · -- SYS_GETTID
                  unfold fastExecSyscallPartialCore at hsyCore
                  simp only [hpre_f, Bool.false_eq_true, ↓reduceIte, htid] at hsyCore
                  have hsy' : some (retSyscallConc ps1 AsmCore.SIM_TID) = some ps2Core := by
                    simpa [Arm64.SYS_GETTID, Arm64.SYS_GETPID, Arm64.SYS_READ, Arm64.SYS_WRITE,
                      Arm64.SYS_WRITEV, Arm64.SYS_MMAP, Arm64.SYS_MUNMAP, Arm64.SYS_BRK,
                      Arm64.SYS_MPROTECT, Arm64.SYS_MADVISE, Arm64.SYS_OPENAT, Arm64.SYS_CLOSE,
                      Arm64.SYS_LSEEK, Arm64.SYS_FSTAT, Arm64.SYS_IOCTL, Arm64.SYS_FCNTL,
                      Arm64.SYS_SET_TID_ADDRESS] using hsyCore
                  injection hsy' with hps2; subst hps2
                  have hexec : Arm64.execGetpid s = (s.writeReg64 .x0 AsmCore.SIM_TID).advancePC := rfl
                  have hag2 : (retSyscallConc ps1 AsmCore.SIM_TID).Agrees ρ
                      (Arm64.execGetpid s) := by
                    rw [hexec]
                    exact Arm64PartialFastState.advancePc_agrees
                      (Arm64PartialFastState.setReg64Conc_agrees hag1 .x0 AsmCore.SIM_TID)
                  exact evalSvcRel_det_monStepReachesTrace_guarded hrun hfetchS hag.pendingMovprfx
                    (fun _ => standard_dispatch_gettid_local (hx8.trans htid))
                    hag2 (by rw [hexec]; exact keepsFrozen_refl s.mem) (by rw [hexec]; rfl)
                    (by rw [hexec]; rfl)
                    hgs1 (by simp [retSyscallConc, Arm64PartialFastState.advancePc,
                      Arm64PartialFastState.setReg64Conc, hfm1])
                    (by rw [hexec]; rfl)
                    hct_tr (by rw [hx8, htid, hexec]; simp [Arm64.CpuState.advancePC,
                      Arm64.CpuState.writeReg64, hrun, Arm64.SYS_GETTID]; rfl)
              · simp only [hct, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
          · simp only [hdir, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
      · simp only [hsvc, Bool.false_eq_true, ↓reduceIte] at hstep
        by_cases hnvt : instIsNoVarTime inst = true
        · simp only [hnvt, ↓reduceIte] at hstep
          obtain ⟨hag', hkf, hne, hgs', hg', hrdy, hexcl'⟩ :=
            evalNonSvcPartial_guarded_mon_sound hag1 hstep
          have hmon_rdy : Arm64.Process.arm64ExclMonReady Arm64.Program.pureMem s mon :=
            arm64ExclMonReady_of_fastExclMonReady hfetchS (by rw [hexcl1]; exact hle) hrdy
          have hdet : Arm64.execInst inst s = .det (Arm64.execInstPure inst s) :=
            evalNonSvcPartial_execInst_eq_det hag1 hstep
          refine Arm64.Process.MonStepReachesTrace.step hrun hmon_rdy
            ⟨Arm64.execInstPure inst s, Arm64.Step.exec hrun hfetchS hne (by rw [hdet]; rfl)⟩
            fun s' hs' => ?_
          rw [step_det_of_non_svc hfetchS hne hdet hs']
          have hct_step := ctTrace?_stepEffects_of_exec hfetchS hnvt
          exact Arm64.Process.MonStepReachesTrace.here
            ⟨by rw [hexcl']
                exact arm64ExclMonNext_of_fastExclMonNext hfetchS hag'.status (by rw [hexcl1]; exact hle),
              ρ, hag', hkf, hgs'.trans hgs1,
              fun hgm =>
                let ⟨hgm', hgp'⟩ := hg' (guardedStaticMapped_of_eq hgs1 hfm1 hgm)
                ⟨hgm', by rw [← hgs1]; exact hgp'⟩,
              ctTrace?_append_isSome hct_tr hct_step⟩
        · simp only [hnvt, Bool.false_eq_true, ↓reduceIte] at hstep; cases hstep
  · have hrun_f : isRunningStatus ps.fs.status = false := Bool.eq_false_iff.mpr hrun_b
    simp only [hrun_f, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    exact Arm64.Process.MonStepReachesTrace.here
      ⟨hle, ρ, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct_tr⟩

/-- Guarded soundness of `fastStep1PartialCtCore` against `Arm64.StepReachesTrace`. -/
theorem fastStep1PartialCtCore_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : fastStep1PartialCtCore ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono (fun _ _ ⟨_, h⟩ => h.2)
    (Arm64.Process.stepReachesTrace_of_monStepReachesTrace
      (fastStep1PartialCtCore_guarded_mon_sound (mon := true) hag (fun _ => rfl) hct_tr hstep))

/-- Monitored guarded soundness of `fastStep1PartialCt` against
    `Arm64.Process.MonStepReachesTrace`, covering `fastStep1PartialCtCore`,
    `tryStepZeroSlackDiamond`, and `tryStepCbzDiamondCt`. -/
theorem fastStep1PartialCt_guarded_mon_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : fastStep1PartialCt ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  unfold fastStep1PartialCt at hstep
  cases hcore : fastStep1PartialCtCore ps with
  | some ps1 =>
    rw [hcore] at hstep
    injection hstep with hps'; subst hps'
    exact fastStep1PartialCtCore_guarded_mon_sound hag hle hct_tr hcore
  | none =>
    rw [hcore] at hstep
    simp only [optOrElse, forceOptHot_eq] at hstep
    cases hzs : tryStepZeroSlackDiamond ps with
    | some ps1 =>
      rw [hzs] at hstep
      injection hstep with hps'; subst hps'
      have hrun : s.status = .Running :=
        hag.status.trans (running_of_fastStep1PartialCtCore_none hcore)
      exact monStepReachesTrace_mono
        (fun mon' _ _ ⟨hmon', hexcl', ρ', hag', hkf, hgs, hg, hct'⟩ =>
          ⟨fun h => hmon' ▸ hle (hexcl' ▸ h), ρ', hag', hkf, hgs, hg, hct'⟩)
        (tryStepZeroSlackDiamond_guarded_mon_sound_ct (mon := mon) hag hrun hct_tr hzs)
    | none =>
      rw [hzs] at hstep
      cases hmz : tryStepMuslMemsetZvaDiamond ps with
      | some ps1 =>
        rw [hmz] at hstep
        injection hstep with hps'; subst hps'
        have hrun : s.status = .Running :=
          hag.status.trans (running_of_fastStep1PartialCtCore_none hcore)
        exact monStepReachesTrace_mono
          (fun mon' _ _ ⟨hmon', hexcl', ρ', hag', hkf, hgs, hg, hct'⟩ =>
            ⟨fun h => hmon' ▸ hle (hexcl' ▸ h), ρ', hag', hkf, hgs, hg, hct'⟩)
          (tryStepMuslMemsetZvaDiamond_guarded_mon_sound_ct (mon := mon) hag hrun hct_tr hmz)
      | none =>
        rw [hmz] at hstep
        exact monStepReachesTrace_mono
          (fun mon' _ _ ⟨hmon', hexcl', ρ', hag', hkf, hgs, hg, hct'⟩ =>
            ⟨fun h => hmon' ▸ hle (hexcl' ▸ h), ρ', hag', hkf, hgs, hg, hct'⟩)
          (tryStepCbzDiamondCt_guarded_mon_sound (mon := mon) hag hct_tr hstep)

/-- Monitored soundness of `fastStep1PartialCt` against `Arm64.Process.MonStepReachesTrace`. -/
theorem fastStep1PartialCt_mon_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : fastStep1PartialCt ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr :=
  monStepReachesTrace_mono
    (fun _ _ _ ⟨hle', ρ', hag', hkf, _, _, hct'⟩ => ⟨hle', ρ', hag', hkf, hct'⟩)
    (fastStep1PartialCt_guarded_mon_sound hag hle hct_tr hstep)

/-- Guarded soundness of `fastStep1PartialCt` against `Arm64.StepReachesTrace`, covering
    `fastStep1PartialCtCore`, `tryStepZeroSlackDiamond`, and `tryStepCbzDiamondCt`. -/
theorem fastStep1PartialCt_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : fastStep1PartialCt ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono (fun _ _ ⟨_, h⟩ => h.2)
    (Arm64.Process.stepReachesTrace_of_monStepReachesTrace
      (fastStep1PartialCt_guarded_mon_sound (mon := true) hag (fun _ => rfl) hct_tr hstep))

/-- Soundness of `fastStep1PartialCt` against `Arm64.StepReachesTrace Arm64.Program.pureMem`,
    preserving `Agrees`, `KeepsFrozen`, and `(AsmCore.ctTrace? tr').isSome = true` with zero
    effect-list allocation. -/
theorem fastStep1PartialCt_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct_tr : (AsmCore.ctTrace? tr).isSome = true)
    (hstep : fastStep1PartialCt ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hkf, _, _, hct⟩ => ⟨ρ', hag', hkf, hct⟩)
    (fastStep1PartialCt_guarded_sound hag hct_tr hstep)

/-! ## 3. Balanced Binary-Tree Multi-Step & Breakpoint Runners -/

/-- Check whether `pc` equals the optional breakpoint target `stopPc?`. -/
@[expose, inline] def isStopPc (pc : BitVec 64) : Option (BitVec 64) → Bool
  | none => false
  | some target => pc == target

/-- Immediate stop condition for multi-step runners: stopped status or hit optional `stopPc?`. -/
@[expose, inline] def shouldStopPartial (stopPc? : Option (BitVec 64))
    (ps : Arm64PartialFastState) : Bool :=
  !isRunningStatus ps.fs.status || isStopPc ps.fs.pc stopPc?

/-- Balanced binary-tree multi-step runner executing up to `2 ^ k` steps with recursion depth `k`,
    short-circuiting immediately when `ps.fs.status ≠ .Running` or `stopPc? == some ps.fs.pc`. -/
@[expose] def fastRunPowPartial (stopPc? : Option (BitVec 64)) :
    Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else fastStep1Partial ps
  | k + 1, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (fastRunPowPartial stopPc? k ps)
        none
        fun ps1 =>
          if shouldStopPartial stopPc? ps1 then some ps1
          else fastRunPowPartial stopPc? k ps1

/-- Structurally recursive binary decomposition helper executing up to `rem` steps using balanced
    power-of-two blocks (`fastRunPowPartial`), stopping immediately when `rem == 0` or
    `shouldStopPartial`. -/
@[expose] def fastRunStepsPowAux (stopPc? : Option (BitVec 64)) :
    Nat → Nat → Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, _, _, ps => some ps
  | bits + 1, pow, rem, ps =>
    if rem == 0 || shouldStopPartial stopPc? ps then some ps
    else
      let psOpt :=
        if (rem &&& 1) == 1 then fastRunPowPartial stopPc? pow ps
        else some ps
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState) psOpt
        none
        fun ps1 => fastRunStepsPowAux stopPc? bits (pow + 1) (rem >>> 1) ps1

/-- Execute up to `n` steps (for `n < 2 ^ 64`) via binary decomposition into balanced binary-tree
    blocks (`fastRunPowPartial`), ideal for chunking long runs across parallel modules. -/
@[expose] def fastRunStepsPartial (n : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  fastRunStepsPowAux none 64 0 n ps

/-- Execute up to `n` steps (for `n < 2 ^ 64`), stopping early on non-`.Running` or `targetPc`. -/
@[expose] def fastRunStepsUntilPcPartial (targetPc : BitVec 64) (n : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunStepsPowAux (some targetPc) 64 0 n ps

/-- Run up to `2 ^ maxLog2` steps stopping at `targetPc`, and require that the resulting state is
    still `.Running` with `pc == targetPc`. -/
@[expose] def fastRunUntilPcPartial (targetPc : BitVec 64) (maxLog2 : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartial (some targetPc) maxLog2 ps)
    none
    fun ps' =>
      if isRunningStatus ps'.fs.status && ps'.fs.pc == targetPc then some ps' else none

/-- Run up to `2 ^ maxLog2` steps until the process stops running, and require
    `ps'.fs.status ≠ .Running`. -/
@[expose] def fastRunUntilExitPartial (maxLog2 : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartial none maxLog2 ps)
    none
    fun ps' =>
      if !isRunningStatus ps'.fs.status then some ps' else none

/-- Monitored guarded soundness of `fastRunPowPartial`: chains up to `2 ^ k` steps via
    `monStepReachesTrace_bind`, tracking `exclMon`, `Agrees`, `KeepsFrozen`, `guardedStatic`,
    `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem fastRunPowPartial_guarded_mon_sound {stopPc? : Option (BitVec 64)} :
    ∀ {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
      {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect},
      ps.Agrees ρ s →
      (ps.exclMon = true → mon = true) →
      fastRunPowPartial stopPc? k ps = some ps' →
      Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
        (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
          ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
            ps'.guardedStatic = ps.guardedStatic ∧
            (GuardedStaticMapped ps →
              GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem))
        mon s tr
  | 0, _, ps, ps', mon, s, tr, hag, hle, hrun => by
    unfold fastRunPowPartial at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.Process.MonStepReachesTrace.here
        ⟨hle, _, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      exact fastStep1Partial_guarded_mon_sound hag hle hrun
  | k + 1, _, ps, ps', mon, s, tr, hag, hle, hrun => by
    unfold fastRunPowPartial at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.Process.MonStepReachesTrace.here
        ⟨hle, _, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      cases h1 : fastRunPowPartial stopPc? k ps with
      | none => rw [h1] at hrun; cases hrun
      | some ps1 =>
        rw [h1] at hrun
        dsimp only at hrun
        have hr1 := fastRunPowPartial_guarded_mon_sound (stopPc? := stopPc?) (tr := tr) hag hle h1
        by_cases hstop1 : shouldStopPartial stopPc? ps1 = true
        · simp only [hstop1, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          exact hr1
        · simp only [hstop1, Bool.false_eq_true, ↓reduceIte] at hrun
          exact monStepReachesTrace_bind hr1 fun mon1 s1 tr1 ⟨hle1, ρ1, hag1, hkf1, hgs1, hg1⟩ =>
            monStepReachesTrace_mono
              (fun mon2 s2 _ ⟨hle2, ρ2, hag2, hkf2, hgs2, hg2⟩ =>
                let ⟨hgs', hg'⟩ := guarded_post_trans hgs1 hg1 hgs2 hg2
                ⟨hle2, ρ2, hag2, keepsFrozen_trans hkf1 hkf2, hgs', hg'⟩)
              (fastRunPowPartial_guarded_mon_sound (stopPc? := stopPc?) (tr := tr1) hag1 hle1 hrun)

/-- Monitored soundness of `fastRunPowPartial`. -/
theorem fastRunPowPartial_mon_sound {stopPc? : Option (BitVec 64)}
    {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hrun : fastRunPowPartial stopPc? k ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem)
      mon s tr :=
  monStepReachesTrace_mono
    (fun _ _ _ ⟨hle', ρ', hag', hkf, _, _⟩ => ⟨hle', ρ', hag', hkf⟩)
    (fastRunPowPartial_guarded_mon_sound hag hle hrun)

/-- Guarded soundness of `fastRunPowPartial`: chains up to `2 ^ k` steps via `stepReaches_bind`,
    preserving `Agrees`, `KeepsFrozen`, `guardedStatic`, `GuardedStaticMapped`, and
    `GuardedPreserved`. -/
theorem fastRunPowPartial_guarded_sound {stopPc? : Option (BitVec 64)}
    {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunPowPartial stopPc? k ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_monStepReachesTrace (fun _ _ _ h => h.2)
    (fastRunPowPartial_guarded_mon_sound (mon := true) (tr := []) hag (fun _ => rfl) hrun)

/-- Soundness of `fastRunPowPartial`: chains up to `2 ^ k` steps via `stepReaches_bind`, preserving
    `Agrees` and `KeepsFrozen`. -/
theorem fastRunPowPartial_sound {stopPc? : Option (BitVec 64)}
    {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunPowPartial stopPc? k ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastRunPowPartial_guarded_sound hag hrun)

private theorem fastRunStepsPowAux_guarded_mon_sound {stopPc? : Option (BitVec 64)} :
    ∀ {bits pow rem : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
      {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect},
      ps.Agrees ρ s →
      (ps.exclMon = true → mon = true) →
      fastRunStepsPowAux stopPc? bits pow rem ps = some ps' →
      Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
        (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
          ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
            ps'.guardedStatic = ps.guardedStatic ∧
            (GuardedStaticMapped ps →
              GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem))
        mon s tr
  | 0, _, _, _, _, _, mon, s, tr, hag, hle, hrun => by
    unfold fastRunStepsPowAux at hrun
    injection hrun with hps'; subst hps'
    exact Arm64.Process.MonStepReachesTrace.here
      ⟨hle, _, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩
  | bits + 1, pow, rem, ρ, ps, ps', mon, s, tr, hag, hle, hrun => by
    unfold fastRunStepsPowAux at hrun
    by_cases hstop : (rem == 0 || shouldStopPartial stopPc? ps) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.Process.MonStepReachesTrace.here
        ⟨hle, ρ, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hbit : ((rem &&& 1) == 1) = true
      · simp only [hbit, ↓reduceIte] at hrun
        cases h1 : fastRunPowPartial stopPc? pow ps with
        | none => rw [h1] at hrun; cases hrun
        | some ps1 =>
          rw [h1] at hrun
          dsimp only at hrun
          have hr1 := fastRunPowPartial_guarded_mon_sound (stopPc? := stopPc?) (tr := tr) hag hle h1
          exact monStepReachesTrace_bind hr1 fun mon1 s1 tr1 ⟨hle1, ρ1, hag1, hkf1, hgs1, hg1⟩ =>
            monStepReachesTrace_mono
              (fun mon2 s2 _ ⟨hle2, ρ2, hag2, hkf2, hgs2, hg2⟩ =>
                let ⟨hgs', hg'⟩ := guarded_post_trans hgs1 hg1 hgs2 hg2
                ⟨hle2, ρ2, hag2, keepsFrozen_trans hkf1 hkf2, hgs', hg'⟩)
              (fastRunStepsPowAux_guarded_mon_sound (stopPc? := stopPc?) (tr := tr1) hag1 hle1 hrun)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hrun
        exact fastRunStepsPowAux_guarded_mon_sound (stopPc? := stopPc?) hag hle hrun

/-- Monitored guarded soundness of `fastRunStepsPartial`. -/
theorem fastRunStepsPartial_guarded_mon_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hrun : fastRunStepsPartial n ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem))
      mon s tr :=
  fastRunStepsPowAux_guarded_mon_sound (stopPc? := none) hag hle hrun

/-- Monitored soundness of `fastRunStepsPartial`. -/
theorem fastRunStepsPartial_mon_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hrun : fastRunStepsPartial n ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem)
      mon s tr :=
  monStepReachesTrace_mono
    (fun _ _ _ ⟨hle', ρ', hag', hkf, _, _⟩ => ⟨hle', ρ', hag', hkf⟩)
    (fastRunStepsPartial_guarded_mon_sound hag hle hrun)

/-- Guarded soundness of `fastRunStepsPartial`. -/
theorem fastRunStepsPartial_guarded_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunStepsPartial n ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_monStepReachesTrace (fun _ _ _ h => h.2)
    (fastRunStepsPartial_guarded_mon_sound (mon := true) (tr := []) hag (fun _ => rfl) hrun)

/-- Soundness of `fastRunStepsPartial`. -/
theorem fastRunStepsPartial_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunStepsPartial n ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastRunStepsPartial_guarded_sound hag hrun)

/-- Monitored guarded soundness of `fastRunStepsUntilPcPartial`. -/
theorem fastRunStepsUntilPcPartial_guarded_mon_sound {targetPc : BitVec 64} {n : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hrun : fastRunStepsUntilPcPartial targetPc n ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem))
      mon s tr :=
  fastRunStepsPowAux_guarded_mon_sound (stopPc? := some targetPc) hag hle hrun

/-- Guarded soundness of `fastRunStepsUntilPcPartial`. -/
theorem fastRunStepsUntilPcPartial_guarded_sound {targetPc : BitVec 64} {n : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunStepsUntilPcPartial targetPc n ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_monStepReachesTrace (fun _ _ _ h => h.2)
    (fastRunStepsUntilPcPartial_guarded_mon_sound (mon := true) (tr := []) hag (fun _ => rfl) hrun)

/-- Soundness of `fastRunStepsUntilPcPartial`. -/
theorem fastRunStepsUntilPcPartial_sound {targetPc : BitVec 64} {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunStepsUntilPcPartial targetPc n ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hkf, _, _⟩ => ⟨ρ', hag', hkf⟩)
    (fastRunStepsUntilPcPartial_guarded_sound hag hrun)

/-- Monitored guarded soundness of `fastRunUntilPcPartial`. -/
theorem fastRunUntilPcPartial_guarded_mon_sound {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hrun : fastRunUntilPcPartial targetPc maxLog2 ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
          s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem))
      mon s tr := by
  unfold fastRunUntilPcPartial at hrun
  cases hp : fastRunPowPartial (some targetPc) maxLog2 ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only at hrun
    by_cases hok : (isRunningStatus ps1.fs.status && ps1.fs.pc == targetPc) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hrun_st, hpc_eq⟩ := hok
      have hst_eq : ps1.fs.status = .Running := (isRunningStatus_eq_true_iff _).mp hrun_st
      refine monStepReachesTrace_mono ?_ (fastRunPowPartial_guarded_mon_sound hag hle hp)
      intro _ s' _ ⟨hle', ρ', hag', hkf, hgs', hg'⟩
      exact ⟨hle', ρ', hag', hag'.status.trans hst_eq, hag'.pc.trans hpc_eq, hkf, hgs', hg'⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-- Monitored soundness of `fastRunUntilPcPartial`. -/
theorem fastRunUntilPcPartial_mon_sound {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hrun : fastRunUntilPcPartial targetPc maxLog2 ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
          s.mem.KeepsFrozen s'.mem)
      mon s tr :=
  monStepReachesTrace_mono
    (fun _ _ _ ⟨hle', ρ', hag', hrun', hpc', hkf, _, _⟩ => ⟨hle', ρ', hag', hrun', hpc', hkf⟩)
    (fastRunUntilPcPartial_guarded_mon_sound hag hle hrun)

/-- Guarded soundness of `fastRunUntilPcPartial`: reaches a `.Running` state at `targetPc`
    agreeing with `ps'`, preserving frozen memory, `guardedStatic`, `GuardedStaticMapped`, and
    `GuardedPreserved`. -/
theorem fastRunUntilPcPartial_guarded_sound {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunUntilPcPartial targetPc maxLog2 ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
        s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_monStepReachesTrace (fun _ _ _ h => h.2)
    (fastRunUntilPcPartial_guarded_mon_sound (mon := true) (tr := []) hag (fun _ => rfl) hrun)

/-- Soundness of `fastRunUntilPcPartial`: reaches a `.Running` state at `targetPc` agreeing with
    `ps'` and preserving frozen memory. -/
theorem fastRunUntilPcPartial_sound {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunUntilPcPartial targetPc maxLog2 ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
        s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hrun', hpc', hkf, _, _⟩ => ⟨ρ', hag', hrun', hpc', hkf⟩)
    (fastRunUntilPcPartial_guarded_sound hag hrun)

/-- Monitored guarded soundness of `fastRunUntilExitPartial`. -/
theorem fastRunUntilExitPartial_guarded_mon_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hrun : fastRunUntilExitPartial maxLog2 ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
          s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem))
      mon s tr := by
  unfold fastRunUntilExitPartial at hrun
  cases hp : fastRunPowPartial none maxLog2 ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only at hrun
    by_cases hok : (!isRunningStatus ps1.fs.status) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      have hne : ps1.fs.status ≠ .Running := by
        intro heq
        rw [heq] at hok
        cases hok
      refine monStepReachesTrace_mono ?_ (fastRunPowPartial_guarded_mon_sound hag hle hp)
      intro _ s' _ ⟨hle', ρ', hag', hkf, hgs', hg'⟩
      exact ⟨hle', ρ', hag', by rwa [hag'.status], hkf, hgs', hg'⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

/-- Monitored soundness of `fastRunUntilExitPartial`. -/
theorem fastRunUntilExitPartial_mon_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hrun : fastRunUntilExitPartial maxLog2 ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' _ => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
          s.mem.KeepsFrozen s'.mem)
      mon s tr :=
  monStepReachesTrace_mono
    (fun _ _ _ ⟨hle', ρ', hag', hne', hkf, _, _⟩ => ⟨hle', ρ', hag', hne', hkf⟩)
    (fastRunUntilExitPartial_guarded_mon_sound hag hle hrun)

/-- Guarded soundness of `fastRunUntilExitPartial`: reaches a non-`.Running` state agreeing with
    `ps'`, preserving frozen memory, `guardedStatic`, `GuardedStaticMapped`, and
    `GuardedPreserved`. -/
theorem fastRunUntilExitPartial_guarded_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunUntilExitPartial maxLog2 ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
        s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem)) s :=
  stepReaches_of_monStepReachesTrace (fun _ _ _ h => h.2)
    (fastRunUntilExitPartial_guarded_mon_sound (mon := true) (tr := []) hag (fun _ => rfl) hrun)

/-- Soundness of `fastRunUntilExitPartial`: reaches a non-`.Running` state agreeing with `ps'` and
    preserving frozen memory. -/
theorem fastRunUntilExitPartial_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    (hag : ps.Agrees ρ s)
    (hrun : fastRunUntilExitPartial maxLog2 ps = some ps') :
    Arm64.StepReaches Arm64.Program.pureMem
      (fun s' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
        s.mem.KeepsFrozen s'.mem) s :=
  stepReaches_mono
    (fun _ ⟨ρ', hag', hne', hkf, _, _⟩ => ⟨ρ', hag', hne', hkf⟩)
    (fastRunUntilExitPartial_guarded_sound hag hrun)

/-! ### Constant-Time (`StepReachesTrace`) Balanced Multi-Step & Breakpoint Runners -/

/-- Balanced binary-tree `.varTime`-free runner executing up to `2 ^ k` steps via
    `fastStep1PartialCt`. -/
@[expose] def fastRunPowPartialCt (stopPc? : Option (BitVec 64)) :
    Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else fastStep1PartialCt ps
  | k + 1, ps =>
    if shouldStopPartial stopPc? ps then some ps
    else
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (fastRunPowPartialCt stopPc? k ps)
        none
        fun ps1 =>
          if shouldStopPartial stopPc? ps1 then some ps1
          else fastRunPowPartialCt stopPc? k ps1

/-- Structurally recursive binary-decomposition `.varTime`-free step runner helper. -/
@[expose] def fastRunStepsPowCtAux (stopPc? : Option (BitVec 64)) :
    Nat → Nat → Nat → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, _, _, ps => some ps
  | bits + 1, pow, rem, ps =>
    if rem == 0 || shouldStopPartial stopPc? ps then some ps
    else
      let psOpt :=
        if (rem &&& 1) == 1 then fastRunPowPartialCt stopPc? pow ps
        else some ps
      Option.casesOn (motive := fun _ => Option Arm64PartialFastState) psOpt
        none
        fun ps1 => fastRunStepsPowCtAux stopPc? bits (pow + 1) (rem >>> 1) ps1

/-- Execute up to `n` `.varTime`-free steps via binary decomposition. -/
@[expose] def fastRunStepsPartialCt (n : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  fastRunStepsPowCtAux none 64 0 n ps

/-- Run up to `2 ^ maxLog2` `.varTime`-free steps stopping at `targetPc`. -/
@[expose] def fastRunUntilPcPartialCt (targetPc : BitVec 64) (maxLog2 : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartialCt (some targetPc) maxLog2 ps)
    none
    fun ps' =>
      if isRunningStatus ps'.fs.status && ps'.fs.pc == targetPc then some ps' else none

/-- Run up to `2 ^ maxLog2` `.varTime`-free steps until non-`.Running`. -/
@[expose] def fastRunUntilExitPartialCt (maxLog2 : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  Option.casesOn (motive := fun _ => Option Arm64PartialFastState)
    (fastRunPowPartialCt none maxLog2 ps)
    none
    fun ps' =>
      if !isRunningStatus ps'.fs.status then some ps' else none

theorem fastRunPowPartialCt_guarded_mon_sound {stopPc? : Option (BitVec 64)} :
    ∀ {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
      {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect},
      ps.Agrees ρ s →
      (ps.exclMon = true → mon = true) →
      (AsmCore.ctTrace? tr).isSome = true →
      fastRunPowPartialCt stopPc? k ps = some ps' →
      Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
        (fun mon' s' tr' => (ps'.exclMon = true → mon' = true) ∧
          ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
            ps'.guardedStatic = ps.guardedStatic ∧
            (GuardedStaticMapped ps →
              GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
            (AsmCore.ctTrace? tr').isSome = true) mon s tr
  | 0, _, ps, ps', mon, s, tr, hag, hle, hct, hrun => by
    unfold fastRunPowPartialCt at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.Process.MonStepReachesTrace.here
        ⟨hle, _, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      exact fastStep1PartialCt_guarded_mon_sound hag hle hct hrun
  | k + 1, _, ps, ps', mon, s, tr, hag, hle, hct, hrun => by
    unfold fastRunPowPartialCt at hrun
    by_cases hstop : shouldStopPartial stopPc? ps = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.Process.MonStepReachesTrace.here
        ⟨hle, _, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      cases h1 : fastRunPowPartialCt stopPc? k ps with
      | none => rw [h1] at hrun; cases hrun
      | some ps1 =>
        rw [h1] at hrun
        dsimp only at hrun
        have hr1 := fastRunPowPartialCt_guarded_mon_sound (stopPc? := stopPc?) hag hle hct h1
        by_cases hstop1 : shouldStopPartial stopPc? ps1 = true
        · simp only [hstop1, ↓reduceIte, Option.some.injEq] at hrun
          subst hrun
          exact hr1
        · simp only [hstop1, Bool.false_eq_true, ↓reduceIte] at hrun
          exact monStepReachesTrace_bind hr1 fun mon1 s1 tr1 ⟨hle1, ρ1, hag1, hkf1, hgs1, hg1, hct1⟩ =>
            monStepReachesTrace_mono
              (fun mon2 s2 tr2 ⟨hle2, ρ2, hag2, hkf2, hgs2, hg2, hct2⟩ =>
                let ⟨hgs', hg'⟩ := guarded_post_trans hgs1 hg1 hgs2 hg2
                ⟨hle2, ρ2, hag2, keepsFrozen_trans hkf1 hkf2, hgs', hg', hct2⟩)
              (fastRunPowPartialCt_guarded_mon_sound (stopPc? := stopPc?) hag1 hle1 hct1 hrun)

theorem fastRunPowPartialCt_mon_sound {stopPc? : Option (BitVec 64)}
    {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunPowPartialCt stopPc? k ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr :=
  monStepReachesTrace_mono
    (fun _ _ _ ⟨hle', ρ', hag', hkf, _, _, hct'⟩ => ⟨hle', ρ', hag', hkf, hct'⟩)
    (fastRunPowPartialCt_guarded_mon_sound hag hle hct hrun)

theorem fastRunPowPartialCt_guarded_sound {stopPc? : Option (BitVec 64)}
    {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunPowPartialCt stopPc? k ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono (fun _ _ ⟨_, h⟩ => h.2)
    (Arm64.Process.stepReachesTrace_of_monStepReachesTrace
      (fastRunPowPartialCt_guarded_mon_sound (mon := true) hag (fun _ => rfl) hct hrun))

theorem fastRunPowPartialCt_sound {stopPc? : Option (BitVec 64)}
    {k : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunPowPartialCt stopPc? k ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hkf, _, _, hct'⟩ => ⟨ρ', hag', hkf, hct'⟩)
    (fastRunPowPartialCt_guarded_sound hag hct hrun)

private theorem fastRunStepsPowCtAux_guarded_sound {stopPc? : Option (BitVec 64)} :
    ∀ {bits pow rem : Nat} {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
      {s : Arm64.State} {tr : List Arm64.Effect},
      ps.Agrees ρ s →
      (AsmCore.ctTrace? tr).isSome = true →
      fastRunStepsPowCtAux stopPc? bits pow rem ps = some ps' →
      Arm64.StepReachesTrace Arm64.Program.pureMem
        (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) s tr
  | 0, _, _, _, _, _, s, tr, hag, hct, hrun => by
    unfold fastRunStepsPowCtAux at hrun
    injection hrun with hps'; subst hps'
    exact Arm64.StepReachesTrace.here
      ⟨_, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct⟩
  | bits + 1, pow, rem, ρ, ps, ps', s, tr, hag, hct, hrun => by
    unfold fastRunStepsPowCtAux at hrun
    by_cases hstop : (rem == 0 || shouldStopPartial stopPc? ps) = true
    · simp only [hstop, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      exact Arm64.StepReachesTrace.here
        ⟨ρ, hag, keepsFrozen_refl s.mem, rfl, fun hgm => ⟨hgm, GuardedPreserved.refl _ _⟩, hct⟩
    · simp only [hstop, Bool.false_eq_true, ↓reduceIte] at hrun
      by_cases hbit : ((rem &&& 1) == 1) = true
      · simp only [hbit, ↓reduceIte] at hrun
        cases h1 : fastRunPowPartialCt stopPc? pow ps with
        | none => rw [h1] at hrun; cases hrun
        | some ps1 =>
          rw [h1] at hrun
          dsimp only at hrun
          have hr1 := fastRunPowPartialCt_guarded_sound (stopPc? := stopPc?) hag hct h1
          exact stepReachesTrace_bind hr1 fun s1 tr1 ⟨ρ1, hag1, hkf1, hgs1, hg1, hct1⟩ =>
            stepReachesTrace_mono
              (fun s2 tr2 ⟨ρ2, hag2, hkf2, hgs2, hg2, hct2⟩ =>
                let ⟨hgs', hg'⟩ := guarded_post_trans hgs1 hg1 hgs2 hg2
                ⟨ρ2, hag2, keepsFrozen_trans hkf1 hkf2, hgs', hg', hct2⟩)
              (fastRunStepsPowCtAux_guarded_sound (stopPc? := stopPc?) hag1 hct1 hrun)
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hrun
        exact fastRunStepsPowCtAux_guarded_sound (stopPc? := stopPc?) hag hct hrun

theorem fastRunStepsPartialCt_guarded_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunStepsPartialCt n ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  fastRunStepsPowCtAux_guarded_sound (stopPc? := none) hag hct hrun

theorem fastRunStepsPartialCt_sound {n : Nat} {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunStepsPartialCt n ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s.mem.KeepsFrozen s'.mem ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hkf, _, _, hct'⟩ => ⟨ρ', hag', hkf, hct'⟩)
    (fastRunStepsPartialCt_guarded_sound hag hct hrun)

theorem fastRunUntilPcPartialCt_guarded_sound {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunUntilPcPartialCt targetPc maxLog2 ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
        s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr := by
  unfold fastRunUntilPcPartialCt at hrun
  cases hp : fastRunPowPartialCt (some targetPc) maxLog2 ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only at hrun
    by_cases hok : (isRunningStatus ps1.fs.status && ps1.fs.pc == targetPc) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨hrun_st, hpc_eq⟩ := hok
      have hst_eq : ps1.fs.status = .Running := (isRunningStatus_eq_true_iff _).mp hrun_st
      refine stepReachesTrace_mono ?_ (fastRunPowPartialCt_guarded_sound hag hct hp)
      intro s' tr' ⟨ρ', hag', hkf, hgs', hg', hct'⟩
      exact ⟨ρ', hag', hag'.status.trans hst_eq, hag'.pc.trans hpc_eq, hkf, hgs', hg', hct'⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

theorem fastRunUntilPcPartialCt_sound {targetPc : BitVec 64} {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunUntilPcPartialCt targetPc maxLog2 ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status = .Running ∧ s'.pc = targetPc ∧
        s.mem.KeepsFrozen s'.mem ∧ (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hrun', hpc', hkf, _, _, hct'⟩ => ⟨ρ', hag', hrun', hpc', hkf, hct'⟩)
    (fastRunUntilPcPartialCt_guarded_sound hag hct hrun)

theorem fastRunUntilExitPartialCt_guarded_mon_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunUntilExitPartialCt maxLog2 ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
          s.mem.KeepsFrozen s'.mem ∧
          ps'.guardedStatic = ps.guardedStatic ∧
          (GuardedStaticMapped ps →
            GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
          (AsmCore.ctTrace? tr').isSome = true) mon s tr := by
  unfold fastRunUntilExitPartialCt at hrun
  cases hp : fastRunPowPartialCt none maxLog2 ps with
  | none => rw [hp] at hrun; cases hrun
  | some ps1 =>
    rw [hp] at hrun
    dsimp only at hrun
    by_cases hok : (!isRunningStatus ps1.fs.status) = true
    · simp only [hok, ↓reduceIte, Option.some.injEq] at hrun
      subst hrun
      have hne : ps1.fs.status ≠ .Running := by
        intro heq; rw [heq] at hok; cases hok
      refine monStepReachesTrace_mono ?_ (fastRunPowPartialCt_guarded_mon_sound hag hle hct hp)
      intro _ s' _ ⟨hle', ρ', hag', hkf, hgs', hg', hct'⟩
      exact ⟨hle', ρ', hag', by rwa [hag'.status], hkf, hgs', hg', hct'⟩
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hrun; cases hrun

theorem fastRunUntilExitPartialCt_mon_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {mon : Bool} {s : Arm64.State} {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s)
    (hle : ps.exclMon = true → mon = true)
    (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunUntilExitPartialCt maxLog2 ps = some ps') :
    Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun mon' s' tr' => (ps'.exclMon = true → mon' = true) ∧
        ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
          s.mem.KeepsFrozen s'.mem ∧ (AsmCore.ctTrace? tr').isSome = true) mon s tr :=
  monStepReachesTrace_mono
    (fun _ _ _ ⟨hle', ρ', hag', hne', hkf, _, _, hct'⟩ => ⟨hle', ρ', hag', hne', hkf, hct'⟩)
    (fastRunUntilExitPartialCt_guarded_mon_sound hag hle hct hrun)

theorem fastRunUntilExitPartialCt_guarded_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunUntilExitPartialCt maxLog2 ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
        s.mem.KeepsFrozen s'.mem ∧
        ps'.guardedStatic = ps.guardedStatic ∧
        (GuardedStaticMapped ps →
          GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) ∧
        (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono (fun _ _ ⟨_, h⟩ => h.2)
    (Arm64.Process.stepReachesTrace_of_monStepReachesTrace
      (fastRunUntilExitPartialCt_guarded_mon_sound (mon := true) hag (fun _ => rfl) hct hrun))

theorem fastRunUntilExitPartialCt_sound {maxLog2 : Nat}
    {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {tr : List Arm64.Effect}
    (hag : ps.Agrees ρ s) (hct : (AsmCore.ctTrace? tr).isSome = true)
    (hrun : fastRunUntilExitPartialCt maxLog2 ps = some ps') :
    Arm64.StepReachesTrace Arm64.Program.pureMem
      (fun s' tr' => ∃ ρ', ps'.Agrees ρ' s' ∧ s'.status ≠ .Running ∧
        s.mem.KeepsFrozen s'.mem ∧ (AsmCore.ctTrace? tr').isSome = true) s tr :=
  stepReachesTrace_mono
    (fun _ _ ⟨ρ', hag', hne', hkf, _, _, hct'⟩ => ⟨ρ', hag', hne', hkf, hct'⟩)
    (fastRunUntilExitPartialCt_guarded_sound hag hct hrun)

/-! ## 4. ELF Initialization from `FastElfDesc` (`initElfPartialState`) -/

/-- Validate `inputs.dirs` and `inputs.files` path/size invariants matching
    `Arm64.Process.ElfImage.loadState`. -/
@[expose] def checkLoadInputsPaths (inputs : AsmCore.Process.ProcessInputs) : Bool :=
  !(inputs.dirs.any fun d => AsmCore.hasLeadingSlash d || AsmCore.hasDotDot d) &&
  !(inputs.files.any fun pbs =>
    AsmCore.hasLeadingSlash pbs.1 || AsmCore.hasDotDot pbs.1 ||
      !decide (pbs.2.length ≤ AsmCore.MAX_LFS_FILESIZE)) &&
  (inputs.init.rlimits.rlimAs.isNone &&
   inputs.init.rlimits.rlimData.isNone &&
   inputs.init.rlimits.rlimFsize.isNone)

/-- Initialize an `Arm64PartialFastState` from a validated `FastElfDesc`, pre-built lazy
    `FastRegion`s, `ProcessInputs`, and static gap boundary `staticLoEnd`. Checks all alignment,
    input-path, stack-frame, and `[staticLoEnd, stackBase)` gap invariants required for `Agrees`
    and `ElfImage.loadState`. -/
@[expose] def initElfPartialStateFromRegs (desc : FastElfCore.FastElfDesc)
    (baseSegs : List FastRegion) (inputs : AsmCore.Process.ProcessInputs)
    (staticLoEnd : Nat) : Option Arm64PartialFastState :=
  let top := inputs.init.stackTop.toNat
  let stackSize := inputs.init.stackSize
  if !checkLoadInputsPaths inputs ||
     !decide (top ≤ Arm64.USER_VA_LIMIT) ||
     !decide (stackSize ≤ top) then
    none
  else
    let stackBaseNat := top - stackSize
    if !decide (AsmCore.MMAP_MIN_ADDR ≤ staticLoEnd) ||
       !decide (desc.brkStart.toNat ≤ staticLoEnd) ||
       !decide (staticLoEnd ≤ stackBaseNat) ||
       !(desc.segments.all fun d => decide (d.start.toNat + d.regionSize ≤ staticLoEnd)) then
      none
    else
      Except.casesOn (motive := fun _ => Option Arm64PartialFastState)
        (AsmCore.Process.buildInitialStackFor Arm64.Process.arm64ElfCfg desc.shellImg inputs)
        (fun _ => none)
        fun pair =>
          let sp := pair.1
          let stackRegion := pair.2
          if !decide (stackBaseNat ≤ stackRegion.start.toNat) ||
             !decide (stackRegion.start.toNat + stackRegion.bytes.length ≤ top) then
            none
          else
            let stackBase := BitVec.ofNat 64 stackBaseNat
            let fmem := initElfStackFastMem baseSegs stackRegion stackBase stackSize
            let ffs := FastFs.init inputs
            let fs : Arm64FastState :=
              { regs         := R32.const 0#64
                vregs        := R32.const 0#128
                sp           := sp
                pc           := desc.entry
                pstate       := Arm64.PState.zero
                fpsr         := 0#32
                fpcr         := 0#32
                tpidrEl0     := 0#64
                dit          := false
                exclFails    := inputs.init.exclFails
                cpu          := cpuProfileOfAuxv inputs.init.auxv
                status       := .Running
                mem          := fmem
                fs           := ffs
                decCache     := DecCache.empty
                brkStart     := desc.brkStart
                brk          := desc.brkStart
                physMemAvail := inputs.init.physMemAvail
                trace        := []
                sigActions   := []
                sigAltStack  := {}
                sigMask      := inputs.init.initSigMask &&& ~~~0x40100#64
                sigPending   := 0#64
                trackCt      := false
                ctTrace?     := some [] }
            some (Arm64PartialFastState.ofConcrete fs staticLoEnd stackBaseNat false)

/-- Computably initialize an `Arm64PartialFastState` directly from a `FastElfDesc`, raw ELF bytes,
    `ProcessInputs`, and static gap boundary `staticLoEnd`, building lazy 1 KiB segment trees via
    `desc.toFastRegions elfBytes` and forcing their outer skeleton once via `forceFastRegions`. -/
@[expose] def initElfPartialState (desc : FastElfCore.FastElfDesc)
    (elfBytes : List (BitVec 8)) (inputs : AsmCore.Process.ProcessInputs)
    (staticLoEnd : Nat) : Option Arm64PartialFastState :=
  forceFastRegions (desc.toFastRegions elfBytes) fun baseSegs =>
    initElfPartialStateFromRegs desc baseSegs inputs staticLoEnd

private theorem buildInitialStackFor_eq_of_fields (cfg : AsmCore.Process.ElfArchConfig)
    {img₁ img₂ : AsmCore.Process.ElfImage} (inputs : AsmCore.Process.ProcessInputs)
    (hentry : img₁.entry = img₂.entry)
    (hphdr : img₁.phdrVaddr = img₂.phdrVaddr)
    (hphent : img₁.phent = img₂.phent)
    (hphnum : img₁.phnum = img₂.phnum)
    (hbrk : img₁.brkStart = img₂.brkStart) :
    AsmCore.Process.buildInitialStackFor cfg img₁ inputs =
      AsmCore.Process.buildInitialStackFor cfg img₂ inputs := by
  unfold AsmCore.Process.buildInitialStackFor
  simp only [hentry, hphdr, hphent, hphnum, hbrk]

private theorem loadCellAt_none_of_end_le {rs : List AsmCore.Snapshot.Region}
    {lo : Nat} {a : BitVec 64}
    (hall : ∀ r ∈ rs, r.start.toNat + r.bytes.length ≤ lo)
    (hlo : lo ≤ a.toNat) :
    AsmCore.Snapshot.loadCellAt rs a = none := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    have hr := hall r List.mem_cons_self
    have hge : r.start.toNat ≤ a.toNat := by omega
    have hnot_lt : ¬ ((a - r.start).toNat < r.bytes.length) := by
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hge)]
      omega
    simp only [AsmCore.Snapshot.loadCellAt, List.findSome?_cons, hnot_lt, ↓reduceDIte]
    exact ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem loadCellAt_stack_none_of_lt {stackRegion : AsmCore.Snapshot.Region}
    {stackBaseNat top : Nat} {a : BitVec 64}
    (htop : top ≤ Arm64.USER_VA_LIMIT)
    (hlo : stackBaseNat ≤ stackRegion.start.toNat)
    (hhi : stackRegion.start.toNat + stackRegion.bytes.length ≤ top)
    (ha : a.toNat < stackBaseNat) :
    AsmCore.Snapshot.loadCellAt [stackRegion] a = none := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hlt : a.toNat < stackRegion.start.toNat := by omega
  have hsub : (a - stackRegion.start).toNat = 2 ^ 64 - stackRegion.start.toNat + a.toNat := by
    rw [BitVec.toNat_sub]
    have ha_lt : a.toNat < 2 ^ 64 := a.isLt
    have hs_lt : stackRegion.start.toNat < 2 ^ 64 := stackRegion.start.isLt
    omega
  have hnot_lt : ¬ ((a - stackRegion.start).toNat < stackRegion.bytes.length) := by
    rw [hsub]
    unfold Arm64.USER_VA_LIMIT at htop
    omega
  simp only [AsmCore.Snapshot.loadCellAt, List.findSome?_cons, List.findSome?_nil, hnot_lt,
    ↓reduceDIte]

private theorem mapZero_cells_none_of_lt {m : AsmCore.Memory}
    {stackBaseNat stackSize top : Nat} {a : BitVec 64}
    (htop : top ≤ Arm64.USER_VA_LIMIT)
    (hsz : stackSize ≤ top)
    (hsb : stackBaseNat = top - stackSize)
    (hm : m.cells a = none)
    (ha : a.toNat < stackBaseNat) :
    (m.mapZero (BitVec.ofNat 64 stackBaseNat) stackSize).cells a = none := by
  have huv : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
  have hsb_toNat : (BitVec.ofNat 64 stackBaseNat).toNat = stackBaseNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hsub : (a - BitVec.ofNat 64 stackBaseNat).toNat = 2 ^ 64 - stackBaseNat + a.toNat := by
    rw [BitVec.toNat_sub, hsb_toNat]
    have ha_lt : a.toNat < 2 ^ 64 := a.isLt
    omega
  have hnot_lt : ¬ ((a - BitVec.ofNat 64 stackBaseNat).toNat < stackSize) := by
    rw [hsub]
    unfold Arm64.USER_VA_LIMIT at htop
    omega
  unfold AsmCore.Mem.mapZero
  have hperm : (m.perm a).mapped = false := by simp [AsmCore.Mem.perm, hm, Option.mapped]
  simp only [hperm, hnot_lt, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hm]

private theorem initElfPartialState_unpack
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd : Nat}
    {ps0 : Arm64PartialFastState}
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0) :
    let top := inputs.init.stackTop.toNat
    let stackSize := inputs.init.stackSize
    let stackBaseNat := top - stackSize
    checkLoadInputsPaths inputs = true ∧
    top ≤ Arm64.USER_VA_LIMIT ∧
    stackSize ≤ top ∧
    AsmCore.MMAP_MIN_ADDR ≤ staticLoEnd ∧
    desc.brkStart.toNat ≤ staticLoEnd ∧
    staticLoEnd ≤ stackBaseNat ∧
    (∀ d ∈ desc.segments, d.start.toNat + d.regionSize ≤ staticLoEnd) ∧
    ∃ sp stackRegion,
      AsmCore.Process.buildInitialStackFor Arm64.Process.arm64ElfCfg desc.shellImg inputs =
        .ok (sp, stackRegion) ∧
      stackBaseNat ≤ stackRegion.start.toNat ∧
      stackRegion.start.toNat + stackRegion.bytes.length ≤ top ∧
      ps0 = Arm64PartialFastState.ofConcrete
        { regs         := R32.const 0#64
          vregs        := R32.const 0#128
          sp           := sp
          pc           := desc.entry
          pstate       := Arm64.PState.zero
          fpsr         := 0#32
          fpcr         := 0#32
          tpidrEl0     := 0#64
          dit          := false
          exclFails    := inputs.init.exclFails
          cpu          := cpuProfileOfAuxv inputs.init.auxv
          status       := .Running
          mem          := initElfStackFastMem (desc.toFastRegions elfBytes) stackRegion
                            (BitVec.ofNat 64 stackBaseNat) stackSize
          fs           := FastFs.init inputs
          decCache     := DecCache.empty
          brkStart     := desc.brkStart
          brk          := desc.brkStart
          physMemAvail := inputs.init.physMemAvail
          trace        := []
          sigActions   := []
          sigAltStack  := {}
          sigMask      := inputs.init.initSigMask &&& ~~~0x40100#64
          sigPending   := 0#64
          trackCt      := false
          ctTrace?     := some [] }
        staticLoEnd stackBaseNat false := by
  unfold initElfPartialState initElfPartialStateFromRegs at hinit
  simp only [forceFastRegions_eq] at hinit
  by_cases hc1 : (!checkLoadInputsPaths inputs ||
      !decide (inputs.init.stackTop.toNat ≤ Arm64.USER_VA_LIMIT) ||
      !decide (inputs.init.stackSize ≤ inputs.init.stackTop.toNat)) = true
  · simp only [hc1, ↓reduceIte] at hinit; cases hinit
  have hc1F := Bool.eq_false_iff.mpr hc1
  simp only [hc1F, Bool.false_eq_true, ↓reduceIte] at hinit
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hc1F
  obtain ⟨⟨hpaths, htop⟩, hsz⟩ := hc1F
  by_cases hc2 : (!decide (AsmCore.MMAP_MIN_ADDR ≤ staticLoEnd) ||
      !decide (desc.brkStart.toNat ≤ staticLoEnd) ||
      !decide (staticLoEnd ≤ inputs.init.stackTop.toNat - inputs.init.stackSize) ||
      !(desc.segments.all fun d => decide (d.start.toNat + d.regionSize ≤ staticLoEnd))) = true
  · simp only [hc2, ↓reduceIte] at hinit; cases hinit
  have hc2F := Bool.eq_false_iff.mpr hc2
  simp only [hc2F, Bool.false_eq_true, ↓reduceIte] at hinit
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, List.all_eq_true] at hc2F
  obtain ⟨⟨⟨hmin, hbrk⟩, hlo⟩, hsegs⟩ := hc2F
  cases hb : AsmCore.Process.buildInitialStackFor Arm64.Process.arm64ElfCfg desc.shellImg inputs with
  | error _ => rw [hb] at hinit; cases hinit
  | ok pair =>
    rcases pair with ⟨sp, stackRegion⟩
    rw [hb] at hinit
    dsimp only at hinit
    by_cases hc3 : (!decide (inputs.init.stackTop.toNat - inputs.init.stackSize ≤ stackRegion.start.toNat) ||
        !decide (stackRegion.start.toNat + stackRegion.bytes.length ≤ inputs.init.stackTop.toNat)) = true
    · simp only [hc3, ↓reduceIte] at hinit; cases hinit
    have hc3F := Bool.eq_false_iff.mpr hc3
    simp only [hc3F, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hinit
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hc3F
    obtain ⟨hsr_lo, hsr_hi⟩ := hc3F
    exact ⟨hpaths, htop, hsz, hmin, hbrk, hlo, hsegs, sp, stackRegion, rfl, hsr_lo, hsr_hi, hinit.symm⟩

/-- Soundness of `initElfPartialState` against `Arm64.Process.ElfImage.loadState` for any
    relocation map `ρ`. -/
theorem initElfPartialState_agrees_any {ρ : Nat → BitVec 64}
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {img : AsmCore.Process.ElfImage} {inputs : AsmCore.Process.ProcessInputs}
    {cpu : Arm64.CpuProfile}
    {staticLoEnd : Nat} {s0 : Arm64.State} {ps0 : Arm64PartialFastState}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hparse : Arm64.Process.ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hauxv : cpu.AuxvConsistent inputs.init.auxv := by first | assumption | decide) :
    ps0.Agrees ρ s0 := by
  obtain ⟨hpaths, htop, hsz, hmin, hbrk, hlo, hsegs, sp, stackRegion, hb_desc, hsr_lo, hsr_hi, hps0⟩ :=
    initElfPartialState_unpack hinit
  have hfields := desc.fields_eq_of_parseFor hc hparse
  obtain ⟨hentry, hphdr, hphent, hphnum, hbrkStart, hseg_eq⟩ := hfields
  have hb_img : Arm64.Process.buildInitialStack img inputs = .ok (sp, stackRegion) := by
    unfold Arm64.Process.buildInitialStack
    rw [buildInitialStackFor_eq_of_fields Arm64.Process.arm64ElfCfg (img₂ := desc.shellImg) inputs
      hentry hphdr hphent hphnum hbrkStart]
    exact hb_desc
  have hload_copy := hload
  unfold AsmCore.Process.ElfImage.loadState at hload_copy
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload_copy
  by_cases hwf : (!img.WellFormed) = true
  · simp [hwf] at hload_copy
  simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hload_copy
  by_cases hdirs : (inputs.dirs.any fun d => AsmCore.hasLeadingSlash d || AsmCore.hasDotDot d) = true
  · simp [hdirs] at hload_copy
  simp only [hdirs, Bool.false_eq_true, ↓reduceIte] at hload_copy
  by_cases hfiles : (inputs.files.any fun (p, bs) =>
      AsmCore.hasLeadingSlash p || AsmCore.hasDotDot p ||
        !decide (bs.length ≤ AsmCore.MAX_LFS_FILESIZE)) = true
  · simp [hfiles] at hload_copy
  have hrlim : inputs.init.rlimits = {} := by
    unfold checkLoadInputsPaths at hpaths
    simp only [Bool.and_eq_true] at hpaths
    cases hrl : inputs.init.rlimits with
    | mk a d f =>
      have h1 := hpaths.2.1.1; have h2 := hpaths.2.1.2; have h3 := hpaths.2.2
      rw [hrl] at h1 h2 h3
      cases a <;> cases d <;> cases f <;> simp at h1 h2 h3
      rfl
  simp only [hfiles, Bool.false_eq_true, ↓reduceIte, hb_img, hrlim,
    Option.isSome_none, Except.ok.injEq] at hload_copy
  subst hload_copy
  rw [hps0]
  have hbounds := FastElfDesc.boundsOk_of_fastCheckElfDescFor hc
  have hseg_end : ∀ r ∈ img.segments, r.start.toNat + r.bytes.length ≤ staticLoEnd := by
    intro r hr
    rw [hseg_eq] at hr
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hr
    change d.start.toNat + (d.toBytes elfBytes).length ≤ staticLoEnd
    rw [FastSegDesc.toBytes_length_of_boundsOk (hbounds d hd)]
    exact hsegs d hd
  have hgap : ∀ a : BitVec 64,
      staticLoEnd ≤ a.toNat →
      a.toNat < inputs.init.stackTop.toNat - inputs.init.stackSize →
      ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
        (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize))
        inputs.init.stackSize).cells a = none := by
    intro a ha_lo ha_hi
    refine mapZero_cells_none_of_lt htop hsz rfl ?_ ha_hi
    change AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion]) a = none
    rw [Snapshot.loadCellAt_append, loadCellAt_none_of_end_le hseg_end ha_lo,
      loadCellAt_stack_none_of_lt htop hsr_lo hsr_hi ha_hi]
  have hva : AtomSep.UserVaMappedMem
      ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
        (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize))
        inputs.init.stackSize) :=
    AtomSep.elf_loadState_userVaMapped htop hload
  have hmem_ag :
      (initElfStackFastMem (desc.toFastRegions elfBytes) stackRegion
        (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize))
        inputs.init.stackSize).Agrees
      ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
        (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize))
        inputs.init.stackSize) :=
    initElfStackFastMem_agrees_of_fastCheck hc hparse stackRegion
      (BitVec.ofNat 64 (inputs.init.stackTop.toNat - inputs.init.stackSize))
      inputs.init.stackSize
  refine Arm64PartialFastState.agrees_ofConcrete
    (hstatus := rfl)
    (hpc := hentry)
    (hsp := rfl)
    (htp := rfl)
    (hdit := rfl)
    (hexcl := rfl)
    (hpstate := rfl)
    (hfpsr := rfl)
    (hgprs := fun i _ => by simp [Arm64.RegFile.read, Arm64.RegFile.empty, R32.get_const])
    (hvregs := fun i => by simp [Arm64.VRegFile.read, Arm64.VRegFile.empty, R32.get_const])
    (hfs := FastFs.init_agrees inputs)
    (hbrkStart := hbrkStart)
    (hbrk := hbrkStart)
    (hphys := rfl)
    (htrace := rfl)
    (hsigAct := fun _ => rfl)
    (hsigAlt := rfl)
    (hsigMask := rfl)
    (hsigPend := rfl)
    (hsigInv := ⟨by change (0#64 &&& ~~~(inputs.init.initSigMask &&& ~~~0x40100#64)) = 0#64
                    exact BitVec.zero_and,
                 by change (0#64 &&& ~~~Arm64.SIGABRT_BIT) = 0#64; decide,
                 rfl⟩)
    (hva := hva)
    (hmem := hmem_ag)
    (hmin := hmin)
    (hlo := hlo)
    (hhi := Nat.le_trans (Nat.sub_le _ _) htop)
    (hgap := hgap)
    (hpermSound := initElfStackFastMem_permSound _ _ _ _)
    (hnoLazy := initElfStackFastMem_noLazyFree _ _ _ _)
    (hdc := DecCache.inv_empty _)
    (hbrkBounds := ⟨Nat.le_refl _, hbrk⟩)
    (hicache := AtomSep.loadState_icache_of_eq hload rfl)
    (hfpcr := rfl)
    (hcpuFeat := cpuProfileFeatEq_of_auxvConsistent hauxv)
    (hnoStack := fun a ha => by
      dsimp only
      simp only [decide_eq_false_iff_not, not_and]
      intro hge; omega)

/-- Soundness of `initElfPartialState` against `Arm64.Process.ElfImage.loadState` at the initial
    zero placement map `fun _ => 0#64`. -/
theorem initElfPartialState_agrees
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {img : AsmCore.Process.ElfImage} {inputs : AsmCore.Process.ProcessInputs}
    {cpu : Arm64.CpuProfile}
    {staticLoEnd : Nat} {s0 : Arm64.State} {ps0 : Arm64PartialFastState}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hparse : Arm64.Process.ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hauxv : cpu.AuxvConsistent inputs.init.auxv := by first | assumption | decide) :
    ps0.Agrees (fun _ => 0#64) s0 :=
  initElfPartialState_agrees_any hc hparse hload hinit hauxv

/-- Every state produced by `initElfPartialState` starts with empty `guardedStatic = []`. -/
theorem initElfPartialState_guardedStatic
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd : Nat}
    {ps0 : Arm64PartialFastState}
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0) :
    ps0.guardedStatic = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hps0⟩ := initElfPartialState_unpack hinit
  rw [hps0]; rfl

/-- Every state produced by `initElfPartialState` starts with `exclMon = false`. -/
theorem initElfPartialState_exclMon
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd : Nat}
    {ps0 : Arm64PartialFastState}
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0) :
    ps0.exclMon = false := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hps0⟩ := initElfPartialState_unpack hinit
  rw [hps0]; rfl

/-- Every state produced by `initElfPartialState` trivially satisfies `GuardedStaticMapped`. -/
theorem initElfPartialState_guardedStaticMapped
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd : Nat}
    {ps0 : Arm64PartialFastState}
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0) :
    GuardedStaticMapped ps0 := by
  intro p hp
  rw [initElfPartialState_guardedStatic hinit] at hp
  cases hp

/-- Whenever `fastCheckElfDescFor` and `initElfPartialState` succeed, `img.loadState inputs`
    automatically succeeds with an initial architectural state `s0` satisfying
    `ps0.Agrees (fun _ => 0#64) s0`. -/
theorem initElfPartialState_exists_loadState
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {img : AsmCore.Process.ElfImage} {inputs : AsmCore.Process.ProcessInputs}
    {cpu : Arm64.CpuProfile}
    {staticLoEnd : Nat} {ps0 : Arm64PartialFastState}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hparse : Arm64.Process.ElfImage.parse elfBytes = .ok img)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hauxv : cpu.AuxvConsistent inputs.init.auxv := by first | assumption | decide) :
    ∃ s0 : Arm64.State, img.loadState inputs cpu = .ok s0 ∧ ps0.Agrees (fun _ => 0#64) s0 := by
  obtain ⟨img', hparse', _, _, _, _, _, hwf', _⟩ :=
    FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor hc
  have himg_eq : img = img' := by
    have h1 : AsmCore.Process.ElfImage.parseFor Arm64.Process.arm64ElfCfg elfBytes = .ok img := hparse
    rw [hparse'] at h1
    injection h1 with h
    exact h.symm
  subst himg_eq
  obtain ⟨hpaths, _, _, _, _, _, _, sp, stackRegion, hb_desc, _, _, _⟩ :=
    initElfPartialState_unpack hinit
  have hfields := desc.fields_eq_of_parseFor hc hparse
  obtain ⟨hentry, hphdr, hphent, hphnum, hbrkStart, _⟩ := hfields
  have hb_img : Arm64.Process.buildInitialStack img inputs = .ok (sp, stackRegion) := by
    unfold Arm64.Process.buildInitialStack
    rw [buildInitialStackFor_eq_of_fields Arm64.Process.arm64ElfCfg (img₂ := desc.shellImg) inputs
      hentry hphdr hphent hphnum hbrkStart]
    exact hb_desc
  unfold checkLoadInputsPaths at hpaths
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpaths
  obtain ⟨⟨hdirs_f, hfiles_f⟩, ⟨hAs, hData⟩, hFsize⟩ := hpaths
  have hrlim : inputs.init.rlimits = {} := by
    cases hrl : inputs.init.rlimits with
    | mk a d f =>
      rw [hrl] at hAs hData hFsize
      cases a <;> cases d <;> cases f <;> simp at hAs hData hFsize
      rfl
  have hwf_img : img.WellFormed = true := hwf'
  let ptLoadBytes := img.segments.foldl (fun acc r => acc + r.bytes.length) 0
  let ptLoadDataBytes := img.segments.foldl (fun acc r => if r.perm.w then acc + r.bytes.length else acc) 0
  let initStackMapped := AsmCore.Process.initialMappedStackBytes inputs sp.toNat
  let stackLo := inputs.init.stackTop.toNat - inputs.init.stackSize
  let s0 : Arm64.State :=
    let stackBase := BitVec.ofNat 64 stackLo
    let baseMem : AsmCore.Memory := ⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩
    let mem := baseMem.mapZero stackBase inputs.init.stackSize
    { regs         := Arm64.RegFile.empty
      vregs        := Arm64.VRegFile.empty
      sp           := sp
      pc           := img.entry
      pstate       := Arm64.PState.zero
      mem          := mem
      tpidrEl0     := 0#64
      tbi0         := true
      exclFails    := inputs.init.exclFails
      cpu          := cpu
      sve          := Arm64.SveState.ofVlLen cpu.sveVl.toVlLen
      status       := .Running
      os           := {
        brkStart     := img.brkStart
        brk          := img.brkStart
        physMemAvail := inputs.init.physMemAvail
        rlimits      := {}
        totalVm      := ptLoadBytes + initStackMapped
        dataVm       := ptLoadDataBytes
        dataSegBytes := ptLoadDataBytes
        isStackByte  := fun a => decide (stackLo ≤ a.toNat ∧ a.toNat < inputs.init.stackTop.toNat)
        initStackFloor := inputs.init.stackTop.toNat - initStackMapped
        fs           := AsmCore.Process.initFsState inputs
        trace        := []
        sigMask      := inputs.init.initSigMask &&& ~~~0x40100#64
        sigPending   := 0#64
      } }
  have hload : img.loadState inputs cpu = .ok s0 := by
    unfold AsmCore.Process.ElfImage.loadState
    simp only [Bind.bind, Pure.pure, Except.bind, Except.pure, hwf_img, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, hdirs_f, hfiles_f, hb_img, hrlim, Option.isSome_none]
    rfl
  exact ⟨s0, hload, initElfPartialState_agrees hc hparse hload hinit hauxv⟩

/-! ## 5. Observable Outcome Bridge, Hook Composition, & Whole-Binary `ElfRunsTo` Theorems -/

/-- Decidable check that `st` is a normal or signal-terminated `ExecStatus` (`.Exited` or
    `.Signaled`). -/
@[expose] def isTerminatedStatus : AsmCore.ExecStatus → Bool
  | .Exited _ => true
  | .Signaled _ => true
  | _ => false

/-- Observable `ProcessOutcome` characterization guaranteed by `ps.Agrees ρ sf` whenever `ps` has
    terminated (`.Exited` or `.Signaled`), connecting `FastFs` checkers (`stdoutBytes`,
    `stderrBytes`, `checkFile`, `matchesFiles`) directly to `out`. -/
@[expose] def FastOutcomeAgrees (ps : Arm64PartialFastState)
    (out : AsmCore.Process.ProcessOutcome) : Prop :=
  out.stdout = FastFs.stdoutBytes ps.fs.trace ∧
  out.stderr = FastFs.stderrBytes ps.fs.trace ∧
  ps.fs.fs.Agrees out.fs ∧
  (∀ code, ps.fs.status = .Exited code → out.exitCode = code ∧ out.signal = none) ∧
  (∀ sig, ps.fs.status = .Signaled sig →
    out.exitCode = BitVec.ofNat 64 (128 + sig.toNat) ∧ out.signal = some sig.toNat)

namespace FastOutcomeAgrees

theorem stdout_eq {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    (h : FastOutcomeAgrees ps out) :
    out.stdout = FastFs.stdoutBytes ps.fs.trace := h.1

theorem stderr_eq {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    (h : FastOutcomeAgrees ps out) :
    out.stderr = FastFs.stderrBytes ps.fs.trace := h.2.1

theorem fs_agrees {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    (h : FastOutcomeAgrees ps out) :
    ps.fs.fs.Agrees out.fs := h.2.2.1

theorem exitCode_of_exited {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {code : BitVec 64} (h : FastOutcomeAgrees ps out) (he : ps.fs.status = .Exited code) :
    out.exitCode = code ∧ out.signal = none := h.2.2.2.1 code he

theorem exitCode_of_signaled {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {sig : BitVec 7} (h : FastOutcomeAgrees ps out) (hs : ps.fs.status = .Signaled sig) :
    out.exitCode = BitVec.ofNat 64 (128 + sig.toNat) ∧ out.signal = some sig.toNat :=
  h.2.2.2.2 sig hs

theorem checkStdout_sound {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {expected : List (BitVec 8)} (h : FastOutcomeAgrees ps out)
    (hchk : FastFs.checkStdout ps.fs.trace expected = true) :
    out.stdout = expected := by
  rw [h.1]
  exact eq_of_beq hchk

theorem checkStderr_sound {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {expected : List (BitVec 8)} (h : FastOutcomeAgrees ps out)
    (hchk : FastFs.checkStderr ps.fs.trace expected = true) :
    out.stderr = expected := by
  rw [h.2.1]
  exact eq_of_beq hchk

theorem checkStderrIn_sound {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {allowed : List (List (BitVec 8))} (h : FastOutcomeAgrees ps out)
    (hchk : FastFs.checkStderrIn ps.fs.trace allowed = true) :
    out.stderr ∈ allowed := by
  rw [h.2.1]
  exact List.contains_iff_mem.mp hchk

theorem checkFile_sound {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {path : String} {expected : Option (List (BitVec 8))} (h : FastOutcomeAgrees ps out)
    (hchk : ps.fs.fs.checkFile path expected = true) :
    out.fileBytes? path = expected :=
  FastFs.checkFile_outcome_sound h.2.2.1 hchk

theorem matchesFiles_sound {ps : Arm64PartialFastState} {out : AsmCore.Process.ProcessOutcome}
    {expected : List (String × List (BitVec 8))} (h : FastOutcomeAgrees ps out)
    (hm : ps.fs.fs.matchesFiles expected = true) (path : String) :
    out.fileBytes? path =
      FastFs.optEntryBytes? ((AsmCore.Process.initFsState { files := expected }).files path) :=
  FastFs.matchesFiles_outcome_sound h.2.2.1 hm path

theorem matchesFilesExcluding_sound {ps : Arm64PartialFastState}
    {out : AsmCore.Process.ProcessOutcome}
    {excluded : List String} {expected : List (String × List (BitVec 8))}
    (h : FastOutcomeAgrees ps out)
    (hm : ps.fs.fs.matchesFilesExcluding excluded expected = true) (path : String) :
    (if (excluded.map AsmCore.normalizePath).contains (AsmCore.normalizePath path) then none
     else out.fileBytes? path) =
      (if (excluded.map AsmCore.normalizePath).contains (AsmCore.normalizePath path) then none
       else FastFs.optEntryBytes?
         ((AsmCore.Process.initFsState { files := expected }).files path)) :=
  FastFs.matchesFilesExcluding_outcome_sound h.2.2.1 hm path

theorem matchesFilesExcluding_of_not_excluded {ps : Arm64PartialFastState}
    {out : AsmCore.Process.ProcessOutcome}
    {excluded : List String} {expected : List (String × List (BitVec 8))}
    (h : FastOutcomeAgrees ps out)
    (hm : ps.fs.fs.matchesFilesExcluding excluded expected = true)
    {path : String}
    (hnot : (excluded.map AsmCore.normalizePath).contains (AsmCore.normalizePath path) = false) :
    out.fileBytes? path =
      FastFs.optEntryBytes? ((AsmCore.Process.initFsState { files := expected }).files path) :=
  FastFs.matchesFilesExcluding_outcome_of_not_excluded h.2.2.1 hm hnot

end FastOutcomeAgrees

private theorem exists_terminatedOutcome_of_agrees {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {sf : Arm64.State}
    (hag : ps.Agrees ρ sf)
    (hterm : isTerminatedStatus ps.fs.status = true) :
    ∃ out : AsmCore.Process.ProcessOutcome,
      Arm64.Process.SingleProcessTerminatedOutcome sf out ∧ FastOutcomeAgrees ps out := by
  cases hst : ps.fs.status with
  | Exited code =>
    refine ⟨AsmCore.Process.ProcessOutcome.ofOsState code sf.os,
      Or.inl ⟨code, hag.status.trans hst, rfl⟩, ?_⟩
    refine ⟨?_, ?_, hag.fs, ?_, ?_⟩
    · simp [AsmCore.Process.ProcessOutcome.ofOsState, hag.trace, FastFs.stdoutBytes_eq_traceStreamBytes]
    · simp [AsmCore.Process.ProcessOutcome.ofOsState, hag.trace, FastFs.stderrBytes_eq_traceStreamBytes]
    · intro c hc
      rw [hst] at hc; injection hc with hc; subst hc
      exact ⟨rfl, rfl⟩
    · intro sig hs; rw [hst] at hs; cases hs
  | Signaled sig =>
    refine ⟨AsmCore.Process.ProcessOutcome.ofOsSignal sig sf.os,
      Or.inr ⟨sig, hag.status.trans hst, rfl⟩, ?_⟩
    refine ⟨?_, ?_, hag.fs, ?_, ?_⟩
    · simp [AsmCore.Process.ProcessOutcome.ofOsSignal, hag.trace, FastFs.stdoutBytes_eq_traceStreamBytes]
    · simp [AsmCore.Process.ProcessOutcome.ofOsSignal, hag.trace, FastFs.stderrBytes_eq_traceStreamBytes]
    · intro c hc; rw [hst] at hc; cases hc
    · intro s' hs
      rw [hst] at hs; injection hs with hs; subst hs
      exact ⟨rfl, rfl⟩
  | _ => rw [hst] at hterm; cases hterm

/-! ### Static `Perm.rx` Non-LL/SC / Non-SVE Checker (`fastCheckNoLlscOrSveRx`) -/

/-- Check that a 32-bit instruction word matches none of the `STXR`, `STXP`, or SVE encoding spaces. -/
@[expose, inline] def wordIsNoLlscOrSve (w : BitVec 32) : Bool :=
  ((w &&& 0x3fe07c00#32) != 0x08007c00#32) &&
  ((w &&& 0xbfe00000#32) != 0x88200000#32) &&
  ((w &&& 0x1e000000#32) != 0x04000000#32)

/-- Scan consecutive 4-byte little-endian words of `bs` (treating a short tail as zero-padded to 4
    bytes) and confirm every word satisfies `wordIsNoLlscOrSve`. -/
@[expose] def checkBytesNoLlscOrSve : List (BitVec 8) → Bool
  | [] => true
  | [b0] => wordIsNoLlscOrSve ((0#8 : BitVec 8) ++ (0#8 : BitVec 8) ++ (0#8 : BitVec 8) ++ b0)
  | [b0, b1] => wordIsNoLlscOrSve ((0#8 : BitVec 8) ++ (0#8 : BitVec 8) ++ b1 ++ b0)
  | [b0, b1, b2] => wordIsNoLlscOrSve ((0#8 : BitVec 8) ++ b2 ++ b1 ++ b0)
  | b0 :: b1 :: b2 :: b3 :: rest =>
    wordIsNoLlscOrSve (b3 ++ b2 ++ b1 ++ b0) && checkBytesNoLlscOrSve rest

/-- Check segment alignment and (for executable segments) W^X + `checkBytesNoLlscOrSve`. -/
@[expose] def checkSegNoLlscOrSve (elfBytes : List (BitVec 8)) (d : FastElfCore.FastSegDesc) : Bool :=
  (d.start.toNat % 4 == 0) &&
  (d.regionSize % 4 == 0) &&
  decide (d.start.toNat + d.regionSize ≤ 2 ^ 64) &&
  if d.perm.x then
    d.perm.frozen &&
    checkBytesNoLlscOrSve ((elfBytes.drop d.fileStart).take d.fileLen)
  else true

/-- Kernel-reducible check certifying `MemNoLlscOrSveRx` for any ELF loaded from `desc`. -/
@[expose] def fastCheckNoLlscOrSveRx (desc : FastElfCore.FastElfDesc)
    (elfBytes : List (BitVec 8)) : Bool :=
  desc.segments.all (checkSegNoLlscOrSve elfBytes)

private theorem wordIsNoLlscOrSve_zero :
    wordIsNoLlscOrSve ((0#8 : BitVec 8) ++ (0#8 : BitVec 8) ++ (0#8 : BitVec 8) ++ (0#8 : BitVec 8)) = true := by
  decide

private theorem getElem_append_replicate_zero (bs : List (BitVec 8)) (pad idx : Nat)
    (h : idx < (bs ++ List.replicate pad 0#8).length) :
    (bs ++ List.replicate pad 0#8)[idx]'h = bs.getD idx 0#8 := by
  by_cases hlt : idx < bs.length
  · rw [List.getElem_append_left hlt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl
  · rw [List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_replicate,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
    rfl

private theorem checkBytesNoLlscOrSve_sound :
    ∀ (bs : List (BitVec 8)) (k : Nat),
      checkBytesNoLlscOrSve bs = true →
      wordIsNoLlscOrSve
        (bs.getD (4 * k + 3) 0#8 ++ bs.getD (4 * k + 2) 0#8 ++
         bs.getD (4 * k + 1) 0#8 ++ bs.getD (4 * k) 0#8) = true
  | [], k, _ => by
    simp only [List.getD, List.getElem?_nil, Option.getD_none]
    exact wordIsNoLlscOrSve_zero
  | [b0], k, h => by
    cases k with
    | zero => simpa [checkBytesNoLlscOrSve, List.getD] using h
    | succ k' =>
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show [b0].length ≤ 4 * (k' + 1) by simp; omega),
        List.getElem?_eq_none (show [b0].length ≤ 4 * (k' + 1) + 1 by simp),
        List.getElem?_eq_none (show [b0].length ≤ 4 * (k' + 1) + 2 by simp),
        List.getElem?_eq_none (show [b0].length ≤ 4 * (k' + 1) + 3 by simp),
        Option.getD_none]
      exact wordIsNoLlscOrSve_zero
  | [b0, b1], k, h => by
    cases k with
    | zero => simpa [checkBytesNoLlscOrSve, List.getD] using h
    | succ k' =>
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show [b0, b1].length ≤ 4 * (k' + 1) by simp; omega),
        List.getElem?_eq_none (show [b0, b1].length ≤ 4 * (k' + 1) + 1 by simp; omega),
        List.getElem?_eq_none (show [b0, b1].length ≤ 4 * (k' + 1) + 2 by simp),
        List.getElem?_eq_none (show [b0, b1].length ≤ 4 * (k' + 1) + 3 by simp),
        Option.getD_none]
      exact wordIsNoLlscOrSve_zero
  | [b0, b1, b2], k, h => by
    cases k with
    | zero => simpa [checkBytesNoLlscOrSve, List.getD] using h
    | succ k' =>
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (show [b0, b1, b2].length ≤ 4 * (k' + 1) by simp; omega),
        List.getElem?_eq_none (show [b0, b1, b2].length ≤ 4 * (k' + 1) + 1 by simp; omega),
        List.getElem?_eq_none (show [b0, b1, b2].length ≤ 4 * (k' + 1) + 2 by simp; omega),
        List.getElem?_eq_none (show [b0, b1, b2].length ≤ 4 * (k' + 1) + 3 by simp),
        Option.getD_none]
      exact wordIsNoLlscOrSve_zero
  | b0 :: b1 :: b2 :: b3 :: rest, k, h => by
    unfold checkBytesNoLlscOrSve at h
    simp only [Bool.and_eq_true] at h
    cases k with
    | zero => simpa [List.getD] using h.1
    | succ k' =>
      have ih := checkBytesNoLlscOrSve_sound rest k' h.2
      have heq0 : (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k' + 1)) 0#8 = rest.getD (4 * k') 0#8 := by
        simp [List.getD, show 4 * (k' + 1) = 4 * k' + 4 by omega]
      have heq1 : (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k' + 1) + 1) 0#8 = rest.getD (4 * k' + 1) 0#8 := by
        simp [List.getD, show 4 * (k' + 1) + 1 = (4 * k' + 1) + 4 by omega]
      have heq2 : (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k' + 1) + 2) 0#8 = rest.getD (4 * k' + 2) 0#8 := by
        simp [List.getD, show 4 * (k' + 1) + 2 = (4 * k' + 2) + 4 by omega]
      have heq3 : (b0 :: b1 :: b2 :: b3 :: rest).getD (4 * (k' + 1) + 3) 0#8 = rest.getD (4 * k' + 3) 0#8 := by
        simp [List.getD, show 4 * (k' + 1) + 3 = (4 * k' + 3) + 4 by omega]
      rw [heq0, heq1, heq2, heq3]
      exact ih

private theorem aligned_offset_in_seg {pc start : BitVec 64} {len : Nat}
    (hpc4 : pc.toNat % 4 = 0) (hs4 : start.toNat % 4 = 0) (hlen4 : len % 4 = 0)
    (_hnoWrap : start.toNat + len ≤ 2 ^ 64) :
    ((pc - start).toNat < len →
      (pc - start).toNat % 4 = 0 ∧
      ∀ k, k < 4 → (pc + BitVec.ofNat 64 k - start).toNat = (pc - start).toNat + k ∧
        (pc + BitVec.ofNat 64 k - start).toNat < len) ∧
    (¬ (pc - start).toNat < len →
      ∀ k, k < 4 → ¬ (pc + BitVec.ofNat 64 k - start).toNat < len) := by
  have hpc_lt : pc.toNat < 2 ^ 64 := pc.isLt
  have hs_lt : start.toNat < 2 ^ 64 := start.isLt
  have hmod : (pc - start).toNat =
      if start.toNat ≤ pc.toNat then pc.toNat - start.toNat
      else 2 ^ 64 - start.toNat + pc.toNat := by
    rw [BitVec.toNat_sub]
    by_cases hle : start.toNat ≤ pc.toNat
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte]; omega
  have hmod4 : (pc - start).toNat % 4 = 0 := by
    rw [hmod]; split <;> omega
  have hsub_add : ∀ k, k < 4 → (pc + BitVec.ofNat 64 k - start).toNat = (pc - start).toNat + k := by
    intro k hk
    have hpc_k : (pc + BitVec.ofNat 64 k).toNat = pc.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
      rw [this]
      exact Nat.mod_eq_of_lt (by omega)
    rw [BitVec.toNat_sub, hpc_k, hmod]
    by_cases hle : start.toNat ≤ pc.toNat
    · simp only [hle, ↓reduceIte]; omega
    · simp only [hle, ↓reduceIte]; omega
  refine ⟨fun hlt => ⟨hmod4, fun k hk => ⟨hsub_add k hk, by rw [hsub_add k hk]; omega⟩⟩,
    fun hge k hk => by rw [hsub_add k hk]; omega⟩

private theorem loadCellAt_cons (r : AsmCore.Snapshot.Region) (rs : List AsmCore.Snapshot.Region) (a : BitVec 64) :
    AsmCore.Snapshot.loadCellAt (r :: rs) a =
      if h : (a - r.start).toNat < r.bytes.length then
        some (some (r.perm, { lazyFree := false, anon := if (a - r.start).toNat < r.nonAnonLen then false else true }),
          r.bytes[(a - r.start).toNat]'h)
      else AsmCore.Snapshot.loadCellAt rs a := by
  unfold AsmCore.Snapshot.loadCellAt
  rw [List.findSome?_cons]
  dsimp only
  by_cases h : (a - r.start).toNat < r.bytes.length
  · simp only [h, ↓reduceDIte]
  · simp only [h, ↓reduceDIte]

private theorem loadCellAt_append (rs1 rs2 : List AsmCore.Snapshot.Region) (a : BitVec 64) :
    AsmCore.Snapshot.loadCellAt (rs1 ++ rs2) a =
      (AsmCore.Snapshot.loadCellAt rs1 a).or (AsmCore.Snapshot.loadCellAt rs2 a) := by
  unfold AsmCore.Snapshot.loadCellAt
  exact List.findSome?_append

private theorem loadCellAt_seg_x_frozen {elfBytes : List (BitVec 8)}
    {ds : List FastElfCore.FastSegDesc}
    (hall : ∀ d ∈ ds, checkSegNoLlscOrSve elfBytes d = true)
    (a : BitVec 64)
    (hx : (AsmCore.Mem.perm ⟨AsmCore.Snapshot.loadCellAt (ds.map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ a).x = true) :
    (AsmCore.Mem.perm ⟨AsmCore.Snapshot.loadCellAt (ds.map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ a).frozen = true := by
  induction ds with
  | nil => simp [AsmCore.Snapshot.loadCellAt, AsmCore.Mem.perm] at hx
  | cons d rest ih =>
    simp only [List.map_cons] at hx ⊢
    by_cases hlt : (a - (d.toRegion elfBytes).start).toNat < (d.toRegion elfBytes).bytes.length
    · have hc := loadCellAt_cons (d.toRegion elfBytes) (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes)) a
      simp only [hlt, ↓reduceDIte] at hc
      have hd := hall d (List.Mem.head _)
      simp only [AsmCore.Mem.perm, hc, Option.x] at hx
      simp only [FastElfCore.FastSegDesc.toRegion] at hx
      simp only [checkSegNoLlscOrSve, Bool.and_eq_true] at hd
      have hbody := hd.2
      simp only [hx, ↓reduceIte, Bool.and_eq_true] at hbody
      simp only [AsmCore.Mem.perm, hc, Option.frozen]
      exact hbody.1
    · have hc := loadCellAt_cons (d.toRegion elfBytes) (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes)) a
      simp only [hlt, ↓reduceDIte] at hc
      simp only [AsmCore.Mem.perm, hc] at hx ⊢
      exact ih (fun d' hd' => hall d' (List.mem_cons_of_mem _ hd')) hx

private theorem loadCellAt_seg_word_noLlsc {elfBytes : List (BitVec 8)}
    {ds : List FastElfCore.FastSegDesc}
    (hbounds : ∀ d ∈ ds, d.fileStart + d.fileLen ≤ elfBytes.length ∧ d.fileLen + d.padLen = d.regionSize)
    (hall : ∀ d ∈ ds, checkSegNoLlscOrSve elfBytes d = true)
    {pc : BitVec 64} (hpc4 : pc.toNat % 4 = 0)
    (hx0 : (AsmCore.Mem.perm ⟨AsmCore.Snapshot.loadCellAt (ds.map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ pc).x = true) :
    wordIsNoLlscOrSve
      (AsmCore.Mem.read32 ⟨AsmCore.Snapshot.loadCellAt (ds.map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ pc) = true := by
  induction ds with
  | nil => simp [AsmCore.Snapshot.loadCellAt, AsmCore.Mem.perm] at hx0
  | cons d rest ih =>
    have hd := hall d (List.Mem.head _)
    have hdb := hbounds d (List.Mem.head _)
    have hd_len : (d.toRegion elfBytes).bytes.length = d.regionSize :=
      FastElfCore.FastSegDesc.toBytes_length_of_boundsOk hdb
    simp only [checkSegNoLlscOrSve, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    obtain ⟨⟨⟨hs4, hlen4⟩, hnoWrap⟩, hbody⟩ := hd
    have hal := aligned_offset_in_seg (pc := pc) (start := d.start) (len := d.regionSize) hpc4 hs4 hlen4 hnoWrap
    by_cases hin : (pc - d.start).toNat < d.regionSize
    · obtain ⟨hmod4, hallk⟩ := hal.1 hin
      have hx_d : d.perm.x = true := by
        have hlt0 : (pc - (d.toRegion elfBytes).start).toNat < (d.toRegion elfBytes).bytes.length := by
          rw [hd_len]; exact hin
        have hc0 := loadCellAt_cons (d.toRegion elfBytes) (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes)) pc
        simp only [hlt0, ↓reduceDIte] at hc0
        have hx' := hx0
        simp only [List.map_cons, AsmCore.Mem.perm, hc0, Option.x] at hx'
        simpa [FastElfCore.FastSegDesc.toRegion] using hx'
      simp only [hx_d, ↓reduceIte, Bool.and_eq_true] at hbody
      have hr8_k : ∀ k (hk : k < 4),
          AsmCore.Mem.read8 ⟨AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩
            (pc + BitVec.ofNat 64 k) =
          ((elfBytes.drop d.fileStart).take d.fileLen).getD ((pc - d.start).toNat + k) 0#8 := by
        intro k hk
        have hlt_k : (pc + BitVec.ofNat 64 k - (d.toRegion elfBytes).start).toNat < (d.toRegion elfBytes).bytes.length := by
          rw [hd_len]; exact (hallk k hk).2
        have hck := loadCellAt_cons (d.toRegion elfBytes) (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + BitVec.ofNat 64 k)
        simp only [hlt_k, ↓reduceDIte] at hck
        simp only [List.map_cons, AsmCore.Mem.read8, hck]
        simp only [FastElfCore.FastSegDesc.toRegion]
        have hlt_app : (pc + BitVec.ofNat 64 k - d.start).toNat <
            (((elfBytes.drop d.fileStart).take d.fileLen) ++ List.replicate d.padLen 0#8).length := by
          rwa [← FastElfCore.FastSegDesc.toBytes_eq_append]
        have heq_b : (d.toBytes elfBytes)[(pc + BitVec.ofNat 64 k - d.start).toNat]'hlt_k =
            (((elfBytes.drop d.fileStart).take d.fileLen) ++ List.replicate d.padLen 0#8)[(pc + BitVec.ofNat 64 k - d.start).toNat]'hlt_app := by
          congr 1; exact FastElfCore.FastSegDesc.toBytes_eq_append elfBytes d
        exact heq_b.trans (by rw [getElem_append_replicate_zero, (hallk k hk).1])
      unfold AsmCore.Mem.read32
      dsimp only
      have hr0 : AsmCore.Mem.read8 ⟨AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ (pc + 0#64) =
          ((elfBytes.drop d.fileStart).take d.fileLen).getD ((pc - d.start).toNat + 0) 0#8 := hr8_k 0 (by decide)
      have hr1 : AsmCore.Mem.read8 ⟨AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ (pc + 1#64) =
          ((elfBytes.drop d.fileStart).take d.fileLen).getD ((pc - d.start).toNat + 1) 0#8 := hr8_k 1 (by decide)
      have hr2 : AsmCore.Mem.read8 ⟨AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ (pc + 2#64) =
          ((elfBytes.drop d.fileStart).take d.fileLen).getD ((pc - d.start).toNat + 2) 0#8 := hr8_k 2 (by decide)
      have hr3 : AsmCore.Mem.read8 ⟨AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ (pc + 3#64) =
          ((elfBytes.drop d.fileStart).take d.fileLen).getD ((pc - d.start).toNat + 3) 0#8 := hr8_k 3 (by decide)
      rw [hr0, hr1, hr2, hr3]
      generalize hq_def : (pc - d.start).toNat / 4 = q
      have hq : (pc - d.start).toNat = 4 * q := by omega
      rw [hq]
      simpa only [Nat.add_zero] using checkBytesNoLlscOrSve_sound _ q hbody.2
    · have hnone_k : ∀ k, k < 4 →
          AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + BitVec.ofNat 64 k) =
          AsmCore.Snapshot.loadCellAt (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + BitVec.ofNat 64 k) := by
        intro k hk
        have hge_k : ¬ (pc + BitVec.ofNat 64 k - (d.toRegion elfBytes).start).toNat < (d.toRegion elfBytes).bytes.length := by
          rw [hd_len]; exact hal.2 hin k hk
        rw [List.map_cons, loadCellAt_cons]
        simp only [hge_k, ↓reduceDIte]
      have hx0' : (AsmCore.Mem.perm ⟨AsmCore.Snapshot.loadCellAt (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ pc).x = true := by
        have hge0 : ¬ (pc - (d.toRegion elfBytes).start).toNat < (d.toRegion elfBytes).bytes.length := by
          rw [hd_len]; exact hin
        have hc0 := loadCellAt_cons (d.toRegion elfBytes) (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes)) pc
        simp only [hge0, ↓reduceDIte] at hc0
        simpa [List.map_cons, AsmCore.Mem.perm, hc0] using hx0
      have hr32 :
          AsmCore.Mem.read32 ⟨AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ pc =
          AsmCore.Mem.read32 ⟨AsmCore.Snapshot.loadCellAt (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ pc := by
        unfold AsmCore.Mem.read32
        have h0 : AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + 0#64) =
            AsmCore.Snapshot.loadCellAt (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + 0#64) := hnone_k 0 (by decide)
        have h1 : AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + 1#64) =
            AsmCore.Snapshot.loadCellAt (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + 1#64) := hnone_k 1 (by decide)
        have h2 : AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + 2#64) =
            AsmCore.Snapshot.loadCellAt (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + 2#64) := hnone_k 2 (by decide)
        have h3 : AsmCore.Snapshot.loadCellAt ((d :: rest).map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + 3#64) =
            AsmCore.Snapshot.loadCellAt (rest.map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + 3#64) := hnone_k 3 (by decide)
        simp only [AsmCore.Mem.read8, h0, h1, h2, h3]
      rw [hr32]
      exact ih (fun d' hd' => hbounds d' (List.mem_cons_of_mem _ hd'))
        (fun d' hd' => hall d' (List.mem_cons_of_mem _ hd')) hx0'

/-- Certify `MemNoLlscOrSveRx s0.mem` for any ELF initial state loaded from `desc` satisfying
    `fastCheckNoLlscOrSveRx desc elfBytes = true`. -/
theorem memNoLlscOrSveRx_of_fastCheck
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {img : AsmCore.Process.ElfImage} {inputs : AsmCore.Process.ProcessInputs}
    {cpu : Arm64.CpuProfile} {s0 : Arm64.State}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hparse : Arm64.Process.ElfImage.parse elfBytes = .ok img)
    (hload : img.loadState inputs cpu = .ok s0)
    (hnoLlsc : fastCheckNoLlscOrSveRx desc elfBytes = true) :
    MemNoLlscOrSveRx s0.mem := by
  have hfields := desc.fields_eq_of_parseFor hc hparse
  obtain ⟨_, _, _, _, _, hseg_eq⟩ := hfields
  have hbounds := FastElfCore.FastElfDesc.boundsOk_of_fastCheckElfDescFor hc
  have hall : ∀ d ∈ desc.segments, checkSegNoLlscOrSve elfBytes d = true :=
    List.all_eq_true.mp hnoLlsc
  have hload_copy := hload
  unfold AsmCore.Process.ElfImage.loadState at hload_copy
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure] at hload_copy
  split at hload_copy; · cases hload_copy
  split at hload_copy; · cases hload_copy
  split at hload_copy; · cases hload_copy
  cases hb : Arm64.Process.buildInitialStack img inputs with
  | error _ => rw [hb] at hload_copy; cases hload_copy
  | ok spReg =>
    rcases spReg with ⟨sp, stackRegion⟩
    rw [hb] at hload_copy
    dsimp only at hload_copy
    have hok : ∀ {b1 b2 : Bool} {e1 e2 : String} {x : Arm64.State},
        (if b1 = true then Except.error e1 else if b2 = true then Except.error e2 else Except.ok x) = Except.ok s0 →
        x = s0 := by
      intro b1 b2 e1 e2 x h
      cases b1 <;> cases b2 <;> simp at h
      exact h
    have hs0_eq := hok hload_copy
    subst hs0_eq
    have hsr_perm : stackRegion.perm = AsmCore.Perm.rw := by
      have hite_bind : ∀ {c : Prop} [Decidable c] {e : String} {k : PUnit → Except String (BitVec 64 × AsmCore.Snapshot.Region)} {r2 v},
          (if c then (Except.error e).bind k else r2) = Except.ok v → r2 = Except.ok v := by
        intro c _ e k r2 v h
        by_cases hc' : c
        · simp [hc', Except.bind] at h
        · simp [hc'] at h; exact h
      have hite_err : ∀ {c : Prop} [Decidable c] {e : String} {r2 v : _},
          (if c then (Except.error e : Except String (BitVec 64 × AsmCore.Snapshot.Region)) else r2) = Except.ok v → r2 = Except.ok v := by
        intro c _ e r2 v h
        by_cases hc' : c
        · simp [hc'] at h
        · simp [hc'] at h; exact h
      unfold Arm64.Process.buildInitialStack AsmCore.Process.buildInitialStackFor at hb
      dsimp only [Bind.bind, Pure.pure, Except.pure] at hb
      repeat (first | replace hb := hite_bind hb | replace hb := hite_err hb)
      injection hb with hp; injection hp with _ hsr; subst hsr; rfl
    generalize (if inputs.init.rlimits.rlimAs.isSome then AsmCore.Process.initialMappedStackBytes inputs sp.toNat else inputs.init.stackSize) = mappedStackSize
    generalize (BitVec.ofNat 64 (inputs.init.stackTop.toNat - mappedStackSize)) = stackBase
    have hcell_of_x : ∀ a : BitVec 64,
        (AsmCore.Mem.perm
          ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
            stackBase mappedStackSize) a).x = true →
        ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
          stackBase mappedStackSize).cells a =
          AsmCore.Snapshot.loadCellAt (desc.segments.map (FastElfCore.FastSegDesc.toRegion elfBytes)) a := by
      intro a hx
      unfold AsmCore.Mem.mapZero at hx ⊢
      dsimp only at hx ⊢
      by_cases hm : (decide ((a - stackBase).toNat < mappedStackSize) &&
          !(AsmCore.Mem.perm ⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ a).mapped) = true
      · simp only [AsmCore.Mem.perm] at hx hm
        simp only [hm, ↓reduceIte] at hx
        simp [Option.x, AsmCore.Perm.rw] at hx
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        simp only [AsmCore.Mem.perm] at hx hm
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at hx
        rw [loadCellAt_append, hseg_eq] at hx ⊢
        cases hseg : AsmCore.Snapshot.loadCellAt (desc.segments.map (FastElfCore.FastSegDesc.toRegion elfBytes)) a with
        | some cell => rfl
        | none =>
          rw [hseg] at hx
          dsimp only [Option.or] at hx
          rw [loadCellAt_cons] at hx
          by_cases hst : (a - stackRegion.start).toNat < stackRegion.bytes.length
          · simp only [hst, ↓reduceDIte] at hx
            simp [Option.x, hsr_perm, AsmCore.Perm.rw] at hx
          · simp only [hst, ↓reduceDIte] at hx
            simp [Option.x, AsmCore.Snapshot.loadCellAt] at hx
    refine ⟨fun a hx => ?_, fun pc halign hce => ?_⟩
    · have hca := hcell_of_x a hx
      have hx' : (AsmCore.Mem.perm ⟨AsmCore.Snapshot.loadCellAt (desc.segments.map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ a).x = true := by
        simpa [AsmCore.Mem.perm, hca] using hx
      have hfrz := loadCellAt_seg_x_frozen hall a hx'
      simpa [AsmCore.Mem.perm, hca] using hfrz
    · unfold AsmCore.Mem.canExec at hce
      simp only [AsmCore.Mem.allPerm, Bool.and_eq_true, Bool.and_true] at hce
      obtain ⟨hx0, hx1, hx2, hx3⟩ := hce
      have hc0 := hcell_of_x pc hx0
      have hc1 := hcell_of_x (pc + 1#64) hx1
      have hc2 := hcell_of_x (pc + 1#64 + 1#64) hx2
      have hc3 := hcell_of_x (pc + 1#64 + 1#64 + 1#64) hx3
      have hx0' : (AsmCore.Mem.perm ⟨AsmCore.Snapshot.loadCellAt (desc.segments.map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ pc).x = true := by
        simpa [AsmCore.Mem.perm, hc0] using hx0
      have hw := loadCellAt_seg_word_noLlsc hbounds hall halign hx0'
      have hr32 :
          AsmCore.Mem.read32
            ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
              stackBase mappedStackSize) pc =
          AsmCore.Mem.read32 ⟨AsmCore.Snapshot.loadCellAt (desc.segments.map (FastElfCore.FastSegDesc.toRegion elfBytes))⟩ pc := by
        have hc2' :
            ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
              stackBase mappedStackSize).cells (pc + 2#64) =
            AsmCore.Snapshot.loadCellAt (desc.segments.map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + 2#64) := by
          have : pc + 1#64 + 1#64 = pc + 2#64 := by rw [BitVec.add_assoc]; rfl
          rwa [← this]
        have hc3' :
            ((⟨AsmCore.Snapshot.loadCellAt (img.segments ++ [stackRegion])⟩ : AsmCore.Memory).mapZero
              stackBase mappedStackSize).cells (pc + 3#64) =
            AsmCore.Snapshot.loadCellAt (desc.segments.map (FastElfCore.FastSegDesc.toRegion elfBytes)) (pc + 3#64) := by
          have : pc + 1#64 + 1#64 + 1#64 = pc + 3#64 := by rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
          rwa [← this]
        unfold AsmCore.Mem.read32 AsmCore.Mem.read8
        dsimp only
        rw [BitVec.add_zero, hc0, hc1, hc2', hc3']
      rw [hr32]
      unfold wordIsNoLlscOrSve at hw
      simp only [Bool.and_eq_true, bne_iff_ne] at hw
      exact ⟨hw.1.1, hw.1.2, hw.2⟩

/-- Single-threaded lift of `fastRunUntilExitPartial` to `SingleProcessRunsTo`. -/
theorem singleProcessRunsTo_of_fastRunUntilExit
    {maxLog2 : Nat} {ρ : Nat → BitVec 64} {ps0 psFinal : Arm64PartialFastState}
    {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hrun : fastRunUntilExitPartial maxLog2 ps0 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf, psFinal.Agrees ρ' sf → s0.mem.KeepsFrozen sf.mem → oom sf)) :
    Arm64.Process.SingleProcessRunsTo Arm64.Program.pureMem s0 post oom := by
  refine processRunsTo_of_stepReaches_terminated ?_
  refine stepReaches_mono ?_ (fastRunUntilExitPartial_sound hag0 hrun)
  intro sf ⟨ρ', hag', _, hkf⟩
  rcases hdone with ⟨hterm, hpost⟩ | ⟨hoom_st, hoom⟩
  · obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag' hterm
    exact Or.inl ⟨out, hto, hpost out hoag⟩
  · exact Or.inr ⟨hag'.status.trans hoom_st, hoom ρ' sf hag' hkf⟩

/-- Helper lifting a monitored `MonStepReachesTrace Program.pureMem` derivation from `mon0 = false`
    to unified `Arm64.Process.ProcessRunsTo Program.pureMem (MtState.ofSingle s0)`. -/
theorem processRunsTo_of_monStepReachesTrace_pureMem
    {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.Process.MtState → Prop}
    {tracePost : AsmCore.Process.ProcessOutcome → List Arm64.Effect → Prop}
    {done : Bool → Arm64.State → List Arm64.Effect → Prop}
    (hmon : Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem done false s0 [])
    (hdone : ∀ mon sf tr, done mon sf tr →
      (∃ out, Arm64.Process.SingleProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.status = .OutOfMemory ∧ ∀ ms, Arm64.Process.IsSingleThreadOf ms sf → oom ms))
    (hsig0 : Arm64.Process.SingleSigInv s0 := by exact ⟨by decide, by decide⟩) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem (Arm64.Process.MtState.ofSingle s0)
      post oom tracePost := by
  refine Arm64.Process.mon_to_mt_stepReachesTrace_pureMem hmon ?_ ?_ hsig0
  · intro mon sf tr msg hex hd
    rcases hdone mon sf tr hd with ⟨_, hterm, _, _⟩ | ⟨hoom_st, _⟩
    · rcases hterm with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;>
        (change sf.status = _ at hst; rw [hex] at hst; cases hst)
    · rw [hex] at hoom_st; cases hoom_st
  · intro mon sf ms tr his hd
    rcases hdone mon sf tr hd with ⟨out, hterm, hpost, htr⟩ | ⟨hoom_st, hoom_fn⟩
    · exact Or.inl ⟨out, (Arm64.Process.terminatedOutcome_of_isSingle his.1).mpr hterm, hpost, htr⟩
    · exact Or.inr ⟨(Arm64.Process.procStatus_of_isSingle his.1).trans hoom_st, hoom_fn ms his.1⟩

/-- Lift `fastRunUntilExitPartial` directly to unified `Arm64.Process.ProcessRunsTo`, handling
    both normal/signaled termination (`isTerminatedStatus`) and `.OutOfMemory` stops using
    dynamic `exclMon` tracking (no static `.rx` scan required). -/
theorem processRunsTo_of_fastRunUntilExit
    {maxLog2 : Nat} {ρ : Nat → BitVec 64} {ps0 psFinal : Arm64PartialFastState}
    {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.Process.MtState → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hmon0 : ps0.exclMon = false)
    (hrun : fastRunUntilExitPartial maxLog2 ps0 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf ms, psFinal.Agrees ρ' sf → s0.mem.KeepsFrozen sf.mem →
          Arm64.Process.IsSingleThreadOf ms sf → oom ms)) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem (Arm64.Process.MtState.ofSingle s0) post oom := by
  refine processRunsTo_of_monStepReachesTrace_pureMem
    (fastRunUntilExitPartial_mon_sound (mon := false) (tr := []) hag0 (by rw [hmon0]; exact id) hrun) ?_
    ⟨hag0.sigInv.1, hag0.sigInv.2.1⟩
  intro _ sf _ ⟨_, ρ', hag', _, hkf⟩
  rcases hdone with ⟨hterm, hpost⟩ | ⟨hoom_st, hoom_fn⟩
  · obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag' hterm
    exact Or.inl ⟨out, hto, hpost out hoag, trivial⟩
  · exact Or.inr ⟨hag'.status.trans hoom_st, fun ms his => hoom_fn ρ' sf ms hag' hkf his⟩

/-- Convenience specialization of `processRunsTo_of_fastRunUntilExit` for cleanly terminated runs
    (`.Exited` or `.Signaled`, arbitrary `oom`). -/
theorem processRunsTo_of_fastRunUntilExit_terminated
    {maxLog2 : Nat} {ρ : Nat → BitVec 64} {ps0 psFinal : Arm64PartialFastState}
    {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.Process.MtState → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hmon0 : ps0.exclMon = false)
    (hrun : fastRunUntilExitPartial maxLog2 ps0 = some psFinal)
    (hterm : isTerminatedStatus psFinal.fs.status = true)
    (hpost : ∀ out, FastOutcomeAgrees psFinal out → post out) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem (Arm64.Process.MtState.ofSingle s0) post oom :=
  processRunsTo_of_fastRunUntilExit hag0 hmon0 hrun (Or.inl ⟨hterm, hpost⟩)

/-- Lift `fastRunUntilExitPartialCt` directly to unified `Arm64.Process.ProcessRunsTo` with
    constant-time trace postcondition `(AsmCore.ctTrace? tr).isSome = true`. -/
theorem processRunsTo_of_fastRunUntilExitCt
    {maxLog2 : Nat} {ρ : Nat → BitVec 64} {ps0 psFinal : Arm64PartialFastState}
    {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.Process.MtState → Prop}
    (hag0 : ps0.Agrees ρ s0)
    (hmon0 : ps0.exclMon = false)
    (hrun : fastRunUntilExitPartialCt maxLog2 ps0 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf ms, psFinal.Agrees ρ' sf → s0.mem.KeepsFrozen sf.mem →
          Arm64.Process.IsSingleThreadOf ms sf → oom ms)) :
    Arm64.Process.ProcessRunsTo Arm64.Program.pureMem (Arm64.Process.MtState.ofSingle s0) post oom
      (fun _ tr => (AsmCore.ctTrace? tr).isSome = true) := by
  refine processRunsTo_of_monStepReachesTrace_pureMem
    (fastRunUntilExitPartialCt_mon_sound (mon := false) (tr := []) hag0 (by rw [hmon0]; exact id) rfl hrun) ?_
    ⟨hag0.sigInv.1, hag0.sigInv.2.1⟩
  intro _ sf tr ⟨_, ρ', hag', _, hkf, hct⟩
  rcases hdone with ⟨hterm, hpost⟩ | ⟨hoom_st, hoom_fn⟩
  · obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag' hterm
    exact Or.inl ⟨out, hto, hpost out hoag, hct⟩
  · exact Or.inr ⟨hag'.status.trans hoom_st, fun ms his => hoom_fn ρ' sf ms hag' hkf his⟩

/-- Turnkey whole-binary theorem proving unified `Arm64.Process.ElfRunsTo` for concrete `inputs`
    directly from `fastCheckElfDescFor`, `initElfPartialState`, and `fastRunUntilExitPartial`. -/
theorem elfRunsTo_of_fastRunUntilExit
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd maxLog2 : Nat}
    {ps0 psFinal : Arm64PartialFastState}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : AsmCore.Process.ProcessInputs → Arm64.Process.MtState → Prop}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hrun : fastRunUntilExitPartial maxLog2 ps0 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf ms, psFinal.Agrees ρ' sf → Arm64.Process.IsSingleThreadOf ms sf → oom inputs ms)) :
    Arm64.Process.ElfRunsTo elfBytes (· = inputs) (fun _ out => post out) oom
      Arm64.Program.pureMem := by
  obtain ⟨img, hparse, _, _, _, _, _, _, _⟩ :=
    FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor hc
  refine ⟨img, hparse, fun cpu _hcpu inp hinp hauxv => ?_⟩
  rcases hinp.symm with rfl
  obtain ⟨s0, hload, hag0⟩ := initElfPartialState_exists_loadState hc hparse hinit hauxv
  refine ⟨s0, hload,
    processRunsTo_of_fastRunUntilExit hag0 (initElfPartialState_exclMon hinit) hrun ?_⟩
  rcases hdone with h1 | ⟨hoom_st, hoom_fn⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hoom_st, fun ρ' sf ms hag' _ his => hoom_fn ρ' sf ms hag' his⟩

/-- Turnkey whole-binary constant-time theorem proving unified `Arm64.Process.ElfRunsTo` with
    `tracePost := fun _ _ tr => (AsmCore.ctTrace? tr).isSome = true` from
    `fastCheckElfDescFor`, `initElfPartialState`, and `fastRunUntilExitPartialCt`. -/
theorem elfRunsTo_of_fastRunUntilExitCt
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs} {staticLoEnd maxLog2 : Nat}
    {ps0 psFinal : Arm64PartialFastState}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : AsmCore.Process.ProcessInputs → Arm64.Process.MtState → Prop}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hrun : fastRunUntilExitPartialCt maxLog2 ps0 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf ms, psFinal.Agrees ρ' sf → Arm64.Process.IsSingleThreadOf ms sf → oom inputs ms)) :
    Arm64.Process.ElfRunsTo elfBytes (· = inputs) (fun _ out => post out) oom
      Arm64.Program.pureMem (fun _ _ tr => (AsmCore.ctTrace? tr).isSome = true) := by
  obtain ⟨img, hparse, _, _, _, _, _, _, _⟩ :=
    FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor hc
  refine ⟨img, hparse, fun cpu _hcpu inp hinp hauxv => ?_⟩
  rcases hinp.symm with rfl
  obtain ⟨s0, hload, hag0⟩ := initElfPartialState_exists_loadState hc hparse hinit hauxv
  refine ⟨s0, hload,
    processRunsTo_of_fastRunUntilExitCt hag0 (initElfPartialState_exclMon hinit) hrun ?_⟩
  rcases hdone with h1 | ⟨hoom_st, hoom_fn⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hoom_st, fun ρ' sf ms hag' _ his => hoom_fn ρ' sf ms hag' his⟩

/-- Compose a verified Hoare-hook transition (`StepReaches` from pre-hook state `s1` satisfying
    `ps1.Agrees ρ1 s1` to post-hook states `sf` establishing `ps2.Agrees ρ2 sf` and
    `s1.mem.KeepsFrozen sf.mem`, e.g. via `stepReaches_lift_masked_nosvc_split` and
    `applyHookReturn_agrees_of_maskedPostRel`) with a post-hook `StepReaches` continuation from
    `ps2`. -/
theorem composePartialHookStep
    {ρ1 : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s1 : Arm64.State}
    {Q_hook Q_final : Arm64.State → Prop}
    (_hag1 : ps1.Agrees ρ1 s1)
    (hhook : Arm64.StepReaches Arm64.Program.pureMem Q_hook s1)
    (hbridge : ∀ sf, Q_hook sf →
      ∃ ρ2, ps2.Agrees ρ2 sf ∧ s1.mem.KeepsFrozen sf.mem)
    (hcont : ∀ ρ2 sf, ps2.Agrees ρ2 sf → s1.mem.KeepsFrozen sf.mem →
      Arm64.StepReaches Arm64.Program.pureMem Q_final sf) :
    Arm64.StepReaches Arm64.Program.pureMem Q_final s1 :=
  stepReaches_bind hhook fun sf hq => by
    obtain ⟨ρ2, hag2, hkf⟩ := hbridge sf hq
    exact hcont ρ2 sf hag2 hkf

/-- Compose a verified Hoare-hook transition with a post-hook `SingleProcessRunsTo`
    continuation. -/
theorem composePartialHookProcessRunsTo
    {ρ1 : Nat → BitVec 64} {ps1 ps2 : Arm64PartialFastState} {s1 : Arm64.State}
    {Q_hook : Arm64.State → Prop}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (_hag1 : ps1.Agrees ρ1 s1)
    (hhook : Arm64.StepReaches Arm64.Program.pureMem Q_hook s1)
    (hbridge : ∀ sf, Q_hook sf →
      ∃ ρ2, ps2.Agrees ρ2 sf ∧ s1.mem.KeepsFrozen sf.mem)
    (hcont : ∀ ρ2 sf, ps2.Agrees ρ2 sf → s1.mem.KeepsFrozen sf.mem →
      Arm64.Process.SingleProcessRunsTo Arm64.Program.pureMem sf post oom) :
    Arm64.Process.SingleProcessRunsTo Arm64.Program.pureMem s1 post oom :=
  processRunsTo_bind_stepReaches hhook fun sf hq => by
    obtain ⟨ρ2, hag2, hkf⟩ := hbridge sf hq
    exact hcont ρ2 sf hag2 hkf

/-- Composable breakpoint combinator: runs `fastRunUntilPcPartial targetPc maxLog2 ps0 = some ps1`
    and hands the reached state `s1` (with `ps1.Agrees ρ1 s1`, `s1.status = .Running`,
    `s1.pc = targetPc`, and `s0.mem.KeepsFrozen s1.mem`) to any `SingleProcessRunsTo` continuation
    (enabling arbitrary multi-hook chains). -/
theorem processRunsTo_of_fastRunUntilPc_then
    {targetPc : BitVec 64} {maxLog2 : Nat} {ρ0 : Nat → BitVec 64}
    {ps0 ps1 : Arm64PartialFastState} {s0 : Arm64.State}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : Arm64.State → Prop}
    (hag0 : ps0.Agrees ρ0 s0)
    (hpre : fastRunUntilPcPartial targetPc maxLog2 ps0 = some ps1)
    (hcont : ∀ ρ1 s1,
      ps1.Agrees ρ1 s1 → s1.status = .Running → s1.pc = targetPc →
      s0.mem.KeepsFrozen s1.mem →
      Arm64.Process.SingleProcessRunsTo Arm64.Program.pureMem s1 post oom) :
    Arm64.Process.SingleProcessRunsTo Arm64.Program.pureMem s0 post oom :=
  processRunsTo_bind_stepReaches (fastRunUntilPcPartial_sound hag0 hpre)
    fun s1 ⟨ρ1, hag1, hrun1, hpc1, hkf1⟩ => hcont ρ1 s1 hag1 hrun1 hpc1 hkf1

/-- Turnkey 3-phase whole-binary theorem (**`initElfPartialState` → `fastRunUntilPcPartial` →
    verified monitored Hoare hook transition → `fastRunUntilExitPartial`**) proving unified
    `Arm64.Process.ElfRunsTo` in one shot using dynamic `exclMon` tracking (no static `.rx`
    scan required). -/
theorem elfRunsTo_of_fastRunWithHook
    {desc : FastElfCore.FastElfDesc} {elfBytes : List (BitVec 8)}
    {inputs : AsmCore.Process.ProcessInputs}
    {staticLoEnd : Nat} {hookPc : BitVec 64} {preLog2 postLog2 : Nat}
    {ps0 ps1 ps2 psFinal : Arm64PartialFastState}
    {post : AsmCore.Process.ProcessOutcome → Prop}
    {oom : AsmCore.Process.ProcessInputs → Arm64.Process.MtState → Prop}
    (hc : FastElfCore.fastCheckElfDescFor Arm64.Process.arm64ElfCfg elfBytes desc = true)
    (hinit : initElfPartialState desc elfBytes inputs staticLoEnd = some ps0)
    (hpre : fastRunUntilPcPartial hookPc preLog2 ps0 = some ps1)
    (hhook : ∀ img s0 ρ1 s1 mon1 tr1,
      Arm64.Process.ElfImage.parse elfBytes = .ok img →
      (∃ cpu : Arm64.CpuProfile, cpu.Valid ∧ cpu.AuxvConsistent inputs.init.auxv ∧
        img.loadState inputs cpu = .ok s0) →
      ps1.Agrees ρ1 s1 →
      s1.status = .Running →
      s1.pc = hookPc →
      s0.mem.KeepsFrozen s1.mem →
      Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
        (fun mon2 s2 _ => (ps2.exclMon = true → mon2 = true) ∧
          ∃ ρ2, ps2.Agrees ρ2 s2 ∧ s1.mem.KeepsFrozen s2.mem) mon1 s1 tr1)
    (hpostRun : fastRunUntilExitPartial postLog2 ps2 = some psFinal)
    (hdone :
      (isTerminatedStatus psFinal.fs.status = true ∧
        ∀ out, FastOutcomeAgrees psFinal out → post out) ∨
      (psFinal.fs.status = .OutOfMemory ∧
        ∀ ρ' sf ms, psFinal.Agrees ρ' sf → Arm64.Process.IsSingleThreadOf ms sf → oom inputs ms)) :
    Arm64.Process.ElfRunsTo elfBytes (· = inputs) (fun _ out => post out) oom
      Arm64.Program.pureMem := by
  obtain ⟨img, hparse, _, _, _, _, _, _, _⟩ :=
    FastElfDesc.parseFor_and_lookup_of_fastCheckElfDescFor hc
  refine ⟨img, hparse, fun cpu hcpu inp hinp hauxv => ?_⟩
  rcases hinp.symm with rfl
  obtain ⟨s0, hload, hag0⟩ := initElfPartialState_exists_loadState hc hparse hinit hauxv
  have hmon0 : ps0.exclMon = false := initElfPartialState_exclMon hinit
  have hmon : Arm64.Process.MonStepReachesTrace Arm64.Program.pureMem
      (fun _ sf _ => ∃ ρ', psFinal.Agrees ρ' sf ∧ sf.status ≠ .Running) false s0 [] := by
    refine monStepReachesTrace_bind
      (fastRunUntilPcPartial_mon_sound (mon := false) (tr := []) hag0 (by rw [hmon0]; exact id) hpre)
      fun mon1 s1 tr1 ⟨_, ρ1, hag1, hrun1, hpc1, hkf01⟩ => ?_
    refine monStepReachesTrace_bind
      (hhook img s0 ρ1 s1 mon1 tr1 hparse ⟨cpu, hcpu, hauxv, hload⟩ hag1 hrun1 hpc1 hkf01)
      fun mon2 s2 tr2 ⟨hle2, ρ2, hag2, _⟩ => ?_
    exact monStepReachesTrace_mono
      (fun _ sf _ ⟨_, ρ', hag', hne', _⟩ => ⟨ρ', hag', hne'⟩)
      (fastRunUntilExitPartial_mon_sound (mon := mon2) (tr := tr2) hag2 hle2 hpostRun)
  refine ⟨s0, hload, ?_⟩
  refine processRunsTo_of_monStepReachesTrace_pureMem hmon
    (hsig0 := ⟨hag0.sigInv.1, hag0.sigInv.2.1⟩) fun _ sf _ ⟨ρ', hag', _⟩ => ?_
  rcases hdone with ⟨hterm, hpost⟩ | ⟨hoom_st, hoom_fn⟩
  · obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag' hterm
    exact Or.inl ⟨out, hto, hpost out hoag, trivial⟩
  · exact Or.inr ⟨hag'.status.trans hoom_st, fun ms his => hoom_fn ρ' sf ms hag' his⟩

end ProofLib.Arm64.FastExec

end
