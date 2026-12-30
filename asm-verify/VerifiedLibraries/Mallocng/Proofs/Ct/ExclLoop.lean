/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng.Proofs.Ct.Step
public import ProofLib.Arm64.Effects.SubroutineCt

import ProofLib.Arm64.Sep.Tactics
import ProofLib.Arm64.BV.Atomics

/-!
# Constant-Time `alloc_slot` LL/SC Retry Loop (`VerifiedLibraries.Mallocng.Proofs.Ct.ExclLoop`)

Placement-generic proofs for the 5-instruction `alloc_slot` LL/SC CAS loop (`+0x1cc .. +0x1dc`,
word indices `115 .. 119` of `alloc_slotAtom`):
```asm
+0x1cc: ldaxr w6, [x5]
+0x1d0: cmp   w1, w6
+0x1d4: b.ne  +0x1c0
+0x1d8: stlxr w6, w4, [x5]
+0x1dc: cbnz  w6, +0x1cc
```
Exports:
1. `dropAfterFirstFalse` and `allocSlotExclTrace allocSlotBase metaFreedAddr exclFails` with
   `allocSlotExclTrace_noSvc`, `ctTrace?_allocSlotExclTrace`, `allocSlotExclTrace_pcs_in_atoms`,
   and `allocSlotExclTrace_pc_aligned`;
2. Track-1 operational `allocSlot_exclLoop_stepReachesTrace` (direct `StepReachesTrace Program.pureMem`
   induction on `s.exclFails : List Bool` parameterized over arbitrary 4-byte-aligned `allocSlotBase`);
3. Track-2 separation-logic `allocSlot_exclLoop_reaches` directly over `CodeAtomLoaded alloc_slotAtom pl`
   via `Reaches.intro_exclFuel`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.Proofs.Ct

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Effects AtomSep.ABI.V2
open VerifiedLibraries.Mallocng

/-! ## 1. Pure LL/SC Trace Model & Soundness Certificates -/

/-- Remaining hardware exclusive-failure schedule after consuming the leading `true` retries and
    the committing `false` (or empty list). -/
@[expose] public def dropAfterFirstFalse : List Bool → List Bool
  | [] => []
  | false :: rest => rest
  | true :: rest => dropAfterFirstFalse rest

/-- Deterministic CT effect trace emitted by the 5-instruction `alloc_slot` LL/SC loop
    (`allocSlotBase + 0x1cc .. 0x1dc`) as a pure function of `allocSlotBase`, public
    `metaFreedAddr`, and hardware spurious-failure schedule `exclFails`. -/
@[expose] public def allocSlotExclTrace (allocSlotBase metaFreedAddr : BitVec 64) :
    List Bool → List Effect
  | true :: rest =>
    [ .pc (allocSlotBase + 0x1cc#64), .memRead metaFreedAddr 4,
      .pc (allocSlotBase + 0x1d0#64),
      .pc (allocSlotBase + 0x1d4#64), .branch false,
      .pc (allocSlotBase + 0x1d8#64), .memWrite metaFreedAddr 0,
      .pc (allocSlotBase + 0x1dc#64), .branch true ] ++
      allocSlotExclTrace allocSlotBase metaFreedAddr rest
  | _ =>
    [ .pc (allocSlotBase + 0x1cc#64), .memRead metaFreedAddr 4,
      .pc (allocSlotBase + 0x1d0#64),
      .pc (allocSlotBase + 0x1d4#64), .branch false,
      .pc (allocSlotBase + 0x1d8#64), .memWrite metaFreedAddr 4,
      .pc (allocSlotBase + 0x1dc#64), .branch false ]

public theorem allocSlotExclTrace_noSvc (allocSlotBase metaFreedAddr : BitVec 64)
    (exclFails : List Bool) :
    noSvcEffects (allocSlotExclTrace allocSlotBase metaFreedAddr exclFails) := by
  induction exclFails with
  | nil =>
    intro e he
    simp only [allocSlotExclTrace, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
  | cons b rest ih =>
    cases b with
    | false =>
      intro e he
      simp only [allocSlotExclTrace, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial
    | true =>
      unfold allocSlotExclTrace
      refine noSvcEffects_append ?_ ih
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

public theorem ctTrace?_allocSlotExclTrace (allocSlotBase metaFreedAddr : BitVec 64)
    (exclFails : List Bool) :
    ctTrace? (allocSlotExclTrace allocSlotBase metaFreedAddr exclFails) =
      some (allocSlotExclTrace allocSlotBase metaFreedAddr exclFails) := by
  induction exclFails with
  | nil => rfl
  | cons b rest ih =>
    cases b with
    | false => rfl
    | true =>
      unfold allocSlotExclTrace
      simp only [List.cons_append, List.nil_append, ctTrace?, List.mapM_cons, ctEffect?,
        Option.bind_eq_bind, Option.bind_some, Pure.pure] at ih ⊢
      rw [ih]; rfl

public theorem allocSlotExclTrace_pcs_in_atoms (pl : LinkPlacement)
    (metaFreedAddr : BitVec 64) (exclFails : List Bool) :
    TracePcsInAtoms pl [alloc_slotAtom]
      (allocSlotExclTrace (pl.atomAddr alloc_slotAtom.id) metaFreedAddr exclFails) := by
  have h5 : ∀ pc, Effect.pc pc ∈
      [ Effect.pc (pl.atomAddr alloc_slotAtom.id + 0x1cc#64), .memRead metaFreedAddr 4,
        .pc (pl.atomAddr alloc_slotAtom.id + 0x1d0#64),
        .pc (pl.atomAddr alloc_slotAtom.id + 0x1d4#64), .branch false,
        .pc (pl.atomAddr alloc_slotAtom.id + 0x1d8#64), .memWrite metaFreedAddr 4,
        .pc (pl.atomAddr alloc_slotAtom.id + 0x1dc#64), .branch false ] →
      ∃ a ∈ [alloc_slotAtom], PcInAtom pl a pc := by
    intro pc hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or,
      AsmCore.Effect.pc.injEq, reduceCtorEq] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨alloc_slotAtom, by simp, 0x1cc, by decide, by decide +kernel, rfl⟩
    · exact ⟨alloc_slotAtom, by simp, 0x1d0, by decide, by decide +kernel, rfl⟩
    · exact ⟨alloc_slotAtom, by simp, 0x1d4, by decide, by decide +kernel, rfl⟩
    · exact ⟨alloc_slotAtom, by simp, 0x1d8, by decide, by decide +kernel, rfl⟩
    · exact ⟨alloc_slotAtom, by simp, 0x1dc, by decide, by decide +kernel, rfl⟩
  have h5r : ∀ pc, Effect.pc pc ∈
      [ Effect.pc (pl.atomAddr alloc_slotAtom.id + 0x1cc#64), .memRead metaFreedAddr 4,
        .pc (pl.atomAddr alloc_slotAtom.id + 0x1d0#64),
        .pc (pl.atomAddr alloc_slotAtom.id + 0x1d4#64), .branch false,
        .pc (pl.atomAddr alloc_slotAtom.id + 0x1d8#64), .memWrite metaFreedAddr 0,
        .pc (pl.atomAddr alloc_slotAtom.id + 0x1dc#64), .branch true ] →
      ∃ a ∈ [alloc_slotAtom], PcInAtom pl a pc := by
    intro pc hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false, false_or,
      AsmCore.Effect.pc.injEq, reduceCtorEq] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl
    · exact ⟨alloc_slotAtom, by simp, 0x1cc, by decide, by decide +kernel, rfl⟩
    · exact ⟨alloc_slotAtom, by simp, 0x1d0, by decide, by decide +kernel, rfl⟩
    · exact ⟨alloc_slotAtom, by simp, 0x1d4, by decide, by decide +kernel, rfl⟩
    · exact ⟨alloc_slotAtom, by simp, 0x1d8, by decide, by decide +kernel, rfl⟩
    · exact ⟨alloc_slotAtom, by simp, 0x1dc, by decide, by decide +kernel, rfl⟩
  induction exclFails with
  | nil => exact h5
  | cons b rest ih =>
    cases b with
    | false => exact h5
    | true => exact tracePcsInAtoms_append h5r ih

public theorem allocSlotExclTrace_pc_aligned {pl : LinkPlacement}
    (hal : (pl.atomAddr alloc_slotAtom.id).toNat % 4 = 0)
    (metaFreedAddr : BitVec 64) (exclFails : List Bool) :
    ∀ pc, Effect.pc pc ∈
      allocSlotExclTrace (pl.atomAddr alloc_slotAtom.id) metaFreedAddr exclFails →
      pc.toNat % 4 = 0 :=
  tracePcs_aligned_of_inAtoms (fun a ha => by simp at ha; subst ha; exact hal)
    (allocSlotExclTrace_pcs_in_atoms pl metaFreedAddr exclFails)

/-! ## 2. Track-1 Operational `StepReachesTrace` Proof (`allocSlot_exclLoop_stepReachesTrace`) -/

private theorem allocSlot_excl_words_decode :
    Arm64.decode (word32OfBytesLE alloc_slotAtom.bytes 0x1cc) = some (.ldxr .W32 true .x5 .x6) ∧
    Arm64.decode (word32OfBytesLE alloc_slotAtom.bytes 0x1d0) =
      some (.addSubShift .W32 .SUBS .xzr .x1 .x6 .LSL 0) ∧
    Arm64.decode (word32OfBytesLE alloc_slotAtom.bytes 0x1d4) = some (.bCond .NE (-0x14#64)) ∧
    Arm64.decode (word32OfBytesLE alloc_slotAtom.bytes 0x1d8) = some (.stxr .W32 true .x6 .x5 .x4) ∧
    Arm64.decode (word32OfBytesLE alloc_slotAtom.bytes 0x1dc) = some (.cbz .W32 true .x6 (-0x10#64)) := by
  decide +kernel

private theorem step_pureMem_det {s : State} {inst : Instr}
    (hrun : s.status = .Running)
    (hfetch : Program.pureMem.fetchState s = some inst)
    (hnsvc : inst ≠ .system false 0#16)
    (hdet : execInst inst s = .det (execInstPure inst s))
    {done : State → List Effect → Prop} {tr : List Effect}
    (hcont : StepReachesTrace Program.pureMem done (execInstPure inst s)
      (tr ++ (.pc s.pc :: instEffects s (execInstPure inst s) inst))) :
    StepReachesTrace Program.pureMem done s tr := by
  refine .step hrun ⟨execInstPure inst s, .exec hrun hfetch hnsvc (by rw [hdet]; rfl)⟩ fun s' hstep => ?_
  have hs' : s' = execInstPure inst s := by
    cases hstep with
    | exec _ hf _ hex =>
      rw [hfetch] at hf; injection hf with hi; subst hi
      rw [hdet] at hex; exact hex
    | exec_svc _ hf _ _ => rw [hfetch] at hf; injection hf with hi; exact absurd hi hnsvc
    | exec_svc_movprfx _ hf _ => rw [hfetch] at hf; injection hf with hi; exact absurd hi hnsvc
    | halt_unmapped _ hf => rw [hfetch] at hf; cases hf
  subst hs'
  have heff : stepEffects Program.pureMem s (execInstPure inst s) =
      .pc s.pc :: instEffects s (execInstPure inst s) inst := by
    unfold stepEffects; rw [hfetch]
  rw [heff]
  exact hcont

private theorem regFile_write_idem (rf : RegFile) (idx : BitVec 5) (v1 v2 : BitVec 64) :
    (rf.write idx v1).write idx v2 = rf.write idx v2 := by
  cases rf; unfold RegFile.write; congr 1; funext r; by_cases hr : r = idx <;> simp [hr]

private theorem mem_writeSized_w32_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 32) :
    m.writeSized .W32 addr (v.zeroExtend 64) = m.writeBytes addr (leBytes32 v) := by
  simp [Mem.writeSized, Mem.write32, Mem.writeBytes, leBytes32, BitVec.add_assoc]

private theorem allocSlot_exclLoop_step123_trace
    {allocSlotBase metaFreedAddr : BitVec 64} {s : State} {pfx : List Effect}
    {done : State → List Effect → Prop}
    (hrun : s.status = .Running) (hdit : s.dit = true)
    (hmp : s.sve.pendingMovprfx = none)
    (hpc : s.pc = allocSlotBase + 0x1cc#64)
    (hx1 : s.readReg64 .x1 = 6#64) (hx5 : s.readReg64 .x5 = metaFreedAddr)
    (hal : MemWidth.W32.isAligned metaFreedAddr = true)
    (hva : UserVaMappedMem s.mem)
    (hcr : s.mem.canRead metaFreedAddr 4 = true)
    (hval : s.mem.readSized .W32 false metaFreedAddr = 6#64)
    (hf0 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1cc#64) = some (.ldxr .W32 true .x5 .x6))
    (hf1 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1d0#64) =
      some (.addSubShift .W32 .SUBS .xzr .x1 .x6 .LSL 0))
    (hf2 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1d4#64) = some (.bCond .NE (-0x14#64)))
    (hic : ∀ pc, pc ∈ [allocSlotBase + 0x1cc#64, allocSlotBase + 0x1d0#64, allocSlotBase + 0x1d4#64] →
      ∀ i, i < 4 → s.icache (pc + BitVec.ofNat 64 i) = .synced)
    (hcont : StepReachesTrace Program.pureMem done
      (((((s.writeReg .W32 .x6 6#64).setExclMon (some ⟨metaFreedAddr, 4⟩)).advancePC).setPState (subPState 6#32 6#32)).advancePC.advancePC)
      (pfx ++ [.pc (allocSlotBase + 0x1cc#64), .memRead metaFreedAddr 4,
               .pc (allocSlotBase + 0x1d0#64),
               .pc (allocSlotBase + 0x1d4#64), .branch false])) :
    StepReachesTrace Program.pureMem done s pfx := by
  -- Step 1: +0x1cc ldaxr w6, [x5]
  have hfs0 : Program.pureMem.fetchState s = some (.ldxr .W32 true .x5 .x6) := by
    rw [fetchState_eq_fetchMem_of_word_synced (by rw [hpc]; exact hic _ (by simp)), hpc]; exact hf0
  refine step_pureMem_det hrun hfs0 (by intro h; cases h)
    (by dsimp only [execInst, execInstCore]; rw [hmp]) ?_
  have huntag : s.untagDataAddr metaFreedAddr = metaFreedAddr :=
    untagDataAddr_eq_of_canReadMem s hva (by decide) hcr
  have hs1 : execInstPure (.ldxr .W32 true .x5 .x6) s =
      ((s.writeReg .W32 .x6 6#64).setExclMon (some ⟨metaFreedAddr, 4⟩)).advancePC := by
    simp [execInstPure, checkRegSPAligned, hx5, huntag, hal, hcr, hval]
  have he1 : instEffects s (execInstPure (.ldxr .W32 true .x5 .x6) s) (.ldxr .W32 true .x5 .x6) =
      [.memRead metaFreedAddr 4] := by
    simp [instEffects, instEffectsBase, isDitCovered, hdit, checkRegSPAligned, hx5, huntag, hal, hcr]
  rw [he1, hs1, hpc]
  let s1 := ((s.writeReg .W32 .x6 6#64).setExclMon (some ⟨metaFreedAddr, 4⟩)).advancePC
  have hs1_pc : s1.pc = allocSlotBase + 0x1d0#64 := by
    dsimp [s1, CpuState.advancePC, CpuState.setExclMon, CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64]
    rw [hpc]; bv_omega
  have hfs1 : Program.pureMem.fetchState s1 = some (.addSubShift .W32 .SUBS .xzr .x1 .x6 .LSL 0) := by
    rw [fetchState_eq_fetchMem_of_word_synced (by rw [hs1_pc]; exact hic _ (by simp)), hs1_pc]
    exact hf1
  have hs1_run : s1.status = .Running := hrun
  have hs1_dit : s1.dit = true := hdit
  have hs1_mp : s1.sve.pendingMovprfx = none := hmp
  -- Step 2: +0x1d0 cmp w1, w6
  refine step_pureMem_det hs1_run hfs1 (by intro h; cases h)
    (by dsimp only [execInst, execInstCore]; rw [hs1_mp]) ?_
  have hs1_x1 : s1.readReg .W32 .x1 = 6#64 := by
    have hx1' : s1.readReg64 .x1 = 6#64 := hx1
    dsimp [CpuState.readReg, CpuState.readReg32]; rw [hx1']; rfl
  have hs1_x6 : s1.readReg .W32 .x6 = 6#64 := by
    dsimp [s1, CpuState.advancePC, CpuState.setExclMon, CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64,
      CpuState.readReg, CpuState.readReg32, CpuState.readReg64, RegFile.read, RegFile.write]
  have hs2 : execInstPure (.addSubShift .W32 .SUBS .xzr .x1 .x6 .LSL 0) s1 =
      (s1.setPState (subPState 6#32 6#32)).advancePC := by
    dsimp only [execInstPure, execAddSubShift]; rw [hs1_x1, hs1_x6]; rfl
  have he2 : instEffects s1 (execInstPure (.addSubShift .W32 .SUBS .xzr .x1 .x6 .LSL 0) s1)
      (.addSubShift .W32 .SUBS .xzr .x1 .x6 .LSL 0) = [] := by
    simp [instEffects, instEffectsBase, isDitCovered, hs1_dit]
  rw [he2, hs2, hs1_pc]
  let s2 := (s1.setPState (subPState 6#32 6#32)).advancePC
  have hs2_run : s2.status = .Running := hrun
  have hs2_dit : s2.dit = true := hdit
  have hs2_mp : s2.sve.pendingMovprfx = none := hmp
  have hs2_pc : s2.pc = allocSlotBase + 0x1d4#64 := by
    dsimp [s2, CpuState.advancePC, CpuState.setPState]; rw [hs1_pc]; bv_omega
  have hfs2 : Program.pureMem.fetchState s2 = some (.bCond .NE (-0x14#64)) := by
    rw [fetchState_eq_fetchMem_of_word_synced (by rw [hs2_pc]; exact hic _ (by simp)), hs2_pc]
    exact hf2
  -- Step 3: +0x1d4 b.ne +0x1c0 (not taken since Z = 1)
  refine step_pureMem_det hs2_run hfs2 (by intro h; cases h)
    (by dsimp only [execInst, execInstCore]; rw [hs2_mp]) ?_
  have hne : ConditionHolds .NE (subPState 6#32 6#32) = false := by decide
  have hps2 : s2.pstate = subPState 6#32 6#32 := rfl
  have hs3 : execInstPure (.bCond .NE (-0x14#64)) s2 = s2.advancePC := by
    simp [execInstPure, hps2, hne]
  have he3 : instEffects s2 (execInstPure (.bCond .NE (-0x14#64)) s2) (.bCond .NE (-0x14#64)) =
      [.branch false] := by
    simp [instEffects, instEffectsBase, isDitCovered, hs2_dit, hps2, hne]
  rw [he3, hs3, hs2_pc]
  simpa [s2, s1, List.append_assoc] using hcont

private theorem allocSlot_exclLoop_commit_trace
    {allocSlotBase metaFreedAddr : BitVec 64} {s : State} {pfx : List Effect}
    (hrun : s.status = .Running) (hdit : s.dit = true)
    (hmp : s.sve.pendingMovprfx = none)
    (hpc : s.pc = allocSlotBase + 0x1cc#64)
    (hx1 : s.readReg64 .x1 = 6#64) (hx4 : s.readReg64 .x4 = 4#64)
    (hx5 : s.readReg64 .x5 = metaFreedAddr)
    (hal : MemWidth.W32.isAligned metaFreedAddr = true)
    (hva : UserVaMappedMem s.mem)
    (hcr : s.mem.canRead metaFreedAddr 4 = true)
    (hcw : s.mem.canWrite metaFreedAddr 4 = true)
    (hval : s.mem.readSized .W32 false metaFreedAddr = 6#64)
    (hf0 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1cc#64) = some (.ldxr .W32 true .x5 .x6))
    (hf1 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1d0#64) =
      some (.addSubShift .W32 .SUBS .xzr .x1 .x6 .LSL 0))
    (hf2 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1d4#64) = some (.bCond .NE (-0x14#64)))
    (hf3 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1d8#64) = some (.stxr .W32 true .x6 .x5 .x4))
    (hf4 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1dc#64) = some (.cbz .W32 true .x6 (-0x10#64)))
    (hic : ∀ pc, pc ∈ [allocSlotBase + 0x1cc#64, allocSlotBase + 0x1d0#64, allocSlotBase + 0x1d4#64,
        allocSlotBase + 0x1d8#64, allocSlotBase + 0x1dc#64] →
      ∀ i, i < 4 → s.icache (pc + BitVec.ofNat 64 i) = .synced)
    (hwf : s.exclWillFail = false)
    (hdrop : s.stepExclOracle.exclFails = dropAfterFirstFalse s.exclFails)
    (htr : allocSlotExclTrace allocSlotBase metaFreedAddr s.exclFails =
      [ .pc (allocSlotBase + 0x1cc#64), .memRead metaFreedAddr 4,
        .pc (allocSlotBase + 0x1d0#64),
        .pc (allocSlotBase + 0x1d4#64), .branch false,
        .pc (allocSlotBase + 0x1d8#64), .memWrite metaFreedAddr 4,
        .pc (allocSlotBase + 0x1dc#64), .branch false ]) :
    StepReachesTrace Program.pureMem
      (fun s' tr =>
        s' = { (s.writeReg .W32 .x6 0#64) with
               pc := allocSlotBase + 0x1e0#64,
               pstate := subPState 6#32 6#32,
               mem := s.mem.writeBytes metaFreedAddr (leBytes32 4#32),
               exclMon := none,
               exclFails := dropAfterFirstFalse s.exclFails } ∧
        tr = pfx ++ allocSlotExclTrace allocSlotBase metaFreedAddr s.exclFails)
      s pfx := by
  refine allocSlot_exclLoop_step123_trace hrun hdit hmp hpc hx1 hx5 hal hva hcr hval hf0 hf1 hf2
    (fun pc hpc' => hic pc (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc' ⊢
      rcases hpc' with rfl | rfl | rfl <;> simp)) ?_
  let s3 := ((((s.writeReg .W32 .x6 6#64).setExclMon (some ⟨metaFreedAddr, 4⟩)).advancePC).setPState (subPState 6#32 6#32)).advancePC.advancePC
  have hs3_pc : s3.pc = allocSlotBase + 0x1d8#64 := by
    dsimp [s3, CpuState.advancePC, CpuState.setPState, CpuState.setExclMon, CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64]
    rw [hpc]; bv_omega
  have hs3_x4 : s3.readReg64 .x4 = 4#64 := hx4
  have hs3_x5 : s3.readReg64 .x5 = metaFreedAddr := hx5
  have hs3_wf : s3.exclWillFail = false := hwf
  have hs3_run : s3.status = .Running := hrun
  have hs3_dit : s3.dit = true := hdit
  have hs3_mp : s3.sve.pendingMovprfx = none := hmp
  have hs3_mon : s3.exclMon = some ⟨metaFreedAddr, 4⟩ := rfl
  have hfs3 : Program.pureMem.fetchState s3 = some (.stxr .W32 true .x6 .x5 .x4) := by
    rw [fetchState_eq_fetchMem_of_word_synced (by rw [hs3_pc]; exact hic _ (by simp)), hs3_pc]; exact hf3
  refine step_pureMem_det hs3_run hfs3 (by intro h; cases h)
    (by dsimp only [execInst, execInstCore]; rw [hs3_mp]) ?_
  have huntag3 : s3.untagDataAddr metaFreedAddr = metaFreedAddr :=
    untagDataAddr_eq_of_canReadMem s3 hva (by decide) hcr
  have hs4 : execInstPure (.stxr .W32 true .x6 .x5 .x4) s3 =
      ((((s3.stepExclOracle).storeMem (s.mem.writeBytes metaFreedAddr (leBytes32 4#32))).writeReg .W32 .x6 0#64).advancePC) := by
    have hmem3 : s3.mem = s.mem := rfl
    dsimp only [execInstPure]
    simp only [checkRegSPAligned, hs3_x5, huntag3, hal, hcw, hs3_wf, hmem3, hs3_mon,
      MemWidth.bytes, bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hs3_x4]
    rw [show (4#64 : BitVec 64) = (4#32).zeroExtend 64 from rfl, mem_writeSized_w32_eq_writeBytes]
  have he4 : instEffects s3 (execInstPure (.stxr .W32 true .x6 .x5 .x4) s3) (.stxr .W32 true .x6 .x5 .x4) =
      [.memWrite metaFreedAddr 4] := by
    have hmem3 : s3.mem = s.mem := rfl
    simp [instEffects, instEffectsBase, isDitCovered, hs3_dit, checkRegSPAligned, hs3_x5, huntag3,
      hal, hmem3, hcw, hs3_wf, hs3_mon, Bool.not_true]
  rw [he4, hs4, hs3_pc]
  let s4 := (((s3.stepExclOracle).storeMem (s.mem.writeBytes metaFreedAddr (leBytes32 4#32))).writeReg .W32 .x6 0#64).advancePC
  have hs4_pc : s4.pc = allocSlotBase + 0x1dc#64 := by
    dsimp [s4, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64,
      CpuState.storeMem, CpuState.stepExclOracle]
    rw [hs3_pc]; bv_omega
  have hpres_f4 : Program.pureMem.fetchMem (s.mem.writeBytes metaFreedAddr (leBytes32 4#32))
      (allocSlotBase + 0x1dc#64) = some (.cbz .W32 true .x6 (-0x10#64)) := by
    have hcanW : ∀ (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) (p : BitVec 64),
        m.canWrite a bs.length = true →
        Program.pureMem.fetchMem m p = some (.cbz .W32 true .x6 (-0x10#64)) →
        Program.pureMem.fetchMem (m.writeBytes a bs) p = some (.cbz .W32 true .x6 (-0x10#64)) := by
      intro m a bs p hcw' hfm
      have hwx : ∀ (bs : List (BitVec 8)) (m : Memory) (a : BitVec 64),
          m.canWrite a bs.length = true →
          ∀ x, (m.perm x).x = true →
            (m.writeBytes a bs).cells x = m.cells x ∧ (m.writeBytes a bs).perm x = m.perm x := by
        intro bs
        induction bs with
        | nil => intro _ _ _ x _; exact ⟨rfl, rfl⟩
        | cons b rest ih =>
          intro m a hcw' x hx
          simp only [Mem.canWrite, Mem.allPerm, List.length_cons, Bool.and_eq_true] at hcw'
          have hne : x ≠ a := by
            intro h; subst h
            have hnx := hcw'.1.2
            simp only [Bool.not_eq_true'] at hnx
            rw [hx] at hnx; cases hnx
          have hperm1 : ∀ y, (m.write8 a b).perm y = m.perm y := by
            intro y; unfold Mem.write8 Mem.perm
            by_cases hy : y = a
            · subst hy
              cases hc : m.cells y with
              | none => simp [Mem.perm, hc] at hcw'
              | some cell =>
                rcases cell with ⟨pv, old⟩
                cases pv with
                | none => simp [Mem.perm, hc] at hcw'
                | some pv => rcases pv with ⟨pr, v⟩; simp
            · simp [hy]
          have hcw1 : (m.write8 a b).canWrite (a + 1#64) rest.length = true := by
            have hcongr : ∀ k ad, (m.write8 a b).allPerm (fun p => p.w && !p.x) ad k =
                m.allPerm (fun p => p.w && !p.x) ad k := by
              intro k; induction k with
              | zero => intro _; rfl
              | succ k ihk => intro ad; simp only [Mem.allPerm, hperm1 ad, ihk]
            exact (hcongr rest.length (a + 1#64)).trans hcw'.2
          have hrec := ih (m.write8 a b) (a + 1#64) hcw1 x (by rw [hperm1]; exact hx)
          exact ⟨hrec.1.trans (by unfold Mem.write8; simp [hne]), hrec.2.trans (hperm1 x)⟩
      unfold Program.pureMem Program.pureWithSvc CpuProgram.fetchMem at hfm ⊢
      split at hfm
      · cases hfm
      · rename_i halignP
        simp only [halignP, ↓reduceIte]
        split at hfm
        · cases hfm
        · rename_i hcanx_neg
          have hcanx : m.canExec p 4 = true := by
            cases hc : m.canExec p 4 with
            | true => rfl
            | false => simp [hc] at hcanx_neg
          have hcanx' : (m.writeBytes a bs).canExec p 4 = true := by
            simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true] at hcanx ⊢
            refine ⟨(hwx bs m a hcw' _ hcanx.1).2 ▸ hcanx.1,
              (hwx bs m a hcw' _ hcanx.2.1).2 ▸ hcanx.2.1,
              (hwx bs m a hcw' _ hcanx.2.2.1).2 ▸ hcanx.2.2.1,
              (hwx bs m a hcw' _ hcanx.2.2.2.1).2 ▸ hcanx.2.2.2.1, trivial⟩
          have hcanx'_neg : (!((m.writeBytes a bs).canExec p 4)) = false := by simp [hcanx']
          simp only [hcanx'_neg, Bool.false_eq_true, ↓reduceIte]
          have hr8 : ∀ k : BitVec 64, (m.perm (p + k)).x = true →
              (m.writeBytes a bs).read8 (p + k) = m.read8 (p + k) := by
            intro k hxk; unfold Mem.read8; rw [(hwx bs m a hcw' _ hxk).1]
          simp only [Mem.canExec, Mem.allPerm, Bool.and_eq_true] at hcanx
          have hr32 : (m.writeBytes a bs).read32 p = m.read32 p := by
            unfold Mem.read32
            have e0 : (m.writeBytes a bs).read8 (p + 0#64) = m.read8 (p + 0#64) :=
              hr8 0#64 (by simpa using hcanx.1)
            have e1 : (m.writeBytes a bs).read8 (p + 1#64) = m.read8 (p + 1#64) := hr8 1#64 hcanx.2.1
            have e2 : (m.writeBytes a bs).read8 (p + 2#64) = m.read8 (p + 2#64) := by
              have := hr8 2#64 (by simpa [BitVec.add_assoc] using hcanx.2.2.1); exact this
            have e3 : (m.writeBytes a bs).read8 (p + 3#64) = m.read8 (p + 3#64) := by
              have := hr8 3#64 (by simpa [BitVec.add_assoc] using hcanx.2.2.2.1); exact this
            rw [e0, e1, e2, e3]
          rw [hr32]; exact hfm
    exact hcanW s.mem metaFreedAddr (leBytes32 4#32) (allocSlotBase + 0x1dc#64) hcw hf4
  have hs4_run : s4.status = .Running := hrun
  have hs4_dit : s4.dit = true := hdit
  have hs4_mp : s4.sve.pendingMovprfx = none := hmp
  have hfs4 : Program.pureMem.fetchState s4 = some (.cbz .W32 true .x6 (-0x10#64)) := by
    rw [fetchState_eq_fetchMem_of_word_synced (by rw [hs4_pc]; exact hic _ (by simp)), hs4_pc]
    exact hpres_f4
  refine step_pureMem_det hs4_run hfs4 (by intro h; cases h)
    (by dsimp only [execInst, execInstCore]; rw [hs4_mp]) ?_
  have hs4_x6 : s4.readReg .W32 .x6 = 0#64 := by
    dsimp [s4, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64,
      CpuState.storeMem, CpuState.stepExclOracle, CpuState.readReg, CpuState.readReg32,
      CpuState.readReg64, RegFile.read, RegFile.write]
  have hs5 : execInstPure (.cbz .W32 true .x6 (-0x10#64)) s4 = s4.advancePC := by
    simp [execInstPure, hs4_x6]
  have he5 : instEffects s4 (execInstPure (.cbz .W32 true .x6 (-0x10#64)) s4) (.cbz .W32 true .x6 (-0x10#64)) =
      [.branch false] := by
    simp [instEffects, instEffectsBase, isDitCovered, hs4_dit, hs4_x6]
  rw [he5, hs5, hs4_pc]
  apply StepReachesTrace.here
  constructor
  · have hregs : ((s.regs.write 6#5 6#64).write 6#5 0#64) = s.regs.write 6#5 0#64 :=
      regFile_write_idem s.regs 6#5 6#64 0#64
    have hpcEnd : (allocSlotBase + 0x1dc#64) + 4#64 = allocSlotBase + 0x1e0#64 := by
      rw [BitVec.add_assoc]; rfl
    have hs4_pc' : s4.pc + 4#64 = allocSlotBase + 0x1e0#64 := by rw [hs4_pc, hpcEnd]
    have hdrop' : (s.stepExclOracle).exclFails = dropAfterFirstFalse s.exclFails := hdrop
    cases s
    dsimp [s4, s3, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg32,
      CpuState.writeReg64, CpuState.setPState, CpuState.setExclMon, CpuState.storeMem,
      CpuState.stepExclOracle] at hs4_pc' hdrop' hregs ⊢
    rw [hs4_pc', hregs, hdrop']
  · rw [htr]; simp only [List.append_assoc, List.cons_append, List.nil_append]

/-- Placement-generic `StepReachesTrace Program.pureMem` induction on `s.exclFails : List Bool`
    across the 5-instruction `alloc_slot` LL/SC loop (`allocSlotBase + 0x1cc .. 0x1e0`). -/
public theorem allocSlot_exclLoop_stepReachesTrace
    {allocSlotBase metaFreedAddr : BitVec 64} {s : State} {pfx : List Effect}
    (hrun : s.status = .Running)
    (hdit : s.dit = true)
    (hmp : s.sve.pendingMovprfx = none)
    (hpc : s.pc = allocSlotBase + 0x1cc#64)
    (hx1 : s.readReg64 .x1 = 6#64)
    (hx4 : s.readReg64 .x4 = 4#64)
    (hx5 : s.readReg64 .x5 = metaFreedAddr)
    (hal : MemWidth.W32.isAligned metaFreedAddr = true)
    (hva : UserVaMappedMem s.mem)
    (hcr : s.mem.canRead metaFreedAddr 4 = true)
    (hcw : s.mem.canWrite metaFreedAddr 4 = true)
    (hval : s.mem.readSized .W32 false metaFreedAddr = 6#64)
    (hf0 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1cc#64) = some (.ldxr .W32 true .x5 .x6))
    (hf1 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1d0#64) =
      some (.addSubShift .W32 .SUBS .xzr .x1 .x6 .LSL 0))
    (hf2 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1d4#64) = some (.bCond .NE (-0x14#64)))
    (hf3 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1d8#64) = some (.stxr .W32 true .x6 .x5 .x4))
    (hf4 : Program.pureMem.fetchMem s.mem (allocSlotBase + 0x1dc#64) = some (.cbz .W32 true .x6 (-0x10#64)))
    (hic : ∀ pc, pc ∈ [allocSlotBase + 0x1cc#64, allocSlotBase + 0x1d0#64, allocSlotBase + 0x1d4#64,
        allocSlotBase + 0x1d8#64, allocSlotBase + 0x1dc#64] →
      ∀ i, i < 4 → s.icache (pc + BitVec.ofNat 64 i) = .synced) :
    StepReachesTrace Program.pureMem
      (fun s' tr =>
        s' = { (s.writeReg .W32 .x6 0#64) with
               pc := allocSlotBase + 0x1e0#64,
               pstate := subPState 6#32 6#32,
               mem := s.mem.writeBytes metaFreedAddr (leBytes32 4#32),
               exclMon := none,
               exclFails := dropAfterFirstFalse s.exclFails } ∧
        tr = pfx ++ allocSlotExclTrace allocSlotBase metaFreedAddr s.exclFails)
      s pfx := by
  generalize hfs : s.exclFails = fs
  induction fs generalizing s pfx with
  | nil =>
    rw [← hfs]
    exact allocSlot_exclLoop_commit_trace hrun hdit hmp hpc hx1 hx4 hx5 hal hva hcr hcw hval
      hf0 hf1 hf2 hf3 hf4 hic
      (by simp [CpuState.exclWillFail, hfs]) (by simp [CpuState.stepExclOracle, hfs, dropAfterFirstFalse])
      (by simp [hfs, allocSlotExclTrace])
  | cons b rest ih =>
    cases b with
    | false =>
      rw [← hfs]
      exact allocSlot_exclLoop_commit_trace hrun hdit hmp hpc hx1 hx4 hx5 hal hva hcr hcw hval
        hf0 hf1 hf2 hf3 hf4 hic
        (by simp [CpuState.exclWillFail, hfs]) (by simp [CpuState.stepExclOracle, hfs, dropAfterFirstFalse])
        (by simp [hfs, allocSlotExclTrace])
    | true =>
      have hwf : s.exclWillFail = true := by simp [CpuState.exclWillFail, hfs]
      refine allocSlot_exclLoop_step123_trace hrun hdit hmp hpc hx1 hx5 hal hva hcr hval hf0 hf1 hf2
        (fun pc hpc' => hic pc (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hpc' ⊢
          rcases hpc' with rfl | rfl | rfl <;> simp)) ?_
      let s3 := ((((s.writeReg .W32 .x6 6#64).setExclMon (some ⟨metaFreedAddr, 4⟩)).advancePC).setPState (subPState 6#32 6#32)).advancePC.advancePC
      have hs3_run : s3.status = .Running := hrun
      have hs3_dit : s3.dit = true := hdit
      have hs3_mp : s3.sve.pendingMovprfx = none := hmp
      have hs3_mon : s3.exclMon = some ⟨metaFreedAddr, 4⟩ := rfl
      have hs3_pc : s3.pc = allocSlotBase + 0x1d8#64 := by
        dsimp [s3, CpuState.advancePC, CpuState.setPState, CpuState.setExclMon, CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64]
        rw [hpc]; bv_omega
      have hs3_x5 : s3.readReg64 .x5 = metaFreedAddr := hx5
      have hs3_wf : s3.exclWillFail = true := hwf
      have hfs3 : Program.pureMem.fetchState s3 = some (.stxr .W32 true .x6 .x5 .x4) := by
        rw [fetchState_eq_fetchMem_of_word_synced (by rw [hs3_pc]; exact hic _ (by simp)), hs3_pc]
        exact hf3
      refine step_pureMem_det hs3_run hfs3 (by intro h; cases h)
        (by dsimp only [execInst, execInstCore]; rw [hs3_mp]) ?_
      have huntag3 : s3.untagDataAddr metaFreedAddr = metaFreedAddr :=
        untagDataAddr_eq_of_canReadMem s3 hva (by decide) hcr
      have hs4 : execInstPure (.stxr .W32 true .x6 .x5 .x4) s3 =
          (((s3.stepExclOracle).clearExclMon).writeReg .W32 .x6 1#64).advancePC := by
        have hmem3 : s3.mem = s.mem := rfl
        dsimp only [execInstPure]
        simp only [checkRegSPAligned, hs3_x5, huntag3, hal, hmem3, hcw, hs3_wf, hs3_mon,
          MemWidth.bytes, bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte]
      have he4 : instEffects s3 (execInstPure (.stxr .W32 true .x6 .x5 .x4) s3) (.stxr .W32 true .x6 .x5 .x4) =
          [.memWrite metaFreedAddr 0] := by
        have hmem3 : s3.mem = s.mem := rfl
        simp [instEffects, instEffectsBase, isDitCovered, hs3_dit, checkRegSPAligned, hs3_x5,
          huntag3, hal, hmem3, hcw, hs3_wf, hs3_mon, Bool.not_true]
      rw [he4, hs4, hs3_pc]
      let s4 := (((s3.stepExclOracle).clearExclMon).writeReg .W32 .x6 1#64).advancePC
      have hs4_run : s4.status = .Running := hrun
      have hs4_dit : s4.dit = true := hdit
      have hs4_mp : s4.sve.pendingMovprfx = none := hmp
      have hs4_pc : s4.pc = allocSlotBase + 0x1dc#64 := by
        dsimp [s4, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64,
          CpuState.clearExclMon, CpuState.stepExclOracle]
        rw [hs3_pc]; bv_omega
      have hfs4 : Program.pureMem.fetchState s4 = some (.cbz .W32 true .x6 (-0x10#64)) := by
        rw [fetchState_eq_fetchMem_of_word_synced (by rw [hs4_pc]; exact hic _ (by simp)), hs4_pc]
        exact hf4
      refine step_pureMem_det hs4_run hfs4 (by intro h; cases h)
        (by dsimp only [execInst, execInstCore]; rw [hs4_mp]) ?_
      have hs4_x6 : s4.readReg .W32 .x6 = 1#64 := by
        dsimp [s4, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg32, CpuState.writeReg64,
          CpuState.clearExclMon, CpuState.stepExclOracle, CpuState.readReg, CpuState.readReg32,
          CpuState.readReg64, RegFile.read, RegFile.write]
      have hs5 : execInstPure (.cbz .W32 true .x6 (-0x10#64)) s4 =
          s4.setPC ((allocSlotBase + 0x1dc#64) + (-0x10#64)) := by
        simp [execInstPure, hs4_x6, hs4_pc]
      have he5 : instEffects s4 (execInstPure (.cbz .W32 true .x6 (-0x10#64)) s4) (.cbz .W32 true .x6 (-0x10#64)) =
          [.branch true] := by
        simp [instEffects, instEffectsBase, isDitCovered, hs4_dit, hs4_x6]
      rw [he5, hs5, hs4_pc]
      let s5 := s4.setPC ((allocSlotBase + 0x1dc#64) + (-0x10#64))
      have hs5_pc : s5.pc = allocSlotBase + 0x1cc#64 := by
        dsimp [s5, CpuState.setPC]; bv_omega
      have hs5_mp : s5.sve.pendingMovprfx = none := hmp
      have hs5_fs : s5.exclFails = rest := by
        dsimp [s5, s4, s3, CpuState.setPC, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg32,
          CpuState.writeReg64, CpuState.clearExclMon, CpuState.stepExclOracle, CpuState.setPState,
          CpuState.setExclMon]
        rw [hfs]; rfl
      have hrec := ih (s := s5) (pfx := (((pfx ++ [.pc (allocSlotBase + 0x1cc#64), .memRead metaFreedAddr 4,
          .pc (allocSlotBase + 0x1d0#64), .pc (allocSlotBase + 0x1d4#64), .branch false]) ++
          [.pc (allocSlotBase + 0x1d8#64), .memWrite metaFreedAddr 0]) ++
          [.pc (allocSlotBase + 0x1dc#64), .branch true]))
        hrun hdit hs5_mp hs5_pc hx1 hx4 hx5 hva hcr hcw hval hf0 hf1 hf2 hf3 hf4 hic hs5_fs
      refine stepReachesTrace_mono hrec ?_
      rintro s' tr ⟨hs'_eq, ht'_eq⟩
      constructor
      · rw [hs'_eq]
        have hregs : (((s.regs.write 6#5 6#64).write 6#5 1#64).write 6#5 0#64) = s.regs.write 6#5 0#64 := by
          rw [regFile_write_idem, regFile_write_idem]
        cases s
        dsimp [s5, s4, s3, CpuState.setPC, CpuState.advancePC, CpuState.writeReg, CpuState.writeReg32,
          CpuState.writeReg64, CpuState.clearExclMon, CpuState.stepExclOracle, CpuState.setPState,
          CpuState.setExclMon] at hregs ⊢
        rw [hregs]; rfl
      · rw [ht'_eq]
        have hunf : allocSlotExclTrace allocSlotBase metaFreedAddr (true :: rest) =
            [ .pc (allocSlotBase + 0x1cc#64), .memRead metaFreedAddr 4,
              .pc (allocSlotBase + 0x1d0#64),
              .pc (allocSlotBase + 0x1d4#64), .branch false,
              .pc (allocSlotBase + 0x1d8#64), .memWrite metaFreedAddr 0,
              .pc (allocSlotBase + 0x1dc#64), .branch true ] ++
            allocSlotExclTrace allocSlotBase metaFreedAddr rest := rfl
        rw [hunf]
        simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ## 3. Track-2 Separation-Logic `Reaches` Proof (`allocSlot_exclLoop_reaches`) -/

private theorem codeAt_excl_word {atom : CodeAtom} {pl : LinkPlacement}
    {slice : List (BitVec 8)} {off : Nat}
    (hreal : codeAtomRealizesSlice atom pl slice = true)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ atom.bytes.length)
    (hnone : relocSiteAt atom.relocs off = none) :
    codeAt (pl.atomAddr atom.id) slice ⊢
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        (leBytes32 (word32OfBytesLE atom.bytes off)) ∗
      codeAt (pl.atomAddr atom.id) slice := by
  have hb := codeAtomRealizesSlice_bounds hreal
  have hw := codeAtomRealizesSlice_noReloc hreal hoff_al hoff_bnd hnone
  have hsub := codeAt_subslice (base := pl.atomAddr atom.id) (bs := slice)
    (off := off) (len := 4) (by omega) (by omega)
  have hbytes : (slice.drop off).take 4 = leBytes32 (word32OfBytesLE atom.bytes off) := by
    rw [← hw]; exact (AtomSep.Pure.leBytes32_word32OfBytesLE (by omega)).symm
  rw [hbytes] at hsub
  have hdup : codeAt (pl.atomAddr atom.id) slice ⊢
      codeAt (pl.atomAddr atom.id) slice ∗ codeAt (pl.atomAddr atom.id) slice :=
    Entails.of_eq (pers_dup _)
  exact Entails.trans hdup (sepConj_mono_left _ hsub)

private theorem reaches_with_excl_word {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {off : Nat}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hreal : codeAtomRealizesSlice alloc_slotAtom pl slice = true)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ alloc_slotAtom.bytes.length)
    (hnone : relocSiteAt alloc_slotAtom.relocs off = none)
    (hstep : Reaches onExit (pl.atomAddr alloc_slotAtom.id + BitVec.ofNat 64 off)
      (codeAt (pl.atomAddr alloc_slotAtom.id + BitVec.ofNat 64 off)
        (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes off)) ∗ P) post) :
    Reaches onExit (pl.atomAddr alloc_slotAtom.id + BitVec.ofNat 64 off)
      (codeAt (pl.atomAddr alloc_slotAtom.id) slice ∗ P)
      (fun pc' => codeAt (pl.atomAddr alloc_slotAtom.id) slice ∗ post pc') := by
  refine Reaches.conseq ?_ (fun pc' => by sep_perm)
    (hstep.frame (codeAt (pl.atomAddr alloc_slotAtom.id) slice))
  refine Entails.trans (sepConj_mono_left _ (codeAt_excl_word hreal hoff_al hoff_bnd hnone)) ?_
  sep_perm

private theorem allocSlot_exclLoop_step1234 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {slice : List (BitVec 8)} {metaFreedAddr : BitVec 64}
    {rb : MachineRegs} (k : Nat)
    (hreal : codeAtomRealizesSlice alloc_slotAtom pl slice = true)
    (hx1 : rb.x1 = 6#64) (hx4 : rb.x4 = 4#64) (hx5 : rb.x5 = metaFreedAddr)
    (hal : MemWidth.W32.isAligned metaFreedAddr = true) :
    let base := pl.atomAddr alloc_slotAtom.id
    let rb2 : MachineRegs := { rb with x6 := 6#64, pstate := subPState 6#32 6#32 }
    Reaches onExit (base + 0x1cc#64)
      (exclFuel k ∗ codeAt base slice ∗ regsOwn rb ∗ ptsTo metaFreedAddr .full (leBytes32 6#32))
      (fun pc' =>
        ⌜pc' = base + 0x1dc#64⌝ ∗
        codeAt base slice ∗
        ((regsOwn (rb2.writeReg .W32 .x6 0#64) ∗ ptsTo metaFreedAddr .full (leBytes32 4#32) ∗ exclFuel k) ∨ₛ
         (⌜0 < k⌝ ∗ regsOwn (rb2.writeReg .W32 .x6 1#64) ∗ ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel (k - 1)))) := by
  intro base rb2
  have hb := codeAtomRealizesSlice_bounds hreal
  have hdec := allocSlot_excl_words_decode
  have hal0 : (base + 0x1cc#64).toNat % 4 = 0 :=
    atomOffset_align4 (atom := alloc_slotAtom) (off := 0x1cc) hb.2.2.1 (by decide) (by decide)
  have hal1 : (base + 0x1d0#64).toNat % 4 = 0 :=
    atomOffset_align4 (atom := alloc_slotAtom) (off := 0x1d0) hb.2.2.1 (by decide) (by decide)
  have hal2 : (base + 0x1d4#64).toNat % 4 = 0 :=
    atomOffset_align4 (atom := alloc_slotAtom) (off := 0x1d4) hb.2.2.1 (by decide) (by decide)
  have hal3 : (base + 0x1d8#64).toNat % 4 = 0 :=
    atomOffset_align4 (atom := alloc_slotAtom) (off := 0x1d8) hb.2.2.1 (by decide) (by decide)
  let rb1 : MachineRegs := { rb with x6 := 6#64 }
  have hs1 : Reaches onExit (base + 0x1cc#64)
      (codeAt (base + 0x1cc#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1cc)) ∗
        regsOwn rb ∗ ptsTo metaFreedAddr .full (leBytes32 6#32))
      (fun pc' => ⌜pc' = base + 0x1d0#64⌝ ∗
        regsOwnExclAt rb1 metaFreedAddr MemWidth.W32.bytes ∗
        ptsTo metaFreedAddr .full (leBytes32 6#32)) := by
    have hstep := Reaches.step_evalLdxr_at_in_ctx
      (ctx := codeAt (base + 0x1cc#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1cc)))
      (R := emp)
      (post := fun pc' => ⌜pc' = base + 0x1d0#64⌝ ∗
        regsOwnExclAt rb1 metaFreedAddr MemWidth.W32.bytes ∗
        ptsTo metaFreedAddr .full (leBytes32 6#32))
      Entails.rfl hal0 hdec.1
      (by dsimp only [checkMemSPAligned]; rw [show rb.readReg64 .x5 = metaFreedAddr from hx5]; exact hal)
      (by
        have hx5' : rb.readReg64 .x5 = metaFreedAddr := hx5
        dsimp only [evalMemReadAddr?]
        rw [hx5']; rfl)
      rfl
      (by
        have hpc1 : (base + 0x1cc#64) + 4#64 = base + 0x1d0#64 := by rw [BitVec.add_assoc]; rfl
        dsimp only [evalMemReadFinish?]
        rw [hpc1]; rfl)
      ((Reaches.refl_post onExit (base + 0x1d0#64)
          (fun pc' => ⌜pc' = base + 0x1d0#64⌝ ∗
            regsOwnExclAt rb1 metaFreedAddr MemWidth.W32.bytes ∗
            ptsTo metaFreedAddr .full (leBytes32 6#32))).mono_pre
        (Entails.trans
          (by sep_perm :
            (codeAt (base + 0x1cc#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1cc)) ∗
              regsOwnExclAt rb1 metaFreedAddr MemWidth.W32.bytes ∗
              ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ emp) ⊢
            (codeAt (base + 0x1cc#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1cc)) ∗
              (regsOwnExclAt rb1 metaFreedAddr MemWidth.W32.bytes ∗
                ptsTo metaFreedAddr .full (leBytes32 6#32))))
          (Entails.trans (sepConj_elim_right _ _) (pure_sepConj_intro_left rfl Entails.rfl))))
    exact hstep.conseq (by sep_perm) (fun _ => Entails.rfl)
  have hs2 : Reaches onExit (base + 0x1d0#64)
      (codeAt (base + 0x1d0#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1d0)) ∗
        regsOwnExclAt rb1 metaFreedAddr MemWidth.W32.bytes)
      (fun pc' => ⌜pc' = base + 0x1d4#64⌝ ∗
        regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes) := by
    have hstep := Reaches.step_evalPure_exclAt_in_ctx
      (ctx := codeAt (base + 0x1d0#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1d0)))
      (R := emp) (rb := rb1)
      (ea := metaFreedAddr) (sz := MemWidth.W32.bytes)
      (post := fun pc' => ⌜pc' = base + 0x1d4#64⌝ ∗
        regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes)
      Entails.rfl hal1 hdec.2.1
      (by
        have hpc2 : (base + 0x1d0#64) + 4#64 = base + 0x1d4#64 := by rw [BitVec.add_assoc]; rfl
        have hx1' : rb1.readReg .W32 .x1 = 6#64 := by
          simp [MachineRegs.readReg, MachineRegs.readReg32, MachineRegs.readReg64,
            MachineRegs.readGpr, rb1, hx1]
        have hx6' : rb1.readReg .W32 .x6 = 6#64 := rfl
        dsimp only [evalPureInstr?, evalAddSubShiftPure]
        rw [hx1', hx6', hpc2]; rfl)
      ((Reaches.refl_post onExit (base + 0x1d4#64)
          (fun pc' => ⌜pc' = base + 0x1d4#64⌝ ∗
            regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes)).mono_pre
        (Entails.trans
          (by sep_perm :
            (codeAt (base + 0x1d0#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1d0)) ∗
              regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes ∗ emp) ⊢
            (codeAt (base + 0x1d0#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1d0)) ∗
              regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes))
          (Entails.trans (sepConj_elim_right _ _) (pure_sepConj_intro_left rfl Entails.rfl))))
    exact hstep.conseq (by sep_perm) (fun _ => Entails.rfl)
  have hs3 : Reaches onExit (base + 0x1d4#64)
      (codeAt (base + 0x1d4#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1d4)) ∗
        regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes)
      (fun pc' => ⌜pc' = base + 0x1d8#64⌝ ∗
        regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes) := by
    have hstep := Reaches.step_evalPure_exclAt_in_ctx
      (ctx := codeAt (base + 0x1d4#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1d4)))
      (R := emp) (rb := rb2)
      (ea := metaFreedAddr) (sz := MemWidth.W32.bytes)
      (post := fun pc' => ⌜pc' = base + 0x1d8#64⌝ ∗
        regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes)
      Entails.rfl hal2 hdec.2.2.1
      (by
        have hpc3 : (base + 0x1d4#64) + 4#64 = base + 0x1d8#64 := by rw [BitVec.add_assoc]; rfl
        have hne : ConditionHolds .NE rb2.pstate = false := by
          change ConditionHolds .NE (subPState 6#32 6#32) = false; decide
        dsimp only [evalPureInstr?]
        rw [hne, hpc3]; rfl)
      ((Reaches.refl_post onExit (base + 0x1d8#64)
          (fun pc' => ⌜pc' = base + 0x1d8#64⌝ ∗
            regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes)).mono_pre
        (Entails.trans
          (by sep_perm :
            (codeAt (base + 0x1d4#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1d4)) ∗
              regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes ∗ emp) ⊢
            (codeAt (base + 0x1d4#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1d4)) ∗
              regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes))
          (Entails.trans (sepConj_elim_right _ _) (pure_sepConj_intro_left rfl Entails.rfl))))
    exact hstep.conseq (by sep_perm) (fun _ => Entails.rfl)
  have hs4 := Reaches.step_stxr_ptsTo (onExit := onExit)
    (pc := base + 0x1d8#64) (ea := metaFreedAddr)
    (word := word32OfBytesLE alloc_slotAtom.bytes 0x1d8) (rb := rb2)
    (oldBs := leBytes32 6#32) (newBs := leBytes32 4#32) (k := k)
    hal3 hdec.2.2.2.1 (by exact hx5) rfl hal rfl rfl
    (fun m => by
      change m.writeSized .W32 metaFreedAddr rb.x4 = _
      rw [hx4]
      exact mem_writeSized_w32_eq_writeBytes m metaFreedAddr 4#32)
  have h1w := (reaches_with_excl_word hreal (off := 0x1cc) (by decide) (by decide +kernel) (by decide) hs1).frame
    (exclFuel k)
  refine (h1w.conseq (by sep_perm) (fun _ => Entails.rfl)).bind fun pc1 => ?_
  refine Reaches.mono_pre (P' := ⌜pc1 = base + 0x1d0#64⌝ ∗
      ((codeAt base slice ∗ regsOwnExclAt rb1 metaFreedAddr MemWidth.W32.bytes) ∗
        ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel k))
    (by sep_perm) (Reaches.pure_left fun hpc1 => ?_)
  subst hpc1
  have h2w := (reaches_with_excl_word hreal (off := 0x1d0) (by decide) (by decide +kernel) (by decide) hs2).frame
    (ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel k)
  refine h2w.bind fun pc2 => ?_
  refine Reaches.mono_pre (P' := ⌜pc2 = base + 0x1d4#64⌝ ∗
      ((codeAt base slice ∗ regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes) ∗
        ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel k))
    (by sep_perm) (Reaches.pure_left fun hpc2 => ?_)
  subst hpc2
  have h3w := (reaches_with_excl_word hreal (off := 0x1d4) (by decide) (by decide +kernel) (by decide) hs3).frame
    (ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel k)
  refine h3w.bind fun pc3 => ?_
  refine Reaches.mono_pre (P' := ⌜pc3 = base + 0x1d8#64⌝ ∗
      (codeAt base slice ∗ regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes ∗
        ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel k))
    (by sep_perm) (Reaches.pure_left fun hpc3 => ?_)
  subst hpc3
  have hs4' : Reaches onExit (base + 0x1d8#64)
      (codeAt (base + 0x1d8#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1d8)) ∗
        regsOwnExclAt rb2 metaFreedAddr MemWidth.W32.bytes ∗
        ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel k)
      (fun pc' => ⌜pc' = base + 0x1dc#64⌝ ∗
        ((regsOwn (rb2.writeReg .W32 .x6 0#64) ∗ ptsTo metaFreedAddr .full (leBytes32 4#32) ∗ exclFuel k) ∨ₛ
         (⌜0 < k⌝ ∗ regsOwn (rb2.writeReg .W32 .x6 1#64) ∗ ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel (k - 1)))) := by
    refine hs4.conseq Entails.rfl fun pc' => ?_
    have hpc4 : (base + 0x1d8#64) + 4#64 = base + 0x1dc#64 := by rw [BitVec.add_assoc]; rfl
    rw [hpc4]; exact Entails.rfl
  have h4w := reaches_with_excl_word hreal (off := 0x1d8) (by decide) (by decide +kernel) (by decide) hs4'
  exact h4w.conseq (by sep_perm) (fun pc' => by sep_perm)

/-- Placement-generic Track-2 `Reaches` proof for the `alloc_slot` LL/SC loop
    (`+0x1cc .. +0x1e0`) directly over `CodeAtomLoaded alloc_slotAtom pl`. -/
public theorem allocSlot_exclLoop_reaches {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {metaFreedAddr : BitVec 64} {rb : MachineRegs}
    (hx1 : rb.x1 = 6#64) (hx4 : rb.x4 = 4#64) (hx5 : rb.x5 = metaFreedAddr)
    (hal : MemWidth.W32.isAligned metaFreedAddr = true) :
    let base := pl.atomAddr alloc_slotAtom.id
    Reaches onExit (base + 0x1cc#64)
      (CodeAtomLoaded alloc_slotAtom pl ∗ regsOwn rb ∗ ptsTo metaFreedAddr .full (leBytes32 6#32))
      (fun pc' =>
        ⌜pc' = base + 0x1e0#64⌝ ∗
        CodeAtomLoaded alloc_slotAtom pl ∗
        regsOwn { rb with x6 := 0#64, pstate := subPState 6#32 6#32 } ∗
        ptsTo metaFreedAddr .full (leBytes32 4#32)) := by
  intro base
  unfold CodeAtomLoaded
  rw [sepExists_sepConj_left]
  refine Reaches.exists_left fun slice => ?_
  refine Reaches.mono_pre
    (P' := ⌜codeAtomRealizesSlice alloc_slotAtom pl slice = true⌝ ∗
      (codeAt base slice ∗ regsOwn rb ∗ ptsTo metaFreedAddr .full (leBytes32 6#32)))
    (by sep_perm) (Reaches.pure_left fun hreal => ?_)
  have hb := codeAtomRealizesSlice_bounds hreal
  have hal4 : (base + 0x1dc#64).toNat % 4 = 0 :=
    atomOffset_align4 (atom := alloc_slotAtom) (off := 0x1dc) hb.2.2.1 (by decide) (by decide)
  have hdec5 := allocSlot_excl_words_decode.2.2.2.2
  have hcore : Reaches onExit (base + 0x1cc#64)
      (codeAt base slice ∗ regsOwn rb ∗ ptsTo metaFreedAddr .full (leBytes32 6#32))
      (fun pc' =>
        ⌜pc' = base + 0x1e0#64⌝ ∗ codeAt base slice ∗
        regsOwn { rb with x6 := 0#64, pstate := subPState 6#32 6#32 } ∗
        ptsTo metaFreedAddr .full (leBytes32 4#32)) := by
    refine Reaches.intro_exclFuel fun k => ?_
    induction k generalizing rb with
    | zero =>
      let rb2 : MachineRegs := { rb with x6 := 6#64, pstate := subPState 6#32 6#32 }
      let rb3Ok : MachineRegs := { rb with x6 := 0#64, pstate := subPState 6#32 6#32 }
      have hrb3Ok : rb2.writeReg .W32 .x6 0#64 = rb3Ok := rfl
      have hs5Ok : Reaches onExit (base + 0x1dc#64)
          (codeAt (base + 0x1dc#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1dc)) ∗
            regsOwn rb3Ok)
          (fun pc' => ⌜pc' = base + 0x1e0#64⌝ ∗ regsOwn rb3Ok) := by
        have hpcEnd : (base + 0x1dc#64) + 4#64 = base + 0x1e0#64 := by
          rw [BitVec.add_assoc]; rfl
        exact Reaches.step_evalPureInstr hal4 hdec5
          (by
            have hx6' : rb3Ok.readReg .W32 .x6 = 0#64 := rfl
            dsimp only [evalPureInstr?]
            rw [hx6', hpcEnd]; rfl)
      refine (allocSlot_exclLoop_step1234 0 hreal hx1 hx4 hx5 hal).bind fun pc4 =>
        Reaches.pure_left fun hpc4 => ?_
      subst hpc4
      refine Reaches.mono_pre (by sep_perm :
          (codeAt base slice ∗
           ((regsOwn (rb2.writeReg .W32 .x6 0#64) ∗ ptsTo metaFreedAddr .full (leBytes32 4#32) ∗ exclFuel 0) ∨ₛ
            (⌜0 < 0⌝ ∗ regsOwn (rb2.writeReg .W32 .x6 1#64) ∗ ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel (0 - 1)))) ⊢
          (((regsOwn (rb2.writeReg .W32 .x6 0#64) ∗ ptsTo metaFreedAddr .full (leBytes32 4#32) ∗ exclFuel 0) ∨ₛ
            (⌜0 < 0⌝ ∗ regsOwn (rb2.writeReg .W32 .x6 1#64) ∗ ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel (0 - 1))) ∗
            codeAt base slice)) ?_
      rw [sepOr_sepConj_left]
      refine Reaches.or_left ?_ ?_
      · rw [hrb3Ok]
        refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
          ((reaches_with_excl_word hreal (off := 0x1dc) (by decide) (by decide +kernel) (by decide) hs5Ok).frame
            (ptsTo metaFreedAddr .full (leBytes32 4#32) ∗ exclFuel 0))
        refine Entails.trans (by sep_perm :
            ((codeAt base slice ∗ ⌜pc' = base + 0x1e0#64⌝ ∗ regsOwn rb3Ok) ∗
              (ptsTo metaFreedAddr .full (leBytes32 4#32) ∗ exclFuel 0)) ⊢
            (exclFuel 0 ∗ (⌜pc' = base + 0x1e0#64⌝ ∗ codeAt base slice ∗ regsOwn rb3Ok ∗
              ptsTo metaFreedAddr .full (leBytes32 4#32))))
          (sepConj_elim_right _ _)
      · refine Reaches.mono_pre (by sep_perm :
            ((⌜0 < 0⌝ ∗ regsOwn (rb2.writeReg .W32 .x6 1#64) ∗ ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel (0 - 1)) ∗
              codeAt base slice) ⊢ (⌜0 < 0⌝ ∗ _)) (Reaches.pure_left fun h0 => absurd h0 (by decide))
    | succ k ih =>
      let rb2 : MachineRegs := { rb with x6 := 6#64, pstate := subPState 6#32 6#32 }
      let rb3Ok : MachineRegs := { rb with x6 := 0#64, pstate := subPState 6#32 6#32 }
      let rb3Fail : MachineRegs := { rb with x6 := 1#64, pstate := subPState 6#32 6#32 }
      have hrb3Ok : rb2.writeReg .W32 .x6 0#64 = rb3Ok := rfl
      have hrb3Fail : rb2.writeReg .W32 .x6 1#64 = rb3Fail := rfl
      have hs5Ok : Reaches onExit (base + 0x1dc#64)
          (codeAt (base + 0x1dc#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1dc)) ∗
            regsOwn rb3Ok)
          (fun pc' => ⌜pc' = base + 0x1e0#64⌝ ∗ regsOwn rb3Ok) := by
        have hpcEnd : (base + 0x1dc#64) + 4#64 = base + 0x1e0#64 := by
          rw [BitVec.add_assoc]; rfl
        exact Reaches.step_evalPureInstr hal4 hdec5
          (by
            have hx6' : rb3Ok.readReg .W32 .x6 = 0#64 := rfl
            dsimp only [evalPureInstr?]
            rw [hx6', hpcEnd]; rfl)
      have hs5Fail : Reaches onExit (base + 0x1dc#64)
          (codeAt (base + 0x1dc#64) (leBytes32 (word32OfBytesLE alloc_slotAtom.bytes 0x1dc)) ∗
            regsOwn rb3Fail)
          (fun pc' => ⌜pc' = base + 0x1cc#64⌝ ∗ regsOwn rb3Fail) := by
        have hpcBack : (base + 0x1dc#64) + (-0x10#64) = base + 0x1cc#64 := by
          rw [BitVec.add_assoc]; exact congrArg (base + ·) (by decide)
        exact Reaches.step_evalPureInstr hal4 hdec5
          (by
            have hx6' : rb3Fail.readReg .W32 .x6 = 1#64 := rfl
            dsimp only [evalPureInstr?]
            rw [hx6', hpcBack]; rfl)
      refine (allocSlot_exclLoop_step1234 (k + 1) hreal hx1 hx4 hx5 hal).bind fun pc4 =>
        Reaches.pure_left fun hpc4 => ?_
      subst hpc4
      refine Reaches.mono_pre (by sep_perm :
          (codeAt base slice ∗
           ((regsOwn (rb2.writeReg .W32 .x6 0#64) ∗ ptsTo metaFreedAddr .full (leBytes32 4#32) ∗ exclFuel (k + 1)) ∨ₛ
            (⌜0 < k + 1⌝ ∗ regsOwn (rb2.writeReg .W32 .x6 1#64) ∗ ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel (k + 1 - 1)))) ⊢
          (((regsOwn (rb2.writeReg .W32 .x6 0#64) ∗ ptsTo metaFreedAddr .full (leBytes32 4#32) ∗ exclFuel (k + 1)) ∨ₛ
            (⌜0 < k + 1⌝ ∗ regsOwn (rb2.writeReg .W32 .x6 1#64) ∗ ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel (k + 1 - 1))) ∗
            codeAt base slice)) ?_
      rw [sepOr_sepConj_left]
      refine Reaches.or_left ?_ ?_
      · rw [hrb3Ok]
        refine Reaches.conseq (by sep_perm) (fun pc' => ?_)
          ((reaches_with_excl_word hreal (off := 0x1dc) (by decide) (by decide +kernel) (by decide) hs5Ok).frame
            (ptsTo metaFreedAddr .full (leBytes32 4#32) ∗ exclFuel (k + 1)))
        refine Entails.trans (by sep_perm :
            ((codeAt base slice ∗ ⌜pc' = base + 0x1e0#64⌝ ∗ regsOwn rb3Ok) ∗
              (ptsTo metaFreedAddr .full (leBytes32 4#32) ∗ exclFuel (k + 1))) ⊢
            (exclFuel (k + 1) ∗ (⌜pc' = base + 0x1e0#64⌝ ∗ codeAt base slice ∗ regsOwn rb3Ok ∗
              ptsTo metaFreedAddr .full (leBytes32 4#32))))
          (sepConj_elim_right _ _)
      · rw [hrb3Fail, show k + 1 - 1 = k by omega]
        refine Reaches.mono_pre (by sep_perm :
            ((⌜0 < k + 1⌝ ∗ regsOwn rb3Fail ∗ ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel k) ∗
              codeAt base slice) ⊢
            (⌜0 < k + 1⌝ ∗ ((codeAt base slice ∗ regsOwn rb3Fail) ∗
              ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel k)))
          (Reaches.pure_left fun _ => ?_)
        refine ((reaches_with_excl_word hreal (off := 0x1dc) (by decide) (by decide +kernel) (by decide) hs5Fail).frame
            (ptsTo metaFreedAddr .full (leBytes32 6#32) ∗ exclFuel k)).bind fun pc5 => ?_
        refine Reaches.mono_pre (P' := ⌜pc5 = base + 0x1cc#64⌝ ∗
            (exclFuel k ∗ codeAt base slice ∗ regsOwn rb3Fail ∗ ptsTo metaFreedAddr .full (leBytes32 6#32)))
          (by sep_perm) (Reaches.pure_left fun hpc5 => ?_)
        subst hpc5
        have hih := ih (rb := rb3Fail) hx1 hx4 hx5
        have hrbEq : { rb3Fail with x6 := 0#64, pstate := subPState 6#32 6#32 } = rb3Ok := rfl
        rw [hrbEq] at hih
        exact hih
  refine hcore.mono_post fun pc' => ?_
  have hcode : codeAt base slice ⊢ CodeAtomLoaded alloc_slotAtom pl :=
    codeAtomLoaded_of_realizes hreal
  exact sepConj_mono_right _ (sepConj_mono_left _ hcode)

end VerifiedLibraries.Mallocng.Proofs.Ct
